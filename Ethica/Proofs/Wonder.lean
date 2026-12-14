import Ethica.Proofs.AttentionSpan
import Ethica.Proofs.AccidentalAffect

namespace Ethica.Proofs.III
open I II Coactivation BodilyDispositions Imagery RecalledAffect AttentionSpan

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {a : Archive X K}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {cue y : X} {t k : Nat} {path : Nat → X}

namespace Wonder

/-- An initial look. Several probes can be read from a single
impression. Focus controls which of those are used for recall.
The look has its own clock within this one sensory trial. -/
structure Look (d : Trials o Nat) (r : CausalAccount f) (a : Archive X K)
    (marks : X → X → K → Prop) (excludes : X → X → Prop) where
  now : Nat
  x : X
  e : X
  hit : contact d.event r d.date now o.subject x e
  marked : ∃ k, marks x e k
  clear : ¬ veto d o.subject excludes now x
  focus : X → Prop
  attend : ∃ z, focus z
  complete : ∀ z, focus z → ∀ k, a.code z k → marks z e k
  hold : Nat → Nat
  pull : X → Nat

namespace Look
variable (l : Look d r a marks excludes)

/-- Something else must be presented through a trace responding
to a selected cue. Additional presentations may be present in the
observer's mind without being suggested by this line of inquiry. -/
def suggests (y : X) :=
  y ≠ l.x ∧ ∃ z t, l.focus z ∧ a.responds l.now z t ∧
    a.met t y ∧ Image d r marks excludes t l.now y

def wins (j : Nat) (y : X) := l.suggests y ∧ l.hold j < l.pull y

/-- During the first look, any alternative stronger than the
remaining hold may take over. A tie keeps the present focus.
There is no rule about what happens after the first switch. -/
def run (path : Nat → X) :=
  path 0 = l.x ∧ ∀ j, (∀ u, u ≤ j → path u = l.x) →
    ((∃ y, l.wins j y) → l.wins j (path (j+1))) ∧
    ((¬ ∃ y, l.wins j y) → path (j+1) = l.x)

theorem possible : ∃ path, l.run path := by
  classical
  let next (j) := if h : ∃ y, l.wins j y then h.choose else l.x
  refine ⟨fun n => Nat.casesOn n l.x next,rfl,fun j _ => ?_⟩
  change ((∃ y, l.wins j y) → l.wins j (next j)) ∧
    ((¬ ∃ y, l.wins j y) → next j = l.x)
  exact ⟨fun h => by simpa [next,h] using h.choose_spec,fun h => by simp [next,h]⟩

theorem presented (h : Ground f) (reg : d.Registered r o.subject) :
    Image d r marks excludes l.now l.now l.x :=
  ⟨l.e,l.hit,(II.p17 d h reg l.hit (.inr rfl) l.marked (Nat.le_refl _) l.clear).mpr
    (fun _ key => ⟨l.e,l.hit.1,key⟩)⟩

/-- Compare the object itself as a probe with a common feature
that reinstates the marks of an earlier object. In either case
II.18 gives the companion on the occasion of the impression. -/
def paired (z y : X) :=
  l.focus z ∧ y ≠ l.x ∧ ∃ t,
    RecalledAffect.Memory d r a marks t l.now ∧ a.met t z ∧ a.met t y ∧
    coupled d o.subject a marks l.now z ∧ ¬ veto d o.subject excludes l.now z ∧
    ¬ veto d o.subject excludes l.now y

theorem recalled (h : Ground f) (reg : d.Registered r o.subject) (pair : l.paired cue y) :
    l.suggests y := by
  obtain ⟨selected,other,t,store,left,right,link,free,clear⟩ := pair
  have trigger := AccidentalAffect.byContact d h reg store left l.hit (l.complete cue selected) free
  have restored := RecalledAffect.companion d h reg store left right link clear trigger
  refine ⟨other,cue,t,selected,?_,right,restored⟩
  intro k code
  have mark : a.pattern t k := ⟨cue,left,code⟩
  exact (a.retainedIff _ _ _).mpr ⟨store.past,mark,store.cut _ mark,store.keep _ mark⟩

/-- The whole object has a companion, or every attended cue
has occurred with another object. This concerns recall alone. -/
def familiar :=
  (∃ y, l.paired l.x y) ∨ (∀ z, l.focus z → ∃ y, l.paired z y)

/-- A remembered alternative takes priority over continuing the
initial look. A separate salience assumption is needed here. -/
def priority := ∀ y, l.suggests y → l.hold 0 < l.pull y

/-- A singular mark is absent from all earlier impressions in
the archive. Novelty can protect one probe while leaving others
open. -/
def singular (z : X) :=
  ∃ k, a.code z k ∧ ∀ t, t < l.now → ¬ a.pattern t k

theorem absorbed (focus : ∀ z, l.focus z → l.singular z) :
    ¬ ∃ y, l.suggests y := by
  rintro ⟨_,_,z,t,selected,responds,_⟩
  obtain ⟨k,code,new⟩ := focus z selected
  obtain ⟨earlier,old,_⟩ := (a.retainedIff _ _ _).mp (responds _ code)
  exact new t earlier old

theorem stays (run : l.run path) (quiet : ∀ j, j < k → ¬ ∃ y, l.wins j y) :
    ∀ j, j ≤ k → path j = l.x := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro le
    cases j with
    | zero => exact run.1
    | succ j => exact (run.2 j (fun u bound => ih u (by omega) (by omega))).2 (quiet _ le)

theorem duration (run : l.run path) (quiet : ∀ j, j < k → ¬ ∃ y, l.wins j y)
    (release : ∃ y, l.wins k y) {n : Nat} (enough : k+1 ≤ n) :
    dwell path n = k+1 := by
  have held := l.stays run quiet
  have exit := ((run.2 k held).1 release).1.1
  exact exitAt (fun u lt => (held u (by omega)).trans run.1.symm)
    (fun eq => exit (eq.trans run.1)) enough

theorem remains (run : l.run path) (quiet : ∀ j, j < k → ¬ ∃ y, l.wins j y) :
    dwell path (k+1) = k+1 := by
  rw [dwell,ite_eq_left]
  exact fun j le => (l.stays run quiet j le).trans run.1.symm

theorem longerIff (run : l.run path) (time : 0 < k) :
    1 < dwell path (k+1) ↔ ¬ ∃ y, l.wins 0 y := by
  constructor
  · intro more winner
    rw [l.duration run (fun j lt => by omega) winner (by omega)] at more
    exact Nat.lt_irrefl _ more
  intro quiet
  have step := (run.2 0 (by intro j le; rw [Nat.eq_zero_of_le_zero le,run.1])).2 quiet
  induction k with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero =>
      rw [l.remains run (by intro j lt; rw [Nat.lt_one_iff.mp lt]; exact quiet)]
      decide
    | succ k =>
      rw [dwell]
      split
      · omega
      exact ih (by omega)

end Look
end Wonder
open Wonder

/-- III.52. The initial familiar look ends after one observation.
A novel feature by itself leaves open an immediate rival. Focusing
every probe on a novel mark suffices for the whole interval. -/
theorem p52 (old fresh : Look d r a marks excludes)
    (h : Ground f) (reg : d.Registered r o.subject) (known : old.familiar)
    (quick : old.priority)
    (novel : ∃ z, fresh.focus z ∧ fresh.singular z) :
    Image d r marks excludes old.now old.now old.x ∧
    Image d r marks excludes fresh.now fresh.now fresh.x ∧
    (∃ z j, fresh.focus z ∧ marks z fresh.e j ∧
      (∀ t, t < fresh.now → ¬ a.pattern t j) ∧ ∀ t, ¬ a.responds fresh.now z t) ∧
    (∃ y, old.suggests y) ∧
    (∃ p q, old.run p ∧ fresh.run q) ∧
    ∀ p q, old.run p → fresh.run q → ∀ k, 0 < k →
      dwell p (k+1) = 1 ∧
      (dwell p (k+1) < dwell q (k+1) ↔
        ¬ ∃ z y, fresh.focus z ∧ ¬ fresh.singular z ∧ y ≠ fresh.x ∧
          (∃ t, a.responds fresh.now z t ∧ a.met t y ∧
            Image d r marks excludes t fresh.now y) ∧ fresh.hold 0 < fresh.pull y) ∧
      ((∀ z, fresh.focus z → fresh.singular z) → dwell q (k+1) = k+1) := by
  have move : ∃ y, old.wins 0 y := by
    have pair : ∃ z y, old.paired z y := by
      rcases known with ⟨y,case⟩|all
      · exact ⟨_,y,case⟩
      obtain ⟨z,on⟩ := old.attend
      exact ⟨z,all z on⟩
    obtain ⟨z,y,met⟩ := pair
    have yes := old.recalled h reg met
    exact ⟨y,yes,quick y yes⟩
  obtain ⟨z,on,j,key,new⟩ := novel
  have blocked (t) : ¬ a.responds fresh.now z t := by
    intro yes
    obtain ⟨thenSeen,oldMark,_⟩ := (a.retainedIff t j _).mp (yes j key)
    exact new t thenSeen oldMark
  obtain ⟨y,win⟩ := move
  obtain ⟨p,pp⟩ := old.possible
  obtain ⟨q,qq⟩ := fresh.possible
  refine ⟨old.presented h reg,fresh.presented h reg,
    ⟨z,j,on,fresh.complete z on j key,new,blocked⟩,⟨y,win.1⟩,⟨p,q,pp,qq⟩,?_⟩
  intro p q first second k time
  have one := old.duration first (fun j lt => by omega) ⟨y,win⟩ (show 0+1 ≤ k+1 by omega)
  refine ⟨one,?_,fun all => fresh.remains second
    (fun _ _ ⟨w,yes,_⟩ => fresh.absorbed all ⟨w,yes⟩)⟩
  rw [one,fresh.longerIff second time]
  apply not_congr
  constructor
  · rintro ⟨w,⟨other,g,t,chosen,responds,met,image⟩,power⟩
    have familiar : ¬ fresh.singular g := by
      rintro ⟨j,key,absent⟩
      obtain ⟨earlier,mark,_⟩ := (a.retainedIff _ _ _).mp (responds j key)
      exact absent _ earlier mark
    exact ⟨g,w,chosen,familiar,other,⟨t,responds,met,image⟩,power⟩
  rintro ⟨g,w,chosen,_,other,⟨t,responds,met,image⟩,power⟩
  exact ⟨w,⟨other,g,t,chosen,responds,met,image⟩,power⟩

end Ethica.Proofs.III
