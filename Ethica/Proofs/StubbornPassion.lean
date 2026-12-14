import Ethica.Proofs.PersistentPassion

namespace Ethica.Proofs.IV.StubbornPassion

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.KindsOfAffect PersistentPassion PassionStrength

variable {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {base k : Nat} {up : Bool}
  (s : Series c base up E)

/-- Only the joint inputs on the panel need repeat. Encounters,
subjects' further perceptions and courses outside it may differ. -/
def represents (a z : E) :=
  ∀ t, mine d r panel (s.date a t) = mine d r panel (s.date z t) ∧
    ∀ e, mine d r panel (s.date a t) e →
      (others d r panel (s.date a t) e ↔ others d r panel (s.date z t) e)

def roster (choices : List E) :=
  ∀ a, ∃ z ∈ choices, represents s a z

def fixed (a : E) (e : X) := ∀ t, force c base (s.date a t) up e

theorem transport {a z} (same : represents s a z) :
    ∀ t, force c base (s.date a t) up = force c base (s.date z t) up := by
  intro t
  rw [readings c s.initial (s.tested a t),readings c s.initial (s.tested z t),
    (overlap c.need (same t).1).mpr (same t).2]

/-- Finitely many questions give a last first failure. The date
depends on the courses and need not be computable from the size. -/
private theorem uniform {Y : Type} (bad : Y → Nat → Prop) (ys : List Y) :
    ∃ h, ∀ y ∈ ys, (∃ t, bad y t) → ∃ t, t ≤ h ∧ bad y t := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨h,prior⟩ := ih
    by_cases miss : ∃ t, bad y t
    · obtain ⟨t,off⟩ := miss
      refine ⟨h+t,fun z mem fail => ?_⟩
      rcases List.mem_cons.mp mem with rfl|old
      · exact ⟨t,by omega,off⟩
      obtain ⟨u,le,no⟩ := prior z old fail
      exact ⟨u,by omega,no⟩
    exact ⟨h,fun z mem fail => prior z ((List.mem_cons.mp mem).resolve_left
      (fun eq => miss (eq ▸ fail))) fail⟩

theorem cutoff {choices : List E} (cover : roster s choices)
    {tests : List X} (finite : ∀ e, panel e → e ∈ tests) :
    ∃ h, ∀ a, s.lasting h a = fixed s a := by
  let pairs := choices.flatMap fun z => tests.map fun e => (z,e)
  obtain ⟨h,endAt⟩ := uniform
    (fun p : E × X => fun t => ¬ force c base (s.date p.1 t) up p.2) pairs
  refine ⟨h,fun a => funext fun e => propext ⟨fun early t => ?_,fun all t _ => all t⟩⟩
  obtain ⟨z,mem,same⟩ := cover a
  have known : e ∈ tests := finite e (early 0 (Nat.zero_le _)).1
  have both : (z,e) ∈ pairs := List.mem_flatMap.mpr
    ⟨z,mem,List.mem_map.mpr ⟨e,known,rfl⟩⟩
  rw [transport s same]
  apply Classical.byContradiction
  intro no
  obtain ⟨u,le,off⟩ := endAt (z,e) both ⟨t,no⟩
  exact off ((congrFun (transport s same u) _).mp (early u le))

/-- Under these finiteness conditions, separate tests for every
finite horizon supply a single winning course for all time. -/
theorem foreverIff {choices : List E} (cover : roster s choices)
    {tests : List X} (finite : ∀ e, panel e → e ∈ tests)
    (pool : ∀ h, s.pools h) :
    (∃ a, Fits (fixed s a) (k+1)) ↔ ∀ h, Fits (s.possible h) (k+1) := by
  constructor
  · rintro ⟨a,pick,each,inj⟩ h
    exact ⟨pick,fun j t _ => ⟨a,(congrFun (s.result a t) _).mp (each j t)⟩,inj⟩
  intro possible
  obtain ⟨h,eq⟩ := cutoff s cover finite
  obtain ⟨pick,each,inj⟩ := possible h
  obtain ⟨a,all⟩ := s.together (pool h) pick each
  exact ⟨a,pick,fun j => (congrFun (eq a) _).mp (all j),inj⟩

/-- In the loss case one can ask for passivity at the very
answers which outnumber all competitors, and test each change
against the external inputs of IV.5. -/
theorem passive {s : Series c base false E}
    (before : ∀ a t, mine d r panel base = mine d r panel (s.date a t))
    (ways : ∀ a t e, panel e → ActiveLimit.alternatives c (s.date a t) e)
    {rest : X → Prop} (count : ∀ a t, Capacity (body d r rest (s.date a t)) k)
    (winner : ∃ a, Fits (fixed s a) (k+1)) :
    ∃ a, ∀ t, moreWays (body d r rest (s.date a t))
      (fun e => thoughts d r panel base (s.date a t) false e ∧
        OriginOfAction.passion (d.during (s.date a t)) c.t c.m (i.idea o.subject) (c.wire e) ∧
        PassionStrength.joint d r base (s.date a t) e) := by
  obtain ⟨a,pick,all,inj⟩ := winner
  refine ⟨a,fun t => ⟨k+1,⟨pick,fun j => ?_,inj⟩,
    fun many => Nat.not_succ_le_self k ((count a t).2 _ many)⟩⟩
  have hit := all j t
  have loss := (congrFun (thinkingChange c s.initial (s.tested a t) false) _).mp hit
  exact ⟨loss,(ActiveLimit.declined c s.initial (s.tested a t) loss (ways a t _ hit.1)).2.1,
    (renewed c s.initial (s.tested a t) (before a t) hit).1.2.2⟩

end Ethica.Proofs.IV.StubbornPassion
