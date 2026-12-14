import Ethica.Proofs.PassionStrength
import Ethica.Proofs.Comparative

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.RecalledAffect III.KindsOfAffect II.BodilyDispositions PassionStrength

namespace PersistentPassion

variable {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {base : Nat} {up : Bool}

/-- Choices of encounter and subsequent circumstances. One choice
determines an entire course. The stronger causal reading in which
the encounter alone fixes all later inputs is not assumed. -/
structure Series (c : Circuit d r panel) (base : Nat) (up : Bool) (E : Type) where
  source : E → X
  atDate : E → Nat
  mark : E → X
  date : E → Nat → Nat
  contact : ∀ a, BodilyDispositions.contact d.event r d.date (atDate a) o.subject (source a) (mark a)
  following : ∀ a t, atDate a ≤ date a t
  initial : c.Trial base
  tested : ∀ a t, c.Trial (date a t)

namespace Series

variable (s : Series c base up E)

/-- Compare readiness of the subject and completion of the other
requirements of one causal rule, separately at each date. -/
def responds (a : E) (t : Nat) :=
  RecalledAffect.shift up
    (fun y => mine d r panel base y ∧ others d r panel base y)
    (fun y => mine d r panel (s.date a t) y ∧ others d r panel (s.date a t) y)

theorem result (a : E) (t : Nat) :
    force c base (s.date a t) up = s.responds a t := by
  exact ((IV.p5 c (b := up) (s := s.date a) s.initial (s.tested a)).1 t).2

/-- Pooling requires one encounter that retains all responses of
two others at their respective delays. It is enough to verify it
for the rule inputs, without an addition law for intensities. -/
def pools (h : Nat) :=
  ∀ a b, ∃ z, ∀ t, t ≤ h → ∀ e, s.responds a t e ∨ s.responds b t e → s.responds z t e

/-- The same affected exercises must persist through the interval. -/
def lasting (h : Nat) (a : E) (e : X) := ∀ t, t ≤ h → force c base (s.date a t) up e

def possible (h : Nat) (e : X) := ∀ t, t ≤ h → ∃ a, s.responds a t e

def dominates (rest : X → Prop) (h : Nat) :=
  ∃ a, ∃ n, Fits (s.lasting h a) n ∧
    ∀ t, t ≤ h → ¬ Fits (body d r (fun e => rest e ∧ ¬ panel e) (s.date a t)) n

theorem one {h : Nat} (pool : s.pools h) {y : X} (possible : s.possible h y) :
    ∃ a, s.lasting h a y := by
  have through (k : Nat) (le : k ≤ h) : ∃ a, s.lasting k a y := by
    induction k with
    | zero =>
      obtain ⟨a,hit⟩ := possible 0 le
      exact ⟨a,fun t early => by rw [show t = 0 by omega,s.result]; exact hit⟩
    | succ k ih =>
      obtain ⟨a,old⟩ := ih (by omega)
      obtain ⟨b,hit⟩ := possible (k+1) le
      obtain ⟨z,take⟩ := pool a b
      refine ⟨z,fun t early => ?_⟩
      rw [s.result]
      apply take t (Nat.le_trans early le)
      by_cases eq : t = k+1
      · exact .inr (eq.symm ▸ hit)
      exact .inl ((congrFun (s.result a t) y).mp (old t (by omega)))
  exact through h (Nat.le_refl _)

/-- Pool first across dates, then across exercises. -/
theorem together {h : Nat} (pool : s.pools h) {n : Nat}
    (family : Fin (n+1) → X) (each : ∀ k, s.possible h (family k)) :
    ∃ a, ∀ k, s.lasting h a (family k) := by
  induction n with
  | zero =>
    obtain ⟨a,yes⟩ := s.one pool (each 0)
    exact ⟨a,fun k => (show (0 : Fin 1) = k by omega) ▸ yes⟩
  | succ n ih =>
    obtain ⟨a,left⟩ := s.one pool (each 0)
    obtain ⟨b,right⟩ := ih (fun k => family k.succ) (fun k => each _)
    obtain ⟨z,take⟩ := pool a b
    refine ⟨z,fun k t le => ?_⟩
    rw [s.result]
    apply take t le
    cases k using Fin.cases with
    | zero => exact .inl ((congrFun (s.result a t) _).mp (left t le))
    | succ k => exact .inr ((congrFun (s.result b t) _).mp (right k t le))

theorem continues {rest : X → Prop} {h : Nat} (win : s.dominates rest h) :
    ∃ a, (d.during (s.atDate a)).sees (i.idea (s.mark a)) ∧
      IncludesNature f (s.mark a) (s.source a) ∧
      persists c base (s.date a) up h ∧
      ∃ e, ∀ t, t ≤ h → thoughts d r panel base (s.date a t) up e := by
  obtain ⟨a,n,⟨pick,all,_⟩,stop⟩ := win
  have pos : 0 < n := by
    cases n with
    | succ => omega
    | zero => exact (stop 0 (Nat.zero_le _) ⟨Fin.elim0,fun k => Fin.elim0 k,
        fun {_ _} _ => Subsingleton.elim _ _⟩).elim
  let k : Fin n := ⟨0,pos⟩
  exact ⟨a,d.represented c.ground c.reg _ _ (s.contact a).1,
    (II.p16 c.ground.cognition (physical d.event r d.date _) (s.contact a)).2.1,
    fun t le => ⟨_,all k t le⟩,pick k,fun t le =>
      (congrFun (thinkingChange c s.initial (s.tested a t) up) _).mp (all k t le)⟩

/-- An IV.3 ascent can furnish the pooling condition if the tested
encounters can meet progressively stronger sources and the input
responses are monotone in their power. -/
theorem byPower {rank : PowerOrder X} {singular : X → Prop} {h : Nat}
    (ax : Stronger rank singular)
    (member : ∀ a, singular (s.source a))
    (compare : ∀ a b, rank.less (s.source a) (s.source b) ∨
      s.source a = s.source b ∨ rank.less (s.source b) (s.source a))
    (access : ∀ x, singular x → ∃ a, x = s.source a ∨ rank.less x (s.source a))
    (mono : ∀ a b, rank.less (s.source a) (s.source b) →
      ∀ t, t ≤ h → ∀ e, s.responds a t e → s.responds b t e) :
    s.pools h := by
  intro a b
  have higher (u : E) : ∃ v, rank.less (s.source u) (s.source v) := by
    obtain ⟨⟨x,sing,_,le⟩,_⟩ := IV.p3 rank singular ax _ (member u)
    obtain ⟨v,rfl|gt⟩ := access x sing
    · exact ⟨v,le⟩
    exact ⟨v,rank.trans le gt⟩
  have pair : ∃ z, rank.less (s.source a) (s.source z) ∧ rank.less (s.source b) (s.source z) := by
    rcases compare a b with lt|eq|gt
    · obtain ⟨z,large⟩ := higher b
      exact ⟨z,rank.trans lt large,large⟩
    · obtain ⟨z,large⟩ := higher b
      exact ⟨z,eq.symm ▸ large,large⟩
    obtain ⟨z,large⟩ := higher a
    exact ⟨z,large,rank.trans gt large⟩
  obtain ⟨z,left,right⟩ := pair
  exact ⟨z,fun t le e yes => yes.elim (mono _ _ left t le e) (mono _ _ right t le e)⟩

end Series
end PersistentPassion

open PersistentPassion

/-- IV.6. Keep the other actions disjoint from the affected panel.
For a fixed number of available competitors, independent tests at
each delay suffice if the encounters admit pooling. -/
theorem p6 {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
    {c : Circuit d r panel} {base h k : Nat} {up : Bool}
    (s : PersistentPassion.Series c base up E) (rest : X → Prop)
    (disjoint : ∀ e, panel e → ¬ rest e)
    (count : ∀ a t, t ≤ h → Capacity (body d r rest (s.date a t)) k)
    (pool : s.pools h) :
    s.dominates rest h ↔ Fits (s.possible h) (k+1) := by
  have eq : (fun e => rest e ∧ ¬ panel e) = rest := by
    funext e
    exact propext ⟨And.left,fun yes => ⟨yes,fun hit => disjoint e hit yes⟩⟩
  rw [Series.dominates,eq]
  constructor
  · rintro ⟨a,n,⟨pick,yes,inj⟩,small⟩
    have gt : k < n := by
      by_cases le : n ≤ k
      · obtain ⟨family,ok,distinct⟩ := (count a 0 (Nat.zero_le _)).1
        exact (small _ (Nat.zero_le _) ⟨fun j => family (Fin.castLE le j),fun _ => ok _,
          fun {_ _} eq => Fin.ext (congrArg (@Fin.val k) (distinct eq))⟩).elim
      omega
    exact ⟨fun j => pick (Fin.castLE gt j),fun j t le =>
      ⟨a,(congrFun (s.result a t) _).mp (yes _ t le)⟩,
      fun {_ _} eq => Fin.ext (congrArg (@Fin.val n) (inj eq))⟩
  rintro ⟨pick,each,inj⟩
  obtain ⟨a,all⟩ := s.together pool pick each
  exact ⟨a,k+1,⟨pick,all,inj⟩,fun t le many =>
    Nat.not_succ_le_self k ((count a t le).2 _ many)⟩

end Ethica.Proofs.IV
