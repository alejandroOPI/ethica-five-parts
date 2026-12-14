import Ethica.Proofs.Sustaining
import Ethica.Proofs.IndefiniteDuration

namespace Ethica.Proofs.III

open I II PartII ExternalDestruction Sustaining IndefiniteDuration

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y : X} {w : W} {nature : X → W → N}

namespace LastingEffort

/-- A path back into the subject ends at one of its immediate
suppliers. That supplier in turn depends on the subject. -/
theorem last (path : Path (Link q) y x) :
    ∃ u, Link q u x ∧ (y = u ∨ Path (Link q) y u) := by
  induction path with
  | edge link => exact ⟨_,link,.inl rfl⟩
  | step edge _ ih =>
    obtain ⟨u,back,rfl|rest⟩ := ih
    · exact ⟨_,back,.inr (.edge edge)⟩
    · exact ⟨_,back,.inr (.step edge rest)⟩

/-- One producer is chosen *before* the horizon. The continuation
law for this particular pair suffices. -/
theorem repeatable {u : X} (law : DatedLaws q)
    (give : Path (Link q) x u) (back : Link q u x) (start : q.present x w 0)
    (again : renews q nature x u w 0)
    (interval : ∀ v n k, n ≤ k → q.present x v 0 → q.present x v k → q.present x v n) :
    ∀ k, ∃ v, nature x w = nature x v ∧ nature u w = nature u v ∧
      ∀ t, t ≤ k → q.present x v t ∧ q.present u v t := by
  intro k
  obtain ⟨v,same,both,first,last⟩ :=
    again.endpoints (transmits law give _ _ start) (Nat.zero_le k)
  have send := law.transmits _ _ back.2.2.1 v
  refine ⟨v,same,both,fun t le => ?_⟩
  have here := interval v t k le (send 0 first) (send k last)
  exact ⟨here,transmits law give _ _ here⟩

end LastingEffort

/-- III.8. Preserve a specific exercise of power, not only the
name of a surviving subject. The same return path works at every
finite horizon. The second clause tests the given history. -/
theorem p8 (laws : DatedLaws q)
    {members : X → Prop} (supply : supplied q members)
    (lossOfSupply : Sustaining.withdrawal q members x)
    (start : q.present x w 0)
    (step : ∀ z, members z → Link q z x → q.present z w 0 → renews q nature x z w 0)
    (interval : ∀ v n k, n ≤ k → q.present x v 0 → q.present x v k → q.present x v n) :
    ∃ u, Path (Link q) x u ∧ Link q u x ∧
      (∀ k, ∃ v, nature x w = nature x v ∧ nature u w = nature u v ∧
        ∀ t, t ≤ k → q.present x v t ∧ q.present u v t) ∧
      (replacements q x w ↔ ∀ t, q.present x w t ∧ q.present u w t) := by
  obtain ⟨u,inside,back,give⟩ := returningSource supply lossOfSupply
  have active := transmits laws give w
  have again := step u inside back (active 0 start)
  refine ⟨u,give,back,LastingEffort.repeatable laws give back start again interval,?_⟩
  rw [replacementsOfSource laws start (fun n on => ⟨u,back,active n on⟩)]
  exact ⟨fun on t => ⟨on t,active t (on t)⟩,fun on t => (on t).1⟩

end Ethica.Proofs.III
