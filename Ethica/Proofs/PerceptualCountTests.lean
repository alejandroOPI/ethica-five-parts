import Ethica.Proofs.PerceptualCounts
import Ethica.Proofs.Continuity

namespace Ethica.Proofs.III.PerceptualCountTests

open I.Witness V PerceptualCounts

/-- In the report model of II.14, the same body has b events
numbered 2,4,... . The mind also registers the ideas of t other
modes numbered 3,5,... . These modes never become bodily events. -/
def trial (b t : Nat) : II.Mind presentation := { observer with
  event x e := (x = 1 ∧ ∃ j : Fin b, e = 2*j.val+2) ∨ (x ≠ 1 ∧ e = 1)
  sees y := (∃ j : Fin b, y = presentation.idea (2*j.val+2)) ∨
    (∃ j : Fin t, y = presentation.idea (2*j.val+3))
  localize := by
    rintro _ (⟨_,j,rfl⟩|⟨bad,_⟩) _
    · exact Or.inl ⟨j,rfl⟩
    · exact (bad rfl).elim
  occurrence := fun _ _ _ => Or.inr rfl
  discriminate := by
    intro x ne
    refine ⟨1,Or.inr ⟨ne,rfl⟩,?_⟩
    rintro (⟨j,eq⟩|⟨j,eq⟩) <;>
      have hit := congrArg presentation.object eq <;>
      rw [presentation.faithful,presentation.faithful] at hit <;> omega }

abbrev events (b t : Nat) := (trial b t).event (trial b t).body
abbrev perceptions (b t : Nat) := (trial b t).sees
abbrev others (b t : Nat) := Extra presentation (events b t) (perceptions b t)

theorem represented (b t : Nat) : ∀ e, events b t e → perceptions b t (presentation.idea e) :=
  fun e h => (trial b t).localize _ h ((trial b t).occurrence _ e h)

theorem physical (b t : Nat) : Capacity (events b t) b := by
  apply (listCapacity _ _).mp
  refine ⟨fun j => 2*j.val+2,fun {_ _} eq => Fin.ext (by dsimp at eq; omega),fun x => ?_⟩
  change ((1 = 1 ∧ ∃ j : Fin b, x = 2*j.val+2) ∨ (1 ≠ 1 ∧ x = 1)) ↔ _
  simp [eq_comm]

theorem unrelated (b t : Nat) : Capacity (others b t) t := by
  apply (listCapacity _ _).mp
  refine ⟨fun j => presentation.idea (2*j.val+3),?_,fun y => ⟨?_,?_⟩⟩
  · intro j k eq
    have same := congrArg presentation.object eq
    rw [presentation.faithful,presentation.faithful] at same
    exact Fin.ext (by omega)
  · rintro ⟨(⟨j,rfl⟩|⟨j,rfl⟩),no⟩
    · exact (no ⟨_,Or.inl ⟨rfl,j,rfl⟩,rfl⟩).elim
    · exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    refine ⟨Or.inr ⟨j,rfl⟩,?_⟩
    rintro ⟨_,(⟨_,k,rfl⟩|⟨bad,_⟩),eq⟩
    · have same := congrArg presentation.object eq
      rw [presentation.faithful,presentation.faithful] at same
      omega
    · exact bad rfl

theorem mental (b t : Nat) : Capacity (perceptions b t) (b+t) :=
  splitCount (represented b t) (physical b t) (unrelated b t)

/-- Every old bodily event remains, a new one occurs, and every
finite family transfers at each occasion. The total number of
perceptions falls from four to three. All are canonical ideas. -/
theorem reversal :
    I.Ground frame ∧
    (∀ e, events 1 3 e → events 2 1 e) ∧ events 2 1 4 ∧ ¬ events 1 3 4 ∧
    (∀ k, Fits (events 1 3) k → Fits (perceptions 1 3) k) ∧
    (∀ k, Fits (events 2 1) k → Fits (perceptions 2 1) k) ∧
    Capacity (events 1 3) 1 ∧ Capacity (events 2 1) 2 ∧
    Capacity (perceptions 1 3) 4 ∧ Capacity (perceptions 2 1) 3 ∧
    Fits (perceptions 1 3) 4 ∧ ¬ Fits (perceptions 2 1) 4 := by
  refine ⟨ground,?_,Or.inl ⟨rfl,1,rfl⟩,?_,forwardCapacity ground (trial 1 3),
    forwardCapacity ground (trial 2 1),physical 1 3,physical 2 1,mental 1 3,mental 2 1,
    (mental 1 3).1,fun fit => (by decide : ¬ 4 ≤ 2+1) ((mental 2 1).2 _ fit)⟩
  · rintro e (⟨_,j,rfl⟩|⟨bad,_⟩)
    · exact Or.inl ⟨rfl,Fin.castLE (by decide : 1 ≤ 2) j,rfl⟩
    · exact (bad rfl).elim
  · rintro (⟨_,j,eq⟩|⟨bad,_⟩)
    · omega
    · exact bad rfl

/-- Losing one other idea exactly cancels one new bodily event.
Two new bodily events overcome that same loss. -/
theorem threshold :
    Capacity (perceptions 1 2) 3 ∧ Capacity (perceptions 2 1) 3 ∧
    Capacity (perceptions 3 1) 4 ∧ ¬ Fits (perceptions 2 1) 4 ∧ Fits (perceptions 3 1) 4 := by
  have tie := strictIff (represented 1 2) (represented 2 1) (physical 1 2) (physical 2 1)
    (mental 1 2) (mental 2 1) (unrelated 1 2) (unrelated 2 1) (by decide)
  have gain := strictIff (represented 1 2) (represented 3 1) (physical 1 2) (physical 3 1)
    (mental 1 2) (mental 3 1) (unrelated 1 2) (unrelated 3 1) (by decide)
  exact ⟨mental 1 2,mental 2 1,mental 3 1,
    fun h => (by decide : ¬ 2-1 < 2-1) (tie.mp ((mental 2 1).2 _ h)),
    (fitsIffCount (mental 3 1) 4).mpr (gain.mpr (by decide))⟩

/-- The counts differ at both stages. The mental scale still
tracks the order of the physical scale, even with other ideas. -/
theorem withExtras (b c t : Nat) (present : 0 < t) :
    ¬ ReportsOnly (trial b t) ∧ ¬ ReportsOnly (trial c t) ∧
    (2*b < 2*c ↔ b+t+4 < c+t+4) := by
  have other (k) : ¬ ReportsOnly (trial k t) := by
    intro exclusive
    obtain ⟨family,ok,_⟩ := (unrelated k t).1
    have h := ok ⟨0,present⟩
    exact h.2 ⟨_,exclusive _ h.1⟩
  exact ⟨other b,other c,(stableComparison (represented b t) (represented c t)
    (physical b t) (physical c t) (mental b t) (mental c t) (unrelated b t) (unrelated c t)
    (physical := fun n => 2*n) (mental := fun n => n+4)
    (by intros; omega) (by intros; omega)).1⟩

end Ethica.Proofs.III.PerceptualCountTests
