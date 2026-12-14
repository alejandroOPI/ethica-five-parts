import Ethica.Proofs.ExtremeRevision

namespace Ethica.Proofs.IV.ExtremeRevisionTests
open II ExtremeRevision PraisedEstimate SelfError

/-- Give the player no information about how many of two entries
she can make. She starts at zero. -/
def blank : Judgment (Fin 3) Unit Nat where
  signal _ := ()
  reality v := v.val
  interpret _ := 0
  supported _ := ⟨0,rfl,rfl⟩

theorem allOpen (s : Fin 3) : ignorant blank s 2 :=
  fun k le => ⟨⟨k,by omega⟩,rfl,rfl⟩

theorem pride : estimate (revise blank 2 2) 0 = 2 ∧
    estimate (revise blank 2 1) 0 ≠ 2 := by
  rw [← upward (j := blank) (s := 0) rfl rfl,← upward (j := blank) (s := 0) rfl rfl]
  rw [extremeRevision _ _ _ _ _ rfl, ne_eq, extremeRevision _ _ _ _ _ rfl]
  exact ⟨⟨Nat.le_refl _,criterion.mp (allOpen 0)⟩, fun h => absurd h.1 (by decide)⟩

theorem dejection : steps blank 2 2 2 false = 2 ∧ level 2 false 2 = 0 :=
  ⟨(extremeRevision _ _ _ _ _ rfl).mpr ⟨Nat.le_refl _,criterion.mp (allOpen 2)⟩,rfl⟩

/-- A signal reports whether precisely one entry is possible.
When the answer is negative, the player guesses two. -/
def paired : Judgment (Fin 3) Bool Nat where
  signal s := decide (s.val = 1)
  reality v := v.val
  interpret yes := if yes then 1 else 2
  supported s := by
    by_cases eq : s.val = 1
    · exact ⟨1,by simp [eq],by simp [eq]⟩
    exact ⟨2,by simp [eq],by simp [eq]⟩

theorem jump :
    estimate paired 0 = 2 ∧ paired.reality 0 = 0 ∧
    Profiles.Settled paired.signal (fun v => paired.reality v = 1) 0 ∧
    (∃ n, wrong paired 0 (n ≤ ·) ∧ openQuestion paired 0 (n ≤ ·) ∧
       ¬ Profiles.Settled paired.signal (fun v => n ≤ paired.reality v) 0) ∧
    ∀ fuel, steps paired 0 2 fuel true ≠ 2 := by
  have answer : Profiles.Settled paired.signal (fun v => paired.reality v = 1) 0 := by
    intro v same
    simp [paired] at same ⊢
    exact same
  refine ⟨rfl,rfl,answer,MisplacedEsteem.witness (by decide),?_⟩
  intro fuel full
  exact ((extremeRevision paired 0 2 fuel true rfl).mp full).2 (· = 1)
    ⟨1,by decide,fun eq => absurd (eq.mp rfl) (by decide)⟩ answer

end Ethica.Proofs.IV.ExtremeRevisionTests
