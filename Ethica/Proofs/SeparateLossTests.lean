import Ethica.Proofs.SeparateLoss
import Ethica.Proofs.EasierChecksTests

namespace Ethica.Proofs.IV.SeparateLossTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.DatedAffect
open III.HelpfulImageTests III.StrengthOfDesireTests
open EasierChecks EasierChecksTests SeparateLoss

/-- The restriction holds at all dates, even before selecting trials. -/
theorem linked (t : Nat) : available d account t 6 → available d account t 5 := by
  intro on
  have work := (PossibleReturn.route need (show panel 6 from .inr rfl)).mpr on
  have state : stage t = .encounter ∨ stage t = .recall :=
    ((actionIff t 6).mp work).2.2
  apply (PossibleReturn.route need (show panel 5 from .inl rfl)).mp
  exact (actionIff t 5).mpr ⟨.inl rfl,rfl,by rcases state with h|h <;> rw [h] <;> decide⟩

theorem noMenu {E : Type} (others : E → Pleasure circuit) (l r : Nat) (distinct : l ≠ r) :
    ¬ quenchesMore others (plan l r) 4 3 2 := by
  intro yes
  obtain ⟨e,off,on⟩ := (SeparateLoss.pair (plan l r) others
    (good 4 (by decide)) (good 3 (by decide)) (good 2 (by decide))
    (x := 5) (y := 6) (fun _ test => test) at4 at3 at2
    (usable _ _ _) (usable _ _ _) distinct).mp yes
  exact off (linked _ on)

/-- The universal obstruction holds even if the plan merges
the operations. Every outcome is comparable to the smaller trial. -/
theorem allPlans {E : Type} (others : E → Pleasure circuit) (m : circuit.Means)
    (engaged : ∃ x, circuit.wants m 4 3 true x) :
    ¬ quenchesMore others m 4 3 2 := by
  intro yes
  obtain ⟨e,up,down⟩ := crossing m others (good 4 (by decide)) (good 3 (by decide))
    engaged yes
  have off : ¬ body d account panel (others e).result 5 := by
    intro work
    exact up fun z on => ((at3 z).mp on).symm ▸ work
  apply down
  intro y on
  rcases on.1 with rfl|rfl
  · exact (at3 5).mpr rfl
  exact (off ((PossibleReturn.route need (.inl rfl)).mpr
    (linked _ ((PossibleReturn.route need (.inr rfl)).mp on)))).elim

theorem together :
    easier (asks menu) (opposes circuit) weak strong ∧
      ∀ (E : Type) (others : E → Pleasure circuit), ¬ quenchesMore others (plan 3 5) 4 3 2 :=
  ⟨EasierChecksTests.strict.2.2.2.2,fun _ others => noMenu others 3 5 (by decide)⟩

end Ethica.Proofs.IV.SeparateLossTests
