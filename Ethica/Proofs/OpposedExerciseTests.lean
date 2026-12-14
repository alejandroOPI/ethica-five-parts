import Ethica.Proofs.OpposedExercise
import Ethica.Proofs.CommonPowerTests
import Ethica.Proofs.CounteringAffectTests

namespace Ethica.Proofs.IV.OpposedExerciseTests

open I II III PartIII III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImage III.HelpfulImageTests III.StrengthOfDesireTests II.IdeaEvents
open CommonPower ConsciousValue OpposedExercise

theorem controlled : control (day 4) (day 3) account panel 1 := by
  rintro _ _ (rfl|rfl) yes
  · refine ⟨(),?_,?_⟩
    · intro z ne act
      have eq : z = 1 := act.2.1
      exact (ne eq).elim
    intro z ne act
    have eq : z = 11 := act.2.1
    exact (ne eq).elim
  exact ((by simp [live] : ¬ live (true,.idle) 6) yes).elim

theorem pass : inherits (CommonPowerTests.basis false) account panel (d.date 3) := by
  rintro z e (rfl|rfl) ⟨req,rule,key,_⟩
  all_goals change Rule _ req at rule; cases rule <;> try simp [pair] at key
  all_goals try contradiction
  all_goals try exact fun _ h => by subst z; exact h
  all_goals rcases key with rfl|rfl <;> exact fun _ h => h

theorem carrier (n : Nat) (later : 2 ≤ n) : input account (d.date n) 1 4 :=
  ⟨_,Rule.trace,rfl,by rintro _ rfl; exact ⟨rfl,patternAt _ later⟩⟩

theorem arrival : d.event 4 1 7 := ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩

/-- The body and the incoming affection both express extension.
The trace at 4 is present in both performances. Its load fits
alongside 5 and cannot account for the excess. The body survives. -/
theorem fatigue :
    felt circuit 1 4 3 false ∧ reflected circuit 1 4 3 5 ∧
    shares circuit.p 1 7 ∧ circuit.calls 3 4 false 5 ∧
    ¬ Compatible (CounteringAffect.exercises account 1) 7 5 ∧
    frame.holds (d.date 4) 1 ∧ input account (d.date 4) 1 7 ∧
    input account (d.date 3) 1 4 ∧ input account (d.date 4) 1 4 ∧
    ∃ budget : HinderingImage.Resource account 1 5,
      budget.load 4 < budget.load 7 ∧ account.exerts (d.date 3) 1 5 ∧
      ∀ w, input account w 1 7 → ¬ account.exerts w 1 5 := by
  have on := (at3 5).mpr rfl
  obtain ⟨_,sad,aware,_,shared,call,_,_,oppose,budget,strict,_,used,_,cannot⟩ :=
    IV.p30 circuit (CommonPowerTests.passage false)
      (CommonPowerTests.explain false) (good 4 (by decide)) (good 3 (by decide))
      controlled (fun sub => (by decide : (1 : Nat) ≠ 0) (only sub))
      pass ConsciousValueTests.evidence (by rintro _ (rfl|rfl) <;> rfl)
      (fun e _ v _ => (HelpfulImageTests.dated (ideas.idea e) v).mpr) arrival on
      (fun sub => (by decide : (7 : Nat) ≠ 0) (only sub)) (fun _ h => h)
      (CounteringAffectTests.pressure _ (.inl rfl)) cap4
      (fun a hit => (at4 a hit).elim)
  have stays := carrier 3 (by decide)
  exact ⟨sad,aware,shared,call,oppose,rfl,(reg.laws 4).active _ _ o.includes arrival,
    stays,carrier 4 (by decide),budget,strict _ (alongside budget stays on.2.choose_spec),
    used,cannot⟩

/-- The preceding loss is also consciously felt. Every bodily
event present at the lower endpoint can coexist with the lost
exercise. There is no opposing arrival of the required kind. -/
theorem withdrawalOnly :
    felt circuit 4 3 2 false ∧ circuit.calls 2 3 false 6 ∧
    shares circuit.p 1 4 ∧ input account (d.date 3) 1 4 ∧
    ∀ z, d.event 3 1 z →
      ¬ (CounteringAffect.exercises account 1).canDestroy z 6 ∧
      ¬ CounteringAffect.crowds account 1 z 6 := by
  have hits := CommonPowerTests.goodAndBad
  have none := withdrawal circuit CounteringAffectTests.withdrawal.1 ((at2 6).mpr (.inr rfl))
  exact ⟨hits.1 false,CounteringAffectTests.withdrawal.2.1.2,hits.2.1,
    carrier 3 (by decide),fun z event => ⟨none z event,fun pressure =>
      none z event (CounteringAffect.excludes pressure).1⟩⟩

end Ethica.Proofs.IV.OpposedExerciseTests
