import Ethica.Proofs.Resistance
import Ethica.Proofs.CounteringAffectTests

namespace Ethica.Proofs.IV.ResistanceTests

open I II III PartIII StrengthOfDesire StrengthOfDesire.Circuit PowerVariation
open HinderingImage PassionStrength Resistance HelpfulImageTests StrengthOfDesireTests
open CounteringAffectTests (tie partialCheck withdrawal)

/-- Either partner costs two. The additional demand from 7 is
four. This is a separate scale from the number of calls. -/
def resources : Resource account 1 6 where
  limit _ := 5
  cost y := if y = 3 ∨ y = 4 then 2 else 0
  load z := if z = 7 then 4 else 0
  joint := by
    intro w z y used active
    by_cases eq : z = 7
    · subst z
      have tired : w.2 = Scene.fatigue := used.2
      have no : ¬ (y = 3 ∨ y = 4) := by
        rintro (rfl|rfl) <;> simp [account,acts,live,tired] at active
      simp [no]
    rw [ite_eq_right eq]
    split <;> decide

theorem three : peak (d := d) resources 2 3 := by
  constructor
  · refine ⟨_,Rule.fresh,?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨⟨rfl,.inl rfl⟩,by decide⟩
    exact ⟨⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,by decide⟩
  rintro ⟨req,law,all⟩
  change Rule 6 req at law
  cases law with
  | general _ _ _ bad => exact bad rfl
  | old => exact (by decide : ¬ 4 + 2 ≤ 5) (all 3 (.inr rfl)).2
  | fresh => exact (by decide : ¬ 4 + 2 ≤ 5) (all 4 (.inr rfl)).2

theorem kept : stays (d := d) resources 2 4 := by
  intro y earlier fits
  rcases (show y = 1 ∨ y = 3 ∨ y = 4 ∧ Scene.recall = Scene.recall from earlier.2)
    with rfl|rfl|⟨rfl,_⟩
  · exact ⟨rfl,.inl rfl⟩
  · have bad : Scene.recall = Scene.encounter := earlier.1
    cases bad
  exact ((by decide : ¬ 4 + 2 ≤ 5) (fits 7 ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩)).elim

theorem twoMeasures :
    force circuit 4 2 true = force circuit 2 4 false ∧
    force circuit 2 4 false 6 ∧
    d.event 4 1 7 ∧ ¬ d.event 2 1 7 ∧ (d.during 4).sees (ideas.idea 7) ∧
    3 < resources.load 7 := by
  obtain ⟨down,_,z,hit,fresh,seen,over⟩ :=
    must circuit resources (good 4 (by decide)) (good 2 (by decide)) (good 4 (by decide))
      partialCheck.1 (tie.1 6 partialCheck.1) three (Nat.le_refl _) kept
  have eq : z = 7 := by
    apply Classical.byContradiction
    intro h
    simp [resources,h] at over
  subst z
  exact ⟨tie.2.2.2.2.1,down,hit,fresh,seen,over⟩

theorem excluded : ¬ force circuit 4 4 true 6 := by
  apply blocks circuit resources (good 4 (by decide)) (good 4 (by decide)) three
    (Nat.le_refl _) _ twoMeasures.2.2.1 twoMeasures.2.2.2.2.2
  intro y now
  rcases (show y = 1 ∨ y = 3 ∨ y = 4 ∧ Scene.fatigue = Scene.recall from now.2)
    with rfl|rfl|⟨_,bad⟩
  · exact ⟨rfl,.inl rfl⟩
  · have bad : Scene.fatigue = Scene.encounter := now.1
    cases bad
  cases bad

theorem disappears :
    force circuit 4 2 true 6 ∧ ¬ force circuit 4 3 true 6 ∧
    (∀ z, d.event 3 1 z → resources.load z ≤ 3) ∧
    ¬ stays (d := d) resources 2 3 := by
  have small (z) (hit : d.event 3 1 z) : resources.load z ≤ 3 := by
    have no : z ≠ 7 := by
      rintro rfl
      have bad : Scene.idle = Scene.fatigue := hit.2.2
      cases bad
    simp [resources,no]
  refine ⟨partialCheck.1,withdrawal.2.2,small,fun keep => ?_⟩
  obtain ⟨_,_,z,hit,_,_,over⟩ :=
    must circuit resources (good 4 (by decide)) (good 2 (by decide)) (good 3 (by decide))
      partialCheck.1 withdrawal.2.2 three (Nat.le_refl _) keep
  exact Nat.not_lt_of_ge (small z hit) over

/-- Use the original one-unit budgets from the two-call tie. -/
def contest : Contest account 1 panel where
  plan := CounteringAffectTests.budget
  load z := if z = 7 then 1 else 0
  common _ _ := rfl

theorem persistsIfAffordable (e) (check : panel e) :
    stays (d := d) (contest.plan e check) 2 4 := by
  intro y early fits
  have small := fits 7 ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩
  rcases check with rfl|rfl
  · simp [contest,CounteringAffectTests.budget] at small
  rcases (show y = 1 ∨ y = 3 ∨ y = 4 ∧ Scene.recall = Scene.recall from early.2)
    with rfl|rfl|⟨rfl,_⟩
  · exact ⟨rfl,.inl rfl⟩
  · exact ((by decide : ¬ 1 + 1 ≤ 1) small).elim
  exact ((by decide : ¬ 1 + 1 ≤ 1) small).elim

theorem noFreshSupply (e) (yes : force circuit 4 2 true e) (y) :
    account.exerts (d.date 4) y e → account.exerts (d.date 2) y e := by
  intro now
  rcases yes.1 with rfl|rfl
  · exact (now.2.2 rfl).elim
  rcases (show y = 1 ∨ y = 3 ∨ y = 4 ∧ Scene.fatigue = Scene.recall from now.2)
    with rfl|rfl|⟨_,bad⟩
  · exact ⟨rfl,.inl rfl⟩
  · have bad : Scene.fatigue = Scene.encounter := now.1
    cases bad
  cases bad

theorem whole :
    force circuit 4 2 true = force circuit 2 4 false ∧
    (∀ e, force circuit 4 2 true e → circuit.calls 2 4 false e) ∧
    d.event 4 1 7 ∧ ¬ d.event 2 1 7 ∧
    withstand circuit contest 4 2 0 ∧ ¬ withstand circuit contest 4 2 1 ∧
    CounteringAffect.checked circuit 4 2 4 true := by
  obtain ⟨all,z,n,hit,newEvent,_,limit,upper,larger⟩ := IV.p7 circuit contest
    (good 4 (by decide)) (good 2 (by decide)) (good 4 (by decide))
    ⟨6,partialCheck.1⟩ ⟨1,fun _ _ => Nat.le_refl _⟩ (fun _ _ => Nat.le_refl _)
    (fun _ test => persistsIfAffordable _ test.1) tie.1
  change n < (if z = 7 then 1 else 0) at larger
  have eq : z = 7 := by split at larger <;> omega
  subst z
  have zero : n = 0 := by simp at larger; omega
  subst n
  exact ⟨twoMeasures.1,fun _ yes => (all _ yes).1,hit,newEvent,limit,upper,
    defeats circuit contest (good 4 (by decide)) (good 4 (by decide)) upper
      (fun _ _ => Nat.le_refl _) noFreshSupply hit (by decide)⟩

end Ethica.Proofs.IV.ResistanceTests
