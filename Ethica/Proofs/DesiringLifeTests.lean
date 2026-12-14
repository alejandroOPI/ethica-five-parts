import Ethica.Proofs.DesiringLife
import Ethica.Proofs.SelfPreservationTests
import Ethica.Proofs.ActiveJoyTests

namespace Ethica.Proofs.IV.DesiringLifeTests

open I II III PartII III.AwareEffort III.ActualEssence III.PowerVariation
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests
open DesiringLife

/-- Desire for exercise 6 selects control 4. With a reserve, the
person can remain alive even if that control is never used. -/
def choice (reserve : Bool) : circuit.Means where
  move _ := 4
  plan :=
    { operations := (· = 4)
      key := id
      background := fun _ z => z = 1
      rule := fun e req =>
        (e = 6 ∧ req = pair 1 4) ∨
        (e = 1 ∧ (req = (· = 4) ∨ (reserve = true ∧ req = (· = 1)))) }

def scene (reserve : Bool) (use : Bool) : World :=
  if use then (true,.recall) else (reserve,.idle)

theorem six (reserve use : Bool) :
    (choice reserve).plan.forecast 6 4 use ↔ use = true := by
  constructor
  · rintro ⟨req,(⟨_,rfl⟩|⟨bad,_⟩),all⟩
    · simpa [choice] using all 4 (.inr rfl)
    contradiction
  rintro rfl
  refine ⟨_,.inl ⟨rfl,rfl⟩,?_⟩
  rintro z (rfl|rfl) <;> simp [choice]

theorem life (reserve use : Bool) :
    (choice reserve).plan.forecast 1 4 use ↔ use = true ∨ reserve = true := by
  constructor
  · rintro ⟨req,(⟨bad,_⟩|⟨_,rfl|⟨yes,_⟩⟩),all⟩
    · contradiction
    · exact .inl (by simpa [choice] using all 4 rfl)
    exact .inr yes
  rintro (rfl|rfl)
  · exact ⟨_,.inr ⟨rfl,.inl rfl⟩,by rintro _ rfl; simp [choice]⟩
  exact ⟨_,.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩,by rintro _ rfl; simp [choice]⟩

theorem exerciseFits (reserve : Bool) : agrees (choice reserve).plan frame (scene reserve) 4 6 := by
  intro b
  rw [six]
  cases b <;> simp [scene,frame,live]

theorem personFits (reserve : Bool) : agrees (choice reserve).plan frame (scene reserve) 4 1 := by
  intro b
  rw [life]
  cases b <;> simp [scene,frame,live]

theorem works (reserve : Bool) : circuit.useful (choice reserve) 6 := by
  refine ⟨rfl,((choice reserve).plan.turnsIff 6 4 true).mp ?_⟩
  exact ⟨(six _ _).mpr rfl,mt (six _ _).mp Bool.false_ne_true⟩

theorem wish (reserve : Bool) :
    seeks circuit (choice reserve) (ActiveJoy.joint circuit 3 2) 3 2 true 6 4 :=
  ⟨ActiveJoyTests.bothActive.2.2.2.2.1,⟨(at2 _).mpr (.inr rfl),mt (at3 _).mp (by decide)⟩,works reserve,rfl⟩

/-- Both plans aim at the very same successful participation.
Only one setting makes this control independently decisive for
existence. Both plans correctly predict both outcomes. -/
theorem reserveTest (reserve : Bool) :
    circuit.wants (choice reserve) 3 2 true 4 ∧ simultaneous circuit 2 true 6 ∧
    IdeaEvents.input account (scene reserve true) 1 6 ∧
    (choice reserve).plan.forecast 1 4 true ∧
    ((choice reserve).plan.turns 1 true 4 ↔ reserve = false) ∧
    SelfPreservation.effort scope history rule send 11 (d.date 2) true := by
  obtain ⟨ask,effort,active,_,yes,turn⟩ := p21 circuit (choice reserve) (ActiveJoy.joint circuit 3 2)
    (StrengthOfDesireTests.good 3 (by decide)) (StrengthOfDesireTests.good 2 (by decide))
    (wish reserve) (scene reserve) (exerciseFits reserve) (personFits reserve)
  refine ⟨ask,effort,active,yes,turn.trans ?_,(affirmative circuit effort (.inr rfl)).mpr rfl⟩
  change (¬ reserve = true) ↔ reserve = false
  cases reserve <;> decide

/-- The entire current profile answers negatively. The request
for restoration is nevertheless a determination of the act
whose returning effects constitute this person's striving. -/
theorem repair :
    circuit.wants (choice true) 2 4 false 4 ∧ simultaneous circuit 4 false 6 ∧
    (∀ k, ¬ SelfPreservation.effort scope history rule send 11 (d.date 4) k) ∧
    ¬ ∃ k, RecordsLife scope history rule 11 0 k True := by
  have goal : seeks circuit (choice true) (· = 6) 2 4 false 6 4 :=
    ⟨rfl,⟨(at2 _).mpr (.inr rfl),at4 _⟩,works _,rfl⟩
  obtain ⟨ask,effort⟩ := determination circuit (choice true)
    (StrengthOfDesireTests.good 2 (by decide)) (StrengthOfDesireTests.good 4 (by decide)) goal
  have none (k) : ¬ Readout history rule (d.date 4) 11 k True := by
    rintro ⟨a,act,value⟩
    change a = StrengthOfDesireTests.answer _ _ at act
    subst a
    cases k <;> simp [rule,StrengthOfDesireTests.answer,d,stage] at value
  refine ⟨ask,effort,fun k ⟨_,_,rfl,_,_,read⟩ => none k read,?_⟩
  rintro ⟨k,records⟩
  exact none k ((records _).mp (effort _ rfl).2.2.1)

/-- An externally reproducible pattern is not an exercise of
this person's own life. It can recur even when the person is gone. -/
theorem proxy :
    frame.holds (false,.recall) 4 ∧ ¬ frame.holds (false,.recall) 1 ∧
    ¬ IdeaEvents.input account (false,.recall) 1 4 ∧
    ¬ ∃ e u, e = 4 ∧ seeks circuit (choice true) (fun _ => True) 3 2 true e u := by
  have no : ¬ frame.holds (false,.recall) 1 := Bool.false_ne_true
  have yes : frame.holds (false,.recall) 4 := .inl rfl
  refine ⟨yes,no,?_,?_⟩
  · rintro ⟨_,_,mine,all⟩
    exact no (account.present _ _ _ (all _ mine))
  rintro ⟨_,_,rfl,ask⟩
  exact no (attainment circuit _ ask _ yes).2

section
open II.DurationKnowledgeTests II.ExternalDurationTests III.ActualEssenceTests III.SustainingTests

theorem actualLife (n : Nat) :
    mechanism.test (clock.present 3 (true,n)) 0 = True ∧
    SelfPreservation.effort assisted ExternalDurationTests.history mechanism
      (ActualEssenceTests.send true) 3 (true,n) 0 :=
  recorded (SelfPreservationTests.alive n) (fun _ => (actIff _ _ _).mp)
    (SelfPreservationTests.records 0) (SelfPreservationTests.back 0)

end
end Ethica.Proofs.IV.DesiringLifeTests
