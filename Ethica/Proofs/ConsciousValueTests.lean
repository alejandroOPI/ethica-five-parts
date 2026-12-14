import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.EnjoyingPowerTests
import Ethica.Proofs.HinderingImageTests

namespace Ethica.Proofs.IV.ConsciousValueTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.HelpfulImage III.HelpfulImageTests III.StrengthOfDesireTests
open ConsciousValue

export EnjoyingPowerTests.SameBody (probe)

theorem initial : d.event 0 1 5 := EnjoyingPowerTests.SameBody.initial

abbrev evidence := EnjoyingPowerTests.SameBody.evidence

theorem low : circuit.Trial 3 := StrengthOfDesireTests.good _ (by decide)
theorem high : circuit.Trial 2 := StrengthOfDesireTests.good _ (by decide)

theorem controlled : control (day 3) (day 2) account panel 4 := by
  rintro u _ (rfl|rfl) yes
  · refine ⟨(),?_,?_⟩
    all_goals
      intro z _ ex
      simp [account,ideas,acts,day,d,atTime,stage] at ex ⊢
      all_goals grind [live]
  exact HinderingImageTests.matched 3 u 6 rfl yes

theorem bothWays (joy : Bool) :
    certain circuit 3 2 ↔ felt circuit 4 3 2 joy := by
  apply IV.p8 circuit evidence low high controlled
  · rintro _ (rfl|rfl) <;> rfl
  exact fun e _ v _ => (HelpfulImageTests.dated (ideas.idea e) v).mpr

theorem knows : certain circuit 3 2 :=
  (comparison circuit low high).mpr ⟨2,cap2.1,fun yes =>
    (by decide : ¬ 2 ≤ 1) (cap3.2 2 yes)⟩

/-- Exercise 6 returns. At the stronger endpoint the mind
perceives thought 16 and reflects on it in 26. Reversing the
comparison gives a conscious request for its restoration. -/
theorem twoReadings :
    felt circuit 4 3 2 true ∧ felt circuit 4 3 2 false ∧
    reflected circuit 4 3 2 6 ∧ circuit.calls 2 3 false 6 ∧
    ¬ moreWays (engaged circuit (d.date 3)) (engaged circuit (d.date 2)) := by
  have pain := (bothWays false).mp knows
  refine ⟨(bothWays true).mp knows,pain,?_⟩
  obtain ⟨_,e,gain,ref,call⟩ := pain
  have check : panel e := by
    obtain ⟨z,test,eq⟩ := gain.1.1
    change z + 10 = e + 10 at eq
    exact Nat.add_right_cancel eq ▸ test
  have changed := (circuit.callsIff high low (b := false) check).mp call
  have six : e = 6 := check.resolve_left fun five => changed.2 ((at3 e).mpr five)
  subst e
  exact ⟨ref,call,unchanged circuit low high⟩

/-- The certainty of the contrast does not license attributing it
to the earlier cue 3. Only the present carrier 4 supplies it. -/
theorem wrongThing :
    certain circuit 3 2 ∧ ¬ felt circuit 3 3 2 true ∧
    ¬ control (day 3) (day 2) account panel 3 := by
  have no : ¬ felt circuit 3 3 2 true := by
    rintro ⟨_,e,_,⟨_,_,_,_,source,_⟩,_⟩
    obtain ⟨req,law,uses,works⟩ := source.1
    exact (by decide : Scene.recall ≠ Scene.encounter) (works 3 uses).1
  refine ⟨knows,no,fun fixed => no ((IV.p8 circuit evidence low high fixed
    ?_ ?_ true).mp knows)⟩
  · rintro _ (rfl|rfl) <;> rfl
  exact fun e _ v _ => (HelpfulImageTests.dated (ideas.idea e) v).mpr

end Ethica.Proofs.IV.ConsciousValueTests
