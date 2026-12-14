import Ethica.Proofs.TruthAndForce
import Ethica.Proofs.CounteringAffectTests
import Ethica.Proofs.ConsciousValueTests

namespace Ethica.Proofs.IV.TruthAndForceTests

open I II III PartII III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests III.PowerVariation
open PassionStrength CounteringAffect ConsciousValue TruthAlone TruthAndForce

theorem analysis : FiniteAnalysis frame (fun _ => True) :=
  (show CausalReading frame from fun _ _ link => .edge link).onTargets _

theorem first : circuit.Trial 3 := ConsciousValueTests.low
theorem mid : circuit.Trial 2 := ConsciousValueTests.high
theorem last : circuit.Trial 4 := StrengthOfDesireTests.good 4 (by decide)

theorem six : force circuit 3 2 true 6 := by
  rw [readings circuit first mid]
  exact ⟨(at2 6).mpr (.inr rfl),mt (at3 6).mp (by decide)⟩

theorem one : Capacity (force circuit 3 2 true) 1 := by
  refine CapacityTests.single 6 six (fun e yes => ?_)
  rw [readings circuit first mid] at yes
  exact ((at2 e).mp yes.1).resolve_left (mt (at3 e).mpr yes.2)

/-- The load of 7 displaces both exercises. The truth record
cannot identify even the loss of 6. Keeping names can. -/
theorem strict :
    checked circuit 3 2 4 true ∧
    ¬ byTest circuit 3 4 true 6 (truth ideas) ∧ byTest circuit 3 4 true 6 id ∧
    certain circuit 4 2 ∧ circuit.calls 2 4 false 6 ∧
    moreWays (force circuit 3 2 true) (force circuit 2 4 false) ∧
    ∃ e, force circuit 3 4 false e ∧ force circuit 2 4 false e := by
  obtain ⟨_,_,_,ends,_,_,_,more,_⟩ := CounteringAffectTests.beyond
  obtain ⟨no,flip,measure⟩ := IV.p14 circuit analysis first mid last
    ⟨6,six⟩ one grow42 cap4
  obtain ⟨know,extra⟩ := measure ends
  exact ⟨ends,no 6 six,(byName circuit first last six.1).mpr (ends 6 six),
    know,((flip 6 six).mp (ends 6 six)).1,more,extra.mp more⟩

/-- A single exercise returns to its initial state. The loss
is known and has a controlled source. Complete checks in the
sense of disappearance do not require superior strength. -/
theorem tie :
    checked circuit 3 2 3 true ∧ certain circuit 3 2 ∧
    felt circuit 4 3 2 false ∧
    ¬ byTest circuit 3 3 true 6 (truth ideas) ∧
    force circuit 3 2 true = force circuit 2 3 false ∧
    ¬ moreWays (force circuit 3 2 true) (force circuit 2 3 false) := by
  have ends : checked circuit 3 2 3 true := by
    intro e _ hit
    rw [readings circuit first first] at hit
    exact hit.2 hit.1
  obtain ⟨no,_,measure⟩ := IV.p14 circuit analysis first mid first
    ⟨6,six⟩ one grow32 cap3
  obtain ⟨know,strictTest⟩ := measure ends
  have none : ¬ ∃ e, force circuit 3 3 false e ∧ force circuit 2 3 false e := by
    rintro ⟨e,extra,_⟩
    rw [readings circuit first first] at extra
    exact extra.2 extra.1
  refine ⟨ends,know,?_,no 6 six,(exactReturn circuit first mid first ends).mpr none,
    mt strictTest.mp none⟩
  apply identified circuit (b := true) mid first ConsciousValueTests.evidence
    ConsciousValueTests.controlled _ _ know
  · rintro _ (rfl|rfl) <;> rfl
  exact fun e _ w _ => (HelpfulImageTests.dated (ideas.idea e) w).mpr

/-- Keep the known contrary loss. Against a larger initial
gain one original call survives. -/
theorem survives :
    certain circuit 3 2 ∧ felt circuit 4 3 2 false ∧
    force circuit 4 2 true 6 ∧ ¬ force circuit 4 3 true 6 ∧
    ¬ checked circuit 4 2 3 true := by
  obtain ⟨was,gone,_,_,_,notAll⟩ := CounteringAffectTests.partialCheck
  exact ⟨tie.2.1,tie.2.2.1,was,gone,notAll⟩

end Ethica.Proofs.IV.TruthAndForceTests
