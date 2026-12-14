import Ethica.Proofs.Suspense
import Ethica.Proofs.FearTests
import Ethica.Proofs.OmensTests
import Ethica.Proofs.OutlookTests

namespace Ethica.Proofs.IV.SuspenseTests

open PartIII PartIV Affect Suspense III.EndeavourTests III.Omen III.OmenTests
open III.OmenTests.Crop

theorem welcome : prospect good true :=
  ⟨III.OutlookTests.loves [],good.sameActivity _⟩

theorem unwelcome : prospect bad false :=
  ⟨III.OutlookTests.hates [],Or.inl rfl⟩

/-- Same evidence, cue and first image. No remembered fear is
necessary for the loss of the imagined gain to hurt. -/
theorem secondThought :
    ¬ III.anticipation ReasonTests.forecast (true,false) 1 false
      ReasonTests.pleasant 1 (fun _ => True) ∧
    ¬ attends ReasonTests.forecast (true,false) (episode good true) ∧
    attends ReasonTests.forecast (true,false) (episode good false) ∧
    ¬ goodInItself (episode good false) ∧ worth (episode good false) = 0 := by
  have h := attendsIff good _ _ _ _ _ _ _ ReasonTests.hopeAlone.1 welcome
  exact ⟨ReasonTests.hopeAlone.2.1,fun w => Bool.false_ne_true ((h true).mp w).symm,
    (h false).mpr rfl,(feltAlternatives _ _ _ _ _ _ _ ReasonTests.hopeAlone.1 _ ((h false).mpr rfl)).2.1,
    (net good false).trans rfl⟩

def abundant (w : Crop) := decide (w = plenty)
def harvest (w : Crop) := decide (w ≠ failure)

/-- Nobody doubts survival. The very same answer "modest" rules
out plenty and leaves a harvest intact. It can therefore upset
one joyful prospect without upsetting the other. -/
theorem whichEvent :
    II.CanDoubt survived plenty ∧
    ¬ anticipates diary 3 (fun _ => True) survived plenty 7 false ∧
    (∃ w, live survived plenty w ∧ w ≠ plenty ∧ mixed (episode good (abundant w))) ∧
    ¬ ∃ w, live survived plenty w ∧ w ≠ plenty ∧ mixed (episode good (harvest w)) := by
  have criterion := possibleIff good plenty true survived plenty
  refine ⟨doubt,oneSided.2.2.2.2.1,
    (criterion abundant welcome rfl).mpr ⟨modest,⟨modest,rfl,rfl⟩,rfl⟩,?_⟩
  intro reversal
  obtain ⟨w,ok,gone⟩ := (criterion harvest welcome rfl).mp reversal
  cases w
  · cases gone
  · cases gone
  · exact noFailure ok

/-- A future failure can be feared, and imagining a surviving crop
brings relief. Here the earlier affect is exactly the loss of power
on picturing failure, with no choice of arbitrary weights. -/
theorem fearedFailure (x : Nat) :
    let first := bad.transition bad.a.neutral (bad.option true)
    (∃ past : History Nat Crop,
      unsettled past 1 (· = x) unknownYield plenty 7 false failure first ∧
      matters past 1 (· = x) unknownYield plenty 7 false x ∧
      ∃ w, live unknownYield plenty w ∧ w ≠ failure ∧
        mixed (episode bad (decide (w = failure))) ∧
        ¬ goodInItself (episode bad (decide (w = failure)))) ∧
    worth (episode bad false) = 0 := by
  intro first
  refine ⟨(companion bad plenty 7 false unknownYield failure
    (fun w => decide (w = failure)) x unwelcome rfl).mpr ?_,(net bad false).trans rfl⟩
  exact ⟨by decide,⟨failure,rfl,rfl⟩,plenty,⟨plenty,rfl,rfl⟩,rfl⟩

end Ethica.Proofs.IV.SuspenseTests
