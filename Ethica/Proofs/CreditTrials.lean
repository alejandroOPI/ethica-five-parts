import Ethica.Proofs.ContraryCreditTests

namespace Ethica.Proofs.III.CreditTrials

open I II PowerVariation HelpfulImageTests HinderingImageTests
open SharedTransition SharedTransitionTests PreservingLoveTests SupportForImagesTests
open ThirdPartyCauseTests

/-- Both directions of the intervention use the active pursuit
of III.19. The recipient is the pianist measured in III.22. -/
theorem friend (up actor : Bool) :
    loves ∧ work 2 ∧
    ∃ a, new (mind 4) (mind 2) (ideas.idea a) ∧
      (report.context (fun v => exercised mind (ideas.idea a) [1] (read (count up v))) id).attachment
        actor up (some actor) := by
  obtain ⟨_,_,stop,_⟩ := RecallReliefTests.fulfilled
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨effort,a,change,iff⟩ :=
    III.p22 ground op reg originalLove ⟨need,power 0,power 1,
      (by decide : 1 ≤ 2),common,
      ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩,PreservingLoveTests.clear,
      useAgain,power _,(by
        intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated _ (by decide))⟩ display (HelpfulImageTests.dated _) SupportForImagesTests.laws
      within ⟨joint,minimal,stop,(fun a added => shortage a added.1.1),(by
        intro a added z ev origin
        rw [newOnly a added,carrierOnly 2 (by decide) z ev origin]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)⟩
      report (count up) [1] id (measuredMind up)
      (fun s => graded _ (measuredMind up s)) (depicted up actor)
  exact ⟨originalLove,effort,a,change,iff.mpr
    ⟨by rintro _ (rfl : some actor = _); rfl,
      by rintro _ (rfl : some actor = _); exact resolved up actor⟩⟩

end Ethica.Proofs.III.CreditTrials
