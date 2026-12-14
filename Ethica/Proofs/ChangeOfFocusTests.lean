import Ethica.Proofs.ChangeOfFocus
import Ethica.Proofs.SharedBookingActionTests
import Ethica.Proofs.JointAttachmentTests

namespace Ethica.Proofs

namespace III.ChangeOfFocusTests

open IV.SharedBookingTests IV.OpposedRivals ChangeOfFocus ReciprocatedHatred

/-- Peter's painful response in IV.34. Both readings keep Paul in
view. The revised judgment credits the affection carried by 3. -/
theorem pain :
    story.reply.hate (1 : Nat) () ∧ Reading.image peter (1 : Nat) ∧
    (byMark peter).reply.sadness () ∧ ¬ (byMark peter).reply.hate (1 : Nat) () ∧
    (byMark peter).reply.hate (3 : Nat) () ∧
    account.exerts 1 1 17 ∧ account.exerts 1 3 17 := by
  have old := exchange.2.2.2.2.2.1
  obtain ⟨image,gone,shift⟩ := redirect peter story rfl false
  exact ⟨old,image,old.1,fun still => gone ⟨(),still⟩,(shift ()).mpr old.1,
    (by simp [acts,live] : acts 1 1 17),(by simp [acts,live] : acts 1 3 17)⟩

/-- The reciprocal contact in the same account has the opposite
sign. The only physical route to 13 needs Peter. The source of
the consulted mark at Paul's impact is 13. -/
theorem joy :
    (fromContact paul).reply.love (11 : Nat) () ∧ Reading.image paul (11 : Nat) ∧
    (byMark paul).reply.joy () ∧ ¬ (byMark paul).reply.love (11 : Nat) () ∧
    (byMark paul).reply.love (13 : Nat) () := by
  have requires {e req} (law : Rule e req) (atFeeling : e = 13) : req 11 := by
    cases law with
    | ordinary => contradiction
    | root | control | observe => contradiction
    | touch b => cases b <;> first | contradiction | exact .inl rfl
    | _ => rename_i c; cases c <;> simp [task,person,impact,deed] at atFeeling
  have shown : (incoming paul (· = (1 : Nat))).love (1 : Nat) () :=
    ⟨sign true,_,rfl,rfl⟩
  have old : (fromContact paul).reply.love (11 : Nat) () := by
    apply ((fromContact paul).exactTest (b := true) shown).mpr
    intro live
    obtain ⟨req,⟨_,_,law,_⟩,miss⟩ := (fromContact paul).absent live
    exact miss (requires law.2 rfl)
  obtain ⟨image,gone,shift⟩ := redirect paul (fromContact paul) rfl true
  exact ⟨old,image,old.1,fun still => gone ⟨(),still⟩,(shift ()).mpr old.1⟩

/-- The earlier imagined backup in IV.34 also removes Paul from
the explanation. It supplies no replacement attachment at all.
Performance 2 is not directly presented by Peter's impact 17. -/
theorem noReplacement :
    performanceAlone.reply.sadness () ∧
    ¬ ∃ y, performanceAlone.reply.hate y () := by
  have sad := peter.copy (sign false)
  refine ⟨sad,?_⟩
  rintro ⟨y,_,z,⟨image,_,stop⟩,(rfl : z = y)⟩
  have ne : z ≠ (2 : Nat) := by
    rintro rfl
    have need : edge 2 17 := image.2.2.2.2.1.1
    simp [edge,triple,pair] at need
  apply stop sad
  rw [spurious ne]
  exact (FellowFeeling.echo peter.like
    (input := FellowFeeling.shown peter.frame peter.mark peter.feeling)
    (source := FellowFeeling.shown peter.frame peter.mark peter.feeling)
    (fun _ _ => Iff.rfl)).2.1.mpr (sign false)

end III.ChangeOfFocusTests

namespace V.ChangeOfFocusTests

open III III.JointAttachmentTests III.AccidentalAffectTests ChangeOfFocus

/-- Trial 5 of III.17 has one contact (8) with 9, a learned gain
(6) and an obstructed exercise (7). The same observer still sees
both the contact and the gain when the two attributions diverge. -/
theorem trained :
    let c := encounter tr r (panel true) (panel false) 0 5 6 7
    let revised := focus tr c 5 (panel true)
    c.fluctuation 9 chosen ∧
    (tr.during 5).sees 16 ∧ revised.withIdea true (true,16) ∧
    (tr.during 5).sees 18 ∧ ¬ revised.withIdea true (true,18) ∧
    revised.joy true ∧ ¬ revised.love 9 true ∧ revised.hate 9 false ∧
    ¬ revised.fluctuation 9 chosen ∧
    (focus tr c 5 (fun z => panel true z ∨ z = 8)).fluctuation 9 chosen := by
  obtain ⟨inc,_,hurt,_⟩ := simultaneous
  exact separate tr h record (trials 5 true) inc rfl hurt painful.cost

end V.ChangeOfFocusTests
end Ethica.Proofs
