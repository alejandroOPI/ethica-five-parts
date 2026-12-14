import Ethica.Proofs.Company
import Ethica.Proofs.ConstancyTests
import Ethica.Proofs.DevotionTests

namespace Ethica.Proofs.V.CompanyTests

open I I.Witness II.Tests III.ConstancyTests IV.ReasonTests ReferenceTests
open PartIII Affect DevotionTests Company III.Backing

noncomputable section

def news (_ : Bool) := report (0 : Nat) true False
def groupLove := grounds (devotion two 0) news 0

theorem headcount :
    firmer (groupLove [true]) (groupLove [false,true]) true ∧
    ¬ firmer (groupLove [true]) (groupLove [true,true]) true ∧
    endures (groupLove [false,true]) 2 ∧ ¬ endures (groupLove [true]) 2 ∧
    ¬ endures (groupLove [false,true]) 3 ∧ ¬ divided (groupLove [false,true]) := by
  obtain ⟨g,r,_,_,_,claims⟩ := p20 classmate two ground production
  rw [only r.1.1.1] at claims
  obtain ⟨_,no,step,bound,_⟩ := claims news (fun _ _ => (pictured (0 : Nat) true False).1)
    (fun _ => retained _ _)
  exact ⟨(step _ _).mpr (by decide),fun h => (step _ _).mp h (by simp),
    (bound _ (by decide) _).mpr (by decide),fun h => (by decide : ¬ 2 ≤ 1)
      ((bound [true] (by decide) _).mp h),fun h => (by decide : ¬ 3 ≤ 2)
      ((bound [false,true] (by decide) _).mp h),no _⟩

/-- Both names occur in the same letter. If that is the unit lost,
the extra companion need provide no additional protection. -/
def byLetter (people : List Bool) : III.Backing Bool := fun letter b =>
  ∃ k, groupLove people k b ∧ k.isSome = letter

theorem oneLetter :
    firmer (groupLove [true]) (groupLove [false,true]) true ∧
    byLetter [false,true] = byLetter [true] ∧
    ¬ firmer (byLetter [true]) (byLetter [false,true]) true := by
  have same : byLetter [false,true] = byLetter [true] := by
    funext letter b
    apply propext
    constructor
    · rintro ⟨_|p,yes,eq⟩
      · exact ⟨none,yes,eq⟩
      · exact ⟨some true,⟨by simp,yes.2⟩,eq⟩
    · rintro ⟨_|p,yes,eq⟩
      · exact ⟨none,yes,eq⟩
      · exact ⟨some p,⟨List.mem_cons_of_mem _ yes.1,yes.2⟩,eq⟩
  refine ⟨headcount.1,same,?_⟩
  rw [same]
  rintro ⟨_,_,remains,gone⟩
  exact gone remains

/-- Two names can carry less total weight than one even with
separate, strictly positive contributions. -/
def intensity : List Nat → Nat
  | [] => 1
  | y :: ys => (if y = 0 then 4 else 1) + intensity ys

theorem unequal :
    [1,2].Nodup ∧ [1,2].length > [0].length ∧ intensity [1,2] < intensity [0] ∧
    intensity [0] < intensity [1,0] := by decide

end
end Ethica.Proofs.V.CompanyTests
