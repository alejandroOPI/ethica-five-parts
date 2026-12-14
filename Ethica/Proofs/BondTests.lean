import Ethica.Proofs.Bond
import Ethica.Proofs.ConstancyTests
import Ethica.Proofs.GiftTests

namespace Ethica.Proofs.III.BondTests

open PartIII Affect GiftTests EndeavourTests ConstancyTests ImitationTests

noncomputable section

def equal (whenAlone : Rehearsal) : Bond Choice Bool Unit :=
  ⟨gift,whenAlone,sample true,report false true False,
    (sampleObserved true).trans (sampleResponse true).symm⟩

def blame (y : Option Bool) := y = some false

abbrev view (n : Nat) : Outlook Choice := ⟨bad,[n]⟩

theorem sameScale : gift.image.comparable strongerImage := by
  refine ⟨?_,rfl,rfl⟩
  change (body true).number (fun _ => False) = twoMoves.number (fun _ => False)
  simp only [Disposition.number,body,twoMoves,ite_false]
  rfl

theorem greater : (equal strongerImage).valued := by
  change (sample true).observed.joy < strongerImage.observed.joy
  rw [sampleObserved,twice]
  exact Nat.lt_succ_self _

/-- The return to the rival is larger. The rival then
experiences a separate change on receiving it. -/
def closer : Bond Choice Bool Unit :=
  ⟨gift,strongerImage,strongerImage,⟨strongerImage,(report false true False).reason⟩,
    by
      change strongerImage.observed = strongerImage.response
      rw [Display.response,(strongerImage.toDisplay.intact strongerImage.accurate).mpr
        strongerImage.openMarks]
      rfl⟩

theorem greaterBond :
    closer.gift.image.finish < closer.favor.finish ∧ seeks closer.rival.image.observed ∧
    0 < closer.hurt.pain := by
  have after : gift.image.finish < strongerImage.finish := by
    have first : (sample true).shown () := shown true true false ()
    have second : strongerImage.shown () := shown true true false ()
    change (body true).number (sample true).shown < twoMoves.number strongerImage.shown
    simp only [Disposition.number,body,twoMoves,first,second,ite_true]
    exact Nat.lt_succ_self _
  have equalOrMore : closer.matched := ⟨sameScale.1,Nat.le_of_lt after⟩
  exact ⟨after,closer.rivalJoy equalOrMore,(closer.obstruction forLove sameScale).mpr
    ⟨equalOrMore,greater⟩⟩

theorem replay : bad.transition bad.a.neutral (bad.option true) = (equal strongerImage).hurt := by
  have tried : gift.means.tries true := ((equal strongerImage).pursuit forLove
    ⟨rfl,Nat.le_refl _⟩ (retained _ _)).2.1
  have twiceAgain : strongerImage.response.joy = 2 := by
    rw [Display.response,(strongerImage.toDisplay.intact strongerImage.accurate).mpr
      strongerImage.openMarks]
    exact twice
  have one : gift.esteem.joy = 1 := by
    change (sample true).response.joy = 1
    rw [sampleResponse]
    rfl
  unfold Bond.hurt
  rw [ite_eq_left ⟨tried,rfl,Nat.le_refl _⟩]
  change _ = negative (strongerImage.response.joy - gift.esteem.joy)
  rw [twiceAgain,one]
  rfl

theorem notices (n : Nat) :
    (view n).distinguishes (sample true).depicted (sample true).shown ↔ n = 1 := by
  have yes : (sample true).shown () := shown true true false ()
  unfold Outlook.distinguishes
  change ((body true).number (fun _ => False) < (body true).number (sample true).shown →
    crosses [n] ((body true).number (fun _ => False)) ((body true).number (sample true).shown)) ∧
    ((body true).number (sample true).shown < (body true).number (fun _ => False) →
    crosses [n] ((body true).number (sample true).shown) ((body true).number (fun _ => False))) ↔ _
  simp only [Disposition.number,body,yes,ite_true,ite_false]
  change (0 < 1 → crosses [n] 0 1) ∧ (1 < 0 → crosses [n] 1 0) ↔ _
  simp [crosses]
  omega

theorem tie (n : Nat) :
    let a := equal strongerImage
    Backing.firmer a.original a.reinforced true ∧
    ((a.story blame True).hate 1 (some false) ∧ a.enviesRival (view n) blame True ↔ n = 1) := by
  intro a
  obtain ⟨_,_,_,more,result⟩ := bondRivalry a forLove ⟨rfl,Nat.le_refl _⟩ (retained _ _)
    sameScale (view n) (by change (3 : Nat) ≠ 1; decide) (Or.inl rfl) blame True
    (fun _ => replay)
  exact ⟨more,result.trans ⟨fun h => (notices n).mp h.2.2.2,
    fun eq => ⟨greater,⟨rfl,fun _ h => h⟩,trivial,(notices n).mpr eq⟩⟩⟩

theorem missed :
    let a := equal strongerImage
    (a.story blame True).hate 1 (some false) ∧ (a.story blame True).hate 2 none ∧
      a.enviesRival (view 1) blame True ∧ ¬ a.enviesRival (view 2) blame True := by
  intro a
  obtain ⟨hate,envy⟩ := (tie 1).2.mpr rfl
  exact ⟨hate,envy.1,envy,fun yes => (by decide : 2 ≠ 1) ((tie 2).2.mp ⟨hate,yes⟩)⟩

/-- Exclusion restores the baseline. The image of the rival is a
different state, with exactly the same repertoire. -/
def calm : Scene Choice := { good with
  option := fun b => (false,b)
  different := fun eq => Bool.false_ne_true (congrArg Prod.snd eq.symm) }

abbrev quiet : Outlook Choice := ⟨calm,[1]⟩

theorem untroubled :
    let a := equal gift.image
    a.matched ∧ a.gift.means.tries true ∧ Backing.firmer a.original a.reinforced true ∧
      quiet.distinguishes a.rival.image.depicted a.rival.image.shown ∧
      ¬ a.valued ∧ ¬ a.enviesRival quiet blame True ∧
      ¬ (a.story blame True).hate 1 (some false) ∧ ¬ (a.story blame True).hate 2 none := by
  intro a
  have stable : gift.image.comparable gift.image := ⟨rfl,rfl,rfl⟩
  have unchanged : calm.transition calm.a.neutral (calm.option true) = a.hurt := by
    have same : gift.esteem = gift.image.response := rfl
    unfold Bond.hurt
    split
    · change _ = negative (gift.image.response.joy - gift.esteem.joy)
      rw [same,Nat.sub_self]
      rfl
    · rfl
  obtain ⟨_,_,act,more,_⟩ := bondRivalry a forLove ⟨rfl,Nat.le_refl _⟩ (retained _ _)
    stable quiet (by change (3 : Nat) ≠ 1; decide) (Or.inl rfl) blame True (fun _ => unchanged)
  have no : ¬ 0 < a.hurt.pain := fun h =>
    Nat.lt_irrefl _ (((a.obstruction forLove ⟨rfl,rfl,rfl⟩).mp h).2)
  have attitudes' := attitudes (some false) none gift.image.observed.joy a.hurt blame True
  have clear : quiet.distinguishes a.rival.image.depicted a.rival.image.shown :=
    (notices 1).mpr rfl
  exact ⟨⟨rfl,Nat.le_refl _⟩,act,more,clear,Nat.lt_irrefl _,
    fun h => no (attitudes'.2.mp h.1).2,fun h => no (attitudes'.1.mp h).2,
    fun h => no (attitudes'.2.mp h).2⟩

end
end Ethica.Proofs.III.BondTests
