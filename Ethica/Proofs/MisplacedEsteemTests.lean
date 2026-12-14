import Ethica.Proofs.MisplacedEsteem
import Ethica.Proofs.ResistedBeliefTests
import Ethica.Proofs.CertainValueTests

namespace Ethica.Proofs.IV.MisplacedEsteemTests

open I II III III.OriginOfAction III.ResistedBelief
open III.ResistedBeliefTests (channel)
open II.ConstitutiveAnswerTests (observer book)
open II.DurationKnowledgeTests II.ExternalDurationTests II.EncounterJudgment
open II.ConsequentIdeasTests (facts)
open II.Certainty GuidedLife GuidedLifeTests RationalSources SelfError
open CertainValueTests MisplacedEsteem

/-- The assessed person can provide one service today. In the
alternative they have either an additional duty elsewhere or
none. The rating message omits the schedule. -/
def rating (love : Bool) : Judgment W Unit Nat where
  signal _ := ()
  reality w := if w.1 then 1 else if love then 2 else 0
  interpret _ := if love then 2 else 0
  supported _ := ⟨(false,0),rfl,rfl⟩

def level (love : Bool) := if love then 2 else 1

theorem selects (love : Bool) :
    favours (rating love) observer.now channel [1,2] love := by
  cases love
  · apply (enemyIff _ _ _ _).mpr
    intro k _
    exact ⟨fun bound _ _ => Nat.le_trans bound (Nat.zero_le _),fun all => all (false,0) rfl⟩
  apply (lovedIff _ _ _ _).mpr
  intro k test
  exact ⟨fun yes => ⟨(false,0),rfl,yes⟩,fun _ => by
    change k ≤ 2
    simp at test
    omega⟩

theorem indications (love : Bool) (w : W) :
    (level love ≤ (rating love).reality w) ↔ w.1 = !love := by
  cases love <;> cases hw : w.1 <;> simp [rating,level,hw]

theorem verdict (love : Bool) :
    wrong (rating love) observer.now (level love ≤ ·) ∧
    CanDoubt (rating love) observer.now ∧
    guides (readings facts) history mechanism 15 0 observer.now ∧
    ¬ guides (rating love).signal history mechanism 15 0 observer.now ∧
    ¬ From (fun _ : Unit => (rating love).signal)
      (fun v => level love ≤ (rating love).reality v) := by
  have test : level love ∈ [1,2] := by cases love <;> simp [level]
  have actualHere : level love ≤ (rating love).reality observer.now ↔ love = false := by
    rw [indications]; cases love <;> decide
  have other : level love ≤ (rating love).reality (false,0) ↔ love = true := by
    rw [indications]; cases love <;> decide
  have detects (u v : W) (eq : account history mechanism 15 0 u = account history mechanism 15 0 v) :
      level love ≤ (rating love).reality u ↔ level love ≤ (rating love).reality v := by
    have first := congrArg Prod.fst eq
    change value history mechanism 15 0 u = value history mechanism 15 0 v at first
    rw [actual,actual] at first
    have flag : u.1 = v.1 := congrFun ((RationalSourcesTests.same u v).mpr first) true
    rw [indications,indications,flag]
  obtain ⟨wrong,_,doubt,_,prior,loss,none⟩ :=
    p48 ground operation (selects love) test actualHere ⟨(false,0),rfl,other⟩
      RationalSourcesTests.original RationalSourcesTests.current detects
  exact ⟨wrong,doubt,prior,loss,none _ (fun _ _ => rfl)⟩

/-- The distorted answer alone leaves the IV.27 benefit unsettled.
Retaining the original source keeps its certainty intact, even
in the presence of an actual error in the rating. -/
theorem keep (love : Bool) :
    wrong (rating love) observer.now (level love ≤ ·) ∧
    ¬ From (fun _ : Unit => (rating love).signal) (question false) ∧
    Certain observer 3 book (alone false) CertaintyTests.answer (question false) ∧
    guides (fun w => ((rating love).signal w,readings facts w)) history mechanism 15 0 observer.now := by
  have prior := (verdict love).2.2.1
  refine ⟨(verdict love).1,?_,(integrated false).1,?_⟩
  · intro proof
    obtain ⟨decode,read⟩ := factor.mp proof
    have eq := (read (true,0)).symm.trans (read (false,0))
    rw [actualQuestion] at eq
    exact Bool.false_ne_true (Eq.mp eq rfl)
  intro z l used v same
  exact prior z l used v (congrArg Prod.snd same)

/-- Keep the original readings of the present flag. Both biased
reports are now positively excluded by the same evidence. -/
theorem correctable (love : Bool) :
    From facts (fun v => level love ≤ (rating love).reality v) ∧
    book.excluded (alone false) (fun v => (level love ≤ (rating love).reality v) =
      (level love ≤ estimate (rating love) observer.now)) observer.now := by
  have known : From facts (fun v => level love ≤ (rating love).reality v) := by
    apply factor.mpr
    exact ⟨fun packet => packet true = !love,fun v => propext (indications love v).symm⟩
  exact ⟨known,MisplacedEsteem.excluded ground RationalSourcesTests.original known
    (verdict love).1 ConstitutiveAnswerTests.fit (keys := (· = false)) (fun _ eq => eq)
    CertaintyTests.access⟩

/-- Testing just the highest level can mask an error about a
lower level, even under the policy used for a hated person. -/
theorem incompleteScale :
    adopts (ResistedBeliefTests.verdict 1) 0 (channel.reverseResponse [2]) ∧
    ¬ wrong (ResistedBeliefTests.verdict 1) 0 (2 ≤ ·) ∧
    ∃ k, wrong (ResistedBeliefTests.verdict 1) 0 (k ≤ ·) ∧
      openQuestion (ResistedBeliefTests.verdict 1) 0 (k ≤ ·) := by
  obtain ⟨approved,high,_⟩ := ResistedBeliefTests.overestimate
  obtain ⟨k,off,gap,_⟩ := MisplacedEsteem.witness (j := ResistedBeliefTests.verdict 1)
    (w := 0) (Nat.ne_of_gt high)
  exact ⟨approved,fun off => off (by decide),k,off,gap⟩

end Ethica.Proofs.IV.MisplacedEsteemTests
