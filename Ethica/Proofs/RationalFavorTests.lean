import Ethica.Proofs.RationalFavor
import Ethica.Proofs.SharingUnderstandingTests

namespace Ethica.Proofs.IV.RationalFavorTests

open I II III II.CommonFeatures II.ConsequentIdeas III.HelpfulImageTests
open III.FavouredBeliefTests III.PromotingAction III.PromotingActionTests
open III.StrengthOfDesireTests (circuit answer op history rule)
open SharingUnderstandingTests GuidedLife

/-- Presence of the subject is common to every joint exercise
recorded at this contact. -/
def living (w : HelpfulImageTests.World) := frame.holds w 1

def livingResponse : Response account 1 4 6 (fun _ _ => False) (fun w _ => living w) Prop where
  left := 1
  right := 4
  first := .inl rfl
  second := .inl rfl
  mix := fun a _ => a
  mark _ := True
  law := by
    rintro w ⟨_,_,one,_,on⟩
    exact (eq_true (account.present w 1 6 (on 1 one))).symm

theorem present : Reason (d.during 2) living := by
  have same : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => living w) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have seen := atObject run ground rfl rfl registered SharingUnderstandingTests.joint same
    (fun _ _ => ⟨trivial,trivial⟩) livingResponse (fun _ _ eq => eq)
  exact .internal (feature := fun w _ => living w) run rfl seen

def full := RationalFavor.signal o signal

theorem singles (w) (same : full (d.date 2) = full w) : d.date 2 = w :=
  Prod.ext (same.mp ⟨rfl,rfl⟩).1.symm (same.mp ⟨rfl,rfl⟩).2.symm

theorem guided : guides full history rule 11 true (d.date 2) :=
  fun _ _ _ w eq => congrArg _ (singles w eq)

theorem topic (w) : signal w ↔ account.exerts w 14 16 := by
  change signal w ↔ pattern w.2 ∧ (14 = 11 ∨ 14 = 13 ∨ 14 = 14 ∧ w.2 = .recall)
  exact ⟨fun yes => ⟨.inl yes,.inr (.inr ⟨rfl,yes⟩)⟩,
    fun hit => ((hit.2.resolve_left (by decide)).resolve_left (by decide)).2⟩

/-- The player operating the demonstration can change. The
recalled pattern is the assigned player's contribution. -/
def owner (w : HelpfulImageTests.World) := decide (w.2 = Scene.recall)
abbrev credit := RationalFavor.role circuit 6 3 owner (owner (d.date 2))

theorem actual : credit (d.date 2) := by
  have reflection := (JudgingDesire.response (JudgingDesireTests.trial true)
    ConsciousValueTests.knows).2.2.1
  exact ⟨rfl,reflection.2.2.2.2.2.1⟩

/-- In this model even the attribution itself has a rational
source. An active rule for 16 entails the presence of 11. -/
theorem attribution : credit = full := by
  funext w
  apply propext
  constructor
  · intro role
    obtain ⟨req,law,key,on⟩ := role.2.1
    have seen : signal w := (topic w).mpr (on _ key)
    have here : live w 16 := account.sufficient _ _ law w on
    exact ⟨here.1,seen⟩
  intro fullHere
  exact singles w (propext (iff_of_true ⟨rfl,rfl⟩ fullHere)) ▸ actual

theorem lessonTest (mute : Bool) {M : Type} (read : HelpfulImageTests.World → M) :
    Reason (d.during 2) full ∧ ActiveJoy.joint circuit 3 2 6 ∧
    ActiveJoy.freshInput circuit 3 2 6 ∧ Starts (claim true) plan 4 ∧
    ∀ who, RationalFavor.favor (lesson mute) who circuit 6 3 2 owner read ↔
      Profiles.Settled read credit (d.date 2) ∧
      (lesson mute).teaches who (plan.forecast 2 4) :=
  rationalFavor (c := circuit) (a := 6) (lesson mute) (fun _ => reason) (.read ()) topic
    (JudgingDesireTests.trial true) ConsciousValueTests.knows
    (PromotingActionTests.ready true) (JudgingDesireTests.laws true false)
    present guided owner read

theorem activeFavor : Reason (d.during 2) credit ∧
    ActiveJoy.joint circuit 3 2 6 ∧
    RationalFavor.favor (lesson false) true circuit 6 3 2 owner full := by
  obtain ⟨rational,active,_,_,test⟩ := lessonTest false full
  exact ⟨attribution.symm ▸ rational,active,(test true).mpr
    ⟨fun w eq => congrArg credit (singles w eq),(heard false true).mpr (.inr rfl)⟩⟩

/-- III.59's two permitted families occur together in the
same exercise that constitutes the joy of favor. -/
theorem families :
    RationalFavor.favor (lesson false) true circuit 6 3 2 owner full ∧
    ActiveLimit.refers circuit 3 2 6 .joy ∧
    ActiveLimit.refers circuit 3 2 6 .desire ∧ ActiveJoy.active circuit 2 6 :=
  ⟨activeFavor.2.2,ActiveLimit.both circuit activeFavor.2.1⟩

theorem muted : ActiveJoy.joint circuit 3 2 6 ∧
    RationalFavor.favor (lesson true) false circuit 6 3 2 owner full ∧
    ¬ RationalFavor.favor (lesson true) true circuit 6 3 2 owner full := by
  obtain ⟨_,active,_,_,test⟩ := lessonTest true full
  refine ⟨active,(test false).mpr ⟨fun w eq => congrArg credit (singles w eq),
    (heard true false).mpr (.inl rfl)⟩,?_⟩
  exact fun yes => (by decide : ¬ (true = false ∨ true = false))
    ((heard true true).mp ((test true).mp yes).2)

/-- The sign of recall alone leaves a history without body 1
open. There no joint exercise can be attributed to the player. -/
theorem ambiguous :
    Reason (d.during 2) signal ∧
    ¬ guides signal history rule 11 true (d.date 2) ∧
    ¬ RationalFavor.favor (lesson false) true circuit 6 3 2 owner signal := by
  let v : HelpfulImageTests.World := (false,.recall)
  refine ⟨reason,?_,?_⟩
  · intro yes
    have eq := yes 14 true ⟨.inl rfl,rfl,rfl⟩ v rfl
    have answerAt (w) : OriginOfAction.value history rule 14 true w = answer w 14 true :=
      (((op.law _ 14 (answer w 14)).mp (show history.acts w 14 (answer w 14) from rfl)).2 true).symm
    rw [answerAt,answerAt] at eq
    exact Bool.false_ne_true (eq.mp ⟨.inr rfl,rfl,rfl⟩).2.1
  intro yes
  have known := (((lessonTest false signal).2.2.2.2 true).mp yes).1
  rw [attribution] at known
  exact Bool.false_ne_true ((known v rfl).mp ⟨rfl,rfl⟩).1

end Ethica.Proofs.IV.RationalFavorTests
