import Ethica.Proofs.EarnedGlory
import Ethica.Proofs.RationalContentmentTests

namespace Ethica.Proofs.IV.EarnedGloryTests

open I II III II.ConsequentIdeas II.CommonFeatures II.BodilyDispositions
open III.HelpfulImageTests III.EnjoyingPower III.PowerVariation
open III.StrengthOfDesireTests (circuit good at2 at3)
open III.StrengthOfDesire.Circuit
open SharingUnderstandingTests (lesson audience)
open RationalContentmentTests (base law six)
open EarnedGlory

/-- Body 4 is a co-participant in the exercise of 1. At
recall both register exercise 6, with the roles reversed. -/
def judge : Observer ideas HelpfulImageTests.World where
  act y := y = 14
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨14,rfl⟩
  now := d.date 2
  actual := by rintro _ rfl; exact .inl rfl
  fidelity x := (HelpfulImageTests.dated x _).mp
  subject := 4
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+10 = 14 at eq; omega
  absent := ⟨(true,.base),by simp [frame,live,pattern]⟩
  object x := x = 4
  includes := rfl
  view _ w := w

def sight : Trials judge Nat where
  date _ := judge.now
  actual _ := judge.actual
  fidelity _ := judge.fidelity
  event _ x e := x = 4 ∧ e = 6

theorem registered : sight.Registered account 4 := by
  have laws (n) : Registration (sight.during n) account (sight.event n) := by
    constructor
    · exact fun _ e _ _ => dated e
    · rintro _ _ _ ⟨rfl,rfl⟩
      obtain ⟨req,rule,_,four,on⟩ := SharingUnderstandingTests.joint.2.2
      exact ⟨_,rule,four,on⟩
    intro x e _ _ z active v same
    have eq : judge.now = v := same
    exact eq ▸ active
  have hit : sight.event 0 4 6 := ⟨rfl,rfl⟩
  exact ⟨laws,⟨0,6,hit,II.p12 _ ground (laws 0) 4 rfl 6 hit⟩,fun no => (no rfl).elim⟩

def played (w : HelpfulImageTests.World) := frame.holds w 6

theorem reason : Reason judge played := by
  have joint : contact sight.event account sight.date 0 4 1 6 := by
    refine ⟨⟨rfl,rfl⟩,by decide,_,Rule.fresh,.inr rfl,.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    exact ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  have same : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => played w) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  let mark : Response account 4 1 6 (fun _ _ => False) (fun w _ => played w) Prop :=
    ⟨4,1,.inl rfl,.inl rfl,fun a _ => a,fun _ => True,
      fun w ⟨_,rule,_,_,on⟩ => (eq_true (account.sufficient _ _ rule w on)).symm⟩
  have yes := atObject sight ground rfl rfl registered joint same
    (fun _ _ => ⟨trivial,trivial⟩) mark (fun _ _ eq => eq)
  exact .internal (feature := fun w _ => played w) sight rfl yes

abbrev praise := commends (lesson false) true account o.subject 6

theorem review :
    Reason (d.during 2) (RationalContentment.explanation circuit 6) ∧
    III.ActiveJoy.joint circuit 3 2 6 ∧
    (∀ n, circuit.view.knowsAgain (fun w => IdeaEvents.input account w o.subject 6) n (d.date 2)) ∧
    (judge.subject ≠ o.subject ∧ Reason judge praise ∧ praise judge.now) ∧
    ∀ {T : Type} (mark : HelpfulImageTests.World → T),
      glory circuit 3 2 6 praise mark ↔ ∀ v, mark (d.date 2) = mark v → played v := by
  have joy := RationalContentmentTests.tie.2.2.1
  have move : new (body d account panel 3) (body d account panel 2) 6 :=
    ⟨(at2 _).mpr (.inr rfl),fun old => (by decide : 6 ≠ 5) ((at3 _).mp old)⟩
  exact earnedGlory judge (by decide) rfl (lesson false) true reason (audience true)
    base law (good 3 (by decide)) (good 2 (by decide)) six joy.1 move joy.2.1

theorem here : played (d.date 2) := ⟨rfl,.inr rfl⟩

/-- Precise testimony establishes glory. Seeing the camera
on also fits a trial where the lesson never goes through. -/
theorem ambiguous :
    glory circuit 3 2 6 praise praise ∧
    ¬ glory circuit 3 2 6 praise (fun w => frame.holds w 4) := by
  have test := @review.2.2.2.2
  refine ⟨(test praise).mpr fun w eq => ?_,?_⟩
  · exact ((criterion _ _ need (.inr rfl) w).mp (eq.mp review.2.2.2.1.2.2)).1
  intro yes
  have bad := (test _).mp yes (d.date 3) (propext (iff_of_true (.inl rfl) (.inr (.inl rfl))))
  simp [played,frame,live,d,stage] at bad

/-- A private record of the pattern alone needs public support.
A record of the teacher's actual contribution is sufficient
even if the public report is suppressed. -/
theorem withdrawalTest (on : Bool) :
    (affirmed account 1 (evidence (fun w => frame.holds w 4) praise on) (d.date 2) 6 ↔
      on = true) ∧
    affirmed account 1 (evidence (circuit.view.atLevel 1) praise on) (d.date 2) 6 := by
  have known := EnjoyingPower.recognized circuit.view reg six
  refine ⟨(EarnedGlory.withdrawal (lesson false) true need (.inr rfl) _ (audience true) here on).trans (or_iff_left ?_),
    (EarnedGlory.withdrawal (lesson false) true need (.inr rfl) _ (audience true) here on).mpr (.inr known)⟩
  intro yes
  have bad : played (d.date 3) :=
    occurs (yes (d.date 3) (propext (iff_of_true (.inl rfl) (.inr (.inl rfl)))))
  simp [played,frame,live,d,stage] at bad


open RationalContentmentTests (revised recalled earlier current)
open III.EnjoyingPowerTests (ready onlyGuide)
open III.StrengthOfDesireTests (mental3 mental2)

/-- With only a private memory of the pattern, the two
responses of IV.52 fit precisely the public and silent reports. -/
theorem publicOnly (on : Bool) :
    revised.tracks account (d.date 2) (evidence recalled praise on) (if on then 2 else 3) := by
  cases on
  · intro y check
    refine (earlier y check).trans ⟨?_,?_⟩
    · exact fun yes v same => yes v (congrArg Prod.fst same)
    exact fun yes v same => yes v (Prod.ext same (by simp [evidence]))
  intro y check
  refine (current y check).trans ⟨?_,?_⟩
  · intro yes v same
    have held : recalled v := (congrArg Prod.fst same).mp ⟨rfl,.inl rfl⟩
    have lauded : praise v := ((congrArg Prod.snd same).mp
      ⟨rfl,review.2.2.2.1.2.2⟩).2
    have act : played v := ((criterion _ _ need (.inr rfl) v).mp lauded).1
    have eq : d.date 2 = v := Prod.ext held.1.symm (by
      rcases act.2 with old|fresh
      · simp [recalled,pattern,old] at held
      exact fresh.symm)
    exact yes v eq
  exact fun yes v same => yes v (congrArg _ (show d.date 2 = v from same))

/-- The gain disappears with the report on this restricted
reading. The teacher's actual evidence would suffice in silence. -/
theorem vanishes (on : Bool) :
    (moreWays (revised.thinks 3) (revised.thinks (if on then 2 else 3)) ↔ on = true) ∧
    affirmed account 1 (evidence (circuit.view.atLevel 1) praise on) (d.date 2) 6 := by
  refine ⟨?_,(withdrawalTest on).2⟩
  cases on
  · exact ⟨fun ⟨_,yes,no⟩ => (no yes).elim,fun bad => (Bool.false_ne_true bad).elim⟩
  constructor
  · exact fun _ => rfl
  intro _
  have growth := revised.stronger (power 3) (power 2) (publicOnly false) (publicOnly true)
    (onlyGuide 3 (.inr rfl)) (onlyGuide 2 (.inl rfl)) (ready _) (ready _)
    (fun v same => Prod.ext (show recalled (d.date 2) = recalled v from congrArg Prod.fst same) (by simp [evidence]))
    mental3 mental2 (Nat.le_refl 1)
  have gain : 1 - 1 < 2 - 1 := growth.mpr ⟨6,.inr rfl,
    (EarnedGlory.withdrawal _ _ need (.inr rfl) recalled (audience true) here true).mpr (.inl rfl),
    fun knew => (by decide : 6 ≠ 5) ((at3 6).mp
      (revised.actsOf (publicOnly false) (.inr rfl) (ready 3 _ (.inr rfl)) knew))⟩
  exact ⟨2,mental2.1,fun fit => (Nat.not_le_of_gt gain) (Nat.sub_le_sub_right (mental3.2 2 fit) 1)⟩

end Ethica.Proofs.IV.EarnedGloryTests
