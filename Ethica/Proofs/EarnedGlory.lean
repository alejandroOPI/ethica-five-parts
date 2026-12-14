import Ethica.Proofs.RationalContentment
import Ethica.Proofs.RationalFavor

namespace Ethica.Proofs.IV

open I II III II.ConsequentIdeas II.IdeaEvents III.EnjoyingPower
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.ActiveJoy SharingUnderstanding RationalContentment

variable {X A W O V P J F B D L G Z : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {s t : Nat} {y : X} {stock : L → W → G}

namespace EarnedGlory

/-- A possible standard of praise under IV.37S1. A judge
commends this instructor for this exercise if switching their
contribution makes a new inference available to the pupil. -/
def commends (lesson : Lesson P J F Prop B D W) (who : P)
    (r : CausalAccount f) (body y : X) (w : W) :=
  lesson.teaches who (RationalFavor.passes r w body y)

theorem criterion (lesson : Lesson P J F Prop B D W) (who : P)
    (need : requiresBody r o.subject panel) (check : panel y) (w : W) :
    commends lesson who r o.subject y w ↔ f.holds w y ∧ lesson.reaches who := by
  rw [commends,lesson.test w]
  refine and_congr_left fun _ => ⟨?_,?_⟩
  · rintro ⟨⟨req,law,all⟩,_⟩
    exact r.sufficient _ _ law w (fun z hit => (all z hit).1)
  intro here
  obtain ⟨req,law,_,all⟩ := member need check here
  refine ⟨⟨_,law,fun z hit => ⟨all z hit,fun _ => rfl⟩⟩,?_⟩
  rintro ⟨other,rule,used⟩
  exact Bool.false_ne_true ((used _ (need y check other rule)).2 rfl)

/-- A fixed policy can be applied rationally when its transmission
test holds and the exercise is known to the judge. -/
theorem assessment (judge : Observer i V) (lesson : Lesson P J F Prop B D W) (who : P)
    (need : requiresBody r o.subject panel) (check : panel y)
    (read : Reason judge (fun w => f.holds w y)) (help : lesson.reaches who) :
    Reason judge (commends lesson who r o.subject y) := by
  have eq : commends lesson who r o.subject y = fun w => f.holds w y :=
    funext fun w => propext ((criterion lesson who need check w).trans (and_iff_left help))
  exact eq.symm ▸ read

/-- A strong, veridical case of imagining the other praising
this deed. The received mark leaves no compatible case of silence
or praise for a different deed alone. -/
def pictures (praise : W → Prop) (mark : W → Z) (w : W) :=
  ∀ v, mark w = mark v → praise v

/-- III.Def.Aff.30. Joy is measured before asking what the
actor pictures the judge saying. -/
def glory (c : Circuit d r panel) (s t : Nat) (y : X) (praise : W → Prop) (mark : W → Z) :=
  moreWays (mind d r panel s) (mind d r panel t) ∧
    affirmed r o.subject (c.view.atLevel 1) (d.date t) y ∧ pictures praise mark (d.date t)

/-- The scholium. Mute the report and hold private evidence
fixed. With a faithful report, precisely the cases with a
private ambiguity depend on it for positive self-credit. -/
def evidence (privateView : W → Z) (praise : W → Prop) (on : Bool) (w : W) :=
  (privateView w, on = true ∧ praise w)

theorem withdrawal (lesson : Lesson P J F Prop B D W) (who : P)
    (need : requiresBody r o.subject panel) (check : panel y) (privateView : W → Z)
    (help : lesson.reaches who) {w : W} (here : f.holds w y) (on : Bool) :
    affirmed r o.subject (evidence privateView (commends lesson who r o.subject y) on) w y ↔
      on = true ∨ affirmed r o.subject privateView w y := by
  constructor
  · intro yes
    cases on
    · exact .inr fun v same => yes v (Prod.ext same (by simp [evidence]))
    exact .inl rfl
  rintro (live|known) v same
  · have seen := (congrArg Prod.snd same).mp
      ⟨live,(criterion lesson who need check w).mpr ⟨here,help⟩⟩
    exact member need check ((criterion lesson who need check v).mp seen.2).1
  exact known v (congrArg Prod.fst same)

end EarnedGlory

open EarnedGlory

/-- IV.58. Reason can ground the actor's own joy as well as
a different person's commendation of the very same exercise.
The last step asks which reports convey that commendation. -/
theorem earnedGlory (judge : Observer i V) (other : judge.subject ≠ o.subject)
    (same : judge.now = d.date t) (lesson : Lesson P J F Prop B D W) (who : P)
    (read : Reason judge (fun w => f.holds w y)) (help : lesson.reaches who)
    (basis : ∀ j, Reason (d.during t) (stock j)) (law : sources c stock)
    (early : c.Trial s) (late : c.Trial t) (hit : d.event t o.subject y)
    (gain : moreWays (mind d r panel s) (mind d r panel t))
    (movement : new (body d r panel s) (body d r panel t) y)
    (thought : new (mind d r panel s) (mind d r panel t) (i.idea y)) :
    let praise := commends lesson who r o.subject y
    Reason (d.during t) (explanation c y) ∧ ActiveJoy.joint c s t y ∧
    (∀ n, c.view.knowsAgain (fun w => input r w o.subject y) n (d.date t)) ∧
    (judge.subject ≠ o.subject ∧ Reason judge praise ∧ praise judge.now) ∧
    ∀ {T : Type} (mark : W → T), glory c s t y praise mark ↔
      ∀ v, mark (d.date t) = mark v → f.holds v y := by
  intro praise
  have check := movement.1.1
  obtain ⟨_,reason,active,_⟩ := RationalContentment.rational basis law check
  have actual := occurs ((c.reg.laws t).active _ _ o.includes hit)
  refine ⟨reason,(request c early late gain movement thought).2.mpr active,
    (selfOfContribution c.view c.reg hit c.dates).1,
    ⟨other,assessment judge lesson who c.need check read help,
      same.symm ▸ (criterion lesson who c.need check _).mpr ⟨actual,help⟩⟩,?_⟩
  intro T mark
  exact ⟨fun yes v eq => ((criterion lesson who c.need check v).mp (yes.2.2 v eq)).1,
    fun yes => ⟨gain,EnjoyingPower.recognized c.view c.reg hit,
      fun v eq => (criterion lesson who c.need check v).mpr ⟨yes v eq,help⟩⟩⟩

end Ethica.Proofs.IV
