import Ethica.Proofs.DirectValue
import Ethica.Proofs.SharingUnderstanding
import Ethica.Proofs.ForecastRestraint

namespace Ethica.Proofs.IV

open I II III III.PowerVariation III.HelpfulImage III.PromotingAction
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open II.ConsequentIdeas SharingUnderstanding JudgingDesire ConsciousValue RationalSources

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {x a : X} {base n u v : Nat}

namespace HarmfulHatred

/-- Hatred as attributed sadness. The direct loss is already
present before asking about the effects of any response. -/
theorem loss (h : Ground f) (need : requiresBody r o.subject panel)
    (high : TrialsOfPower (atTime d base) r panel) (low : TrialsOfPower (atTime d n) r panel)
    (hate : (SoughtRelief.feeling d (atTime d base) r panel n).hate x ()) :
    DirectValue.improves (atTime d n) (atTime d base) panel ∧
    ¬ DirectValue.worsens (atTime d n) (atTime d base) panel := by
  obtain ⟨_,bad,no,_⟩ := IV.p41 h need low high hate.1
  exact ⟨bad,no⟩

variable {K : Type} {ally : FavouredBelief.Occasion d r panel x a true}

/-- Recover the single-loss condition of III.39 on the calibrated
trials of IV.19. The comparison runs from high to low. -/
theorem remaining (j : JudgingDesire.Appraisal c ally u v K)
    (z : X) (other : z ≠ i.idea a) (on : mind d r panel v z) :
    mind d r panel u z := by
  obtain ⟨e,hit,rfl⟩ := (correspondence c.ground c.need j.higher.power z).mp on
  apply Classical.byContradiction
  intro none
  have extra : new (body d r panel u) (body d r panel v) e :=
    ⟨hit,fun old => none ((correspondence c.ground c.need j.lower.power _).mpr ⟨e,old,rfl⟩)⟩
  obtain ⟨_,_,_,_,_,left,_⟩ := helped c.ground c.need j.lower.power j.higher.power j.fixed extra
  obtain ⟨_,law,member,_⟩ := left.1
  exact other (congrArg i.idea (j.one e hit.1 (r.produces _ _ law _ member)))

/-- The hostile movement is extracted from the loss and the
motor apparatus. Its identity with the channel of IV.19 follows
from the controlled comparison, independently of the forecast. -/
theorem withdrawal (q : FavouredBelief.Occasion d r panel x a false)
    (j : JudgingDesire.Appraisal c ally q.date q.base K)
    (hate : (SoughtRelief.feeling d (atTime d q.base) r panel q.date).hate x ())
    {plan : Plan X} (motor : Motor q plan) :
    certain c q.date q.base ∧ q.aim ∧ Starts q plan (c.source a) := by
  have known := (comparison c j.lower j.higher).mpr
    (DirectValue.restored c.ground c.need j.lower.power j.higher.power hate.1)
  have ref := (JudgingDesire.response j known).2.2.1
  obtain ⟨e,yes,no⟩ := SupportForImages.witness hate.1
  have eq : e = i.idea a := Classical.byContradiction fun ne => no (remaining j e ne yes)
  subst e
  obtain ⟨aim,z,start⟩ := movement q plan c.ground c.reg ⟨yes,no⟩ motor
  obtain ⟨⟨_,_,mem,works⟩,missing,_⟩ := ref.2.2.2.2.1
  have same : c.source a = z := Classical.byContradiction fun ne =>
    missing ((motor.isolate z start.1).1 _ ne (works _ mem))
  exact ⟨known,aim,same.symm ▸ start⟩

/-- The difference between withdrawal and injury in III.39.
The forecast may include an independent route to the other
person's opportunity or to the evidence itself. -/
theorem blocks {P J F B D G : Type} {y : X} (aud : ApprovalEffort.Audience G y)
    (regard : PartIII.Affect.seeks aud.depicted)
    (plan : Plan X) (op : X) (t : Lesson P J F Prop B D W) (who : P) (sample : W) :
    (ForecastRestraint.affects aud plan op false ↔ plan.pivotal y op) ∧
    (t.teaches who (plan.forecast y op) ↔
      ForecastRestraint.affects aud plan op false ∧ t.reaches who) := by
  have iff := ForecastRestraint.affectsIff aud regard plan op false
  exact ⟨iff,(t.test sample who _).trans
    (and_congr ((plan.turnsIff y op true).trans iff.symm) Iff.rfl)⟩

end HarmfulHatred

/-- IV.45. The hostile direction of III.39 is judged against
the same person's opportunity for understanding under IV.37.
The two starts are on different occasions. What is lost for
the other person is an inference in the forecast, conditional
on a communicable question. There is no premise that the
hostile act prevails or destroys its recipient. -/
theorem p45 {P J F B D K L : Type}
    (q : FavouredBelief.Occasion d r panel x a false)
    (hate : (SoughtRelief.feeling d (atTime d q.base) r panel q.date).hate x ())
    (listener : Observer i B) (ev : BodyEvidence listener c.p r x L)
    (other : o.subject ≠ x)
    (t : Lesson P J F Prop B D W) (who : P)
    (prior : ∀ w, t.prior who w = listener.view (i.idea x) w)
    (rational : ∀ j, Reason (d.during q.base) (t.stock j))
    (proof : From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a))
    {ally : FavouredBelief.Occasion d r panel x a true} {plan : Plan X}
    (j : JudgingDesire.Appraisal c ally q.date q.base K)
    (ready : Ready ally plan) (law : reports c ally plan) (motor : Motor q plan) :
    listener.subject = x ∧ o.subject ≠ listener.subject ∧
    DirectValue.improves (atTime d q.date) (atTime d q.base) panel ∧
    ¬ DirectValue.worsens (atTime d q.date) (atTime d q.base) panel ∧
    q.aim ∧ Starts q plan (c.source a) ∧ plan.turns x false (c.source a) ∧
    ally.aim ∧ Starts ally plan (c.source a) ∧
    Reason (d.during q.base) t.question ∧
    t.question (d.date ally.date) ∧ ¬ t.question (d.date q.date) ∧
    (t.teaches who (plan.forecast x (c.source a)) ↔ t.reaches who) ∧
    (listener.view (i.idea listener.subject) (d.date q.base) =
        listener.view (i.idea listener.subject) (d.date q.date) →
      PartII.Determines (t.received who) (readings t.stock) →
      From (t.offered who (plan.forecast x (c.source a) true)) t.question ∧
      ¬ From (t.offered who (plan.forecast x (c.source a) false)) t.question) := by
  obtain ⟨_,body,_⟩ := II.byResponseProfiles listener c.ground ev.reg c.p ev.locality ev.readable ev.covered
    ev.realized x ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨bad,no⟩ := HarmfulHatred.loss c.ground c.need j.higher.power j.lower.power hate
  obtain ⟨known,aim,act⟩ := HarmfulHatred.withdrawal q j hate motor
  obtain ⟨clear,_,off,want,give,_,all⟩ := IV.p37 t rational proof topic j known ready law
  have active := (topic _).mpr (give.2.2.2.2.2.2.2.2.mpr rfl)
  refine ⟨body,body.symm ▸ other,bad,no,aim,act,(plan.turnsIff _ _ _).mpr
    (ready.forecast _ act.1),want,give,clear,active,off,(all who).1,?_⟩
  intro same read
  apply (all who).2 _ |>.1 read
  rw [prior,prior]
  rw [body] at same
  exact same

end Ethica.Proofs.IV
