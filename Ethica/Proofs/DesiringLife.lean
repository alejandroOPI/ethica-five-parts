import Ethica.Proofs.SelfPreservation
import Ethica.Proofs.StrengthOfDesire

namespace Ethica.Proofs.IV

open I II III PartII III.AwareEffort III.ActualEssence III.PowerVariation
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.RecalledAffect

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) (m : c.Means) {base n : Nat} {e u : X} {b : Bool}

namespace DesiringLife

/-- A proposed exercise of living well. The standard of excellence
can select any part of the panel of the subject's own exercises.
A gain calls for maintenance, a loss for restoration. No forecast
about the subject's own survival is made here. -/
def seeks (excellent : X → Prop) (base n : Nat) (b : Bool) (e u : X) :=
  excellent e ∧ RecalledAffect.shift b (body d r panel base) (body d r panel n) e ∧
    c.useful m e ∧ m.move (c.wire e) = u

/-- Exercise and life at the instant of desiring. The act singled
out by the response for this object is the same act measured by
all the subject's returning contributions in III.7. -/
def simultaneous (n : Nat) (b : Bool) (e : X) :=
  let x := i.idea o.subject
  ∀ w, c.view.atLevel 1 (d.date n) = c.view.atLevel 1 w →
    f.holds w o.subject ∧ f.holds w x ∧ c.q.present x w 0 ∧
    ∃ a, c.t.acts w x a ∧ (∀ y, c.t.acts w x y → y = a) ∧
      c.m.test a (c.wire e) = (b = true) ∧
      striving c.q c.t c.m c.out x w = marks c.m c.out (feeds c.q x) x a ∧
      striving c.q c.t c.m c.out x w (c.partner e) (c.wire e) (b = true) ∧
      indefinite c.q c.nature c.t c.m c.out x (c.partner e) (c.wire e) w

theorem together (now : c.Trial n) (check : panel e) (hit : c.known n e b) :
    simultaneous c n b e := by
  intro w same
  obtain ⟨z,event⟩ := now.event
  have bodyNow := BodilyKnowledge.byEvent d c.reg o.includes event w
    ((c.view.same 1 _ _).mp same)
  have mindNow := (c.dates w).mpr bodyNow
  have here := now.within w same mindNow
  obtain ⟨a,act,only,measure,_⟩ :=
    (III.p7 c.ground c.op c.law.dates c.law.supply (c.law.needed.withdrawal c.law.supply c.law.own) c.out (fun y via => c.law.register y via.1) here).2
  obtain ⟨_,answer⟩ := hit w same
  exact ⟨bodyNow,mindNow,here,a,act,only,(measure ▸ answer :
    marks c.m c.out (feeds c.q (i.idea o.subject)) _ a _ _ _).2.2,measure,answer,
    onRoute c.ground c.op c.law.returning (c.via e check) here⟩

/-- The determination to act is already a present exercise,
even if the person's forecast has no realizable outcome. -/
theorem determination {excellent : X → Prop}
    (first : c.Trial base) (now : c.Trial n)
    (want : seeks c m excellent base n b e u) :
    c.wants m base n b u ∧ simultaneous c n b e := by
  obtain ⟨_,change,use,rfl⟩ := want
  have check : panel e := by cases b <;> exact change.1.1
  exact ⟨(c.wantsIff m first now _).mpr ⟨e,change,use,rfl⟩,
    together c now check ((c.callsIff first now check).mpr change).2⟩

/-- The same act has an affirmative returning output at every
test recording actual existence. The premise is about the test's
meaning across histories, independently of its answer here. -/
theorem recorded {Act K : Type} {q : Scope f Nat} {t : History f W Act}
    {device : Mechanism f Act K Prop} {out : Output X K Prop}
    {x : X} {w : W} {k : K} {a : Act}
    (here : q.present x w 0) (only : ∀ other, t.acts w x other → other = a)
    (records : RecordsLife q t device x 0 k True)
    (returns : SelfPreservation.returnsOn q out x k) :
    device.test a k = True ∧ SelfPreservation.effort q t device out x w k := by
  have yes := (records w).mp here
  have ⟨y,act,value⟩ := yes
  exact ⟨only y act ▸ value,(SelfPreservation.output returns).mpr yes⟩

/-- On the very wire requesting the means, IV.20's *affirmative*
effort distinguishes maintenance from repair. -/
theorem affirmative (hit : simultaneous c n b e) (check : panel e) :
    SelfPreservation.effort c.q c.t c.m c.out (i.idea o.subject) (d.date n) (c.wire e)
      ↔ b = true := by
  have via := c.via e check
  have returns : SelfPreservation.returnsOn c.q c.out (i.idea o.subject) (c.wire e) :=
    ⟨_,via.1,via.2 _⟩
  rw [SelfPreservation.output returns]
  obtain ⟨_,_,_,a,act,only,read,_⟩ := hit _ rfl
  constructor
  · rintro ⟨y,other,yes⟩
    rw [only y other,read] at yes
    exact of_eq_true yes
  exact fun yes => ⟨a,act,read.trans (eq_true yes)⟩

/-- Every successful attainment, by whichever sufficient route,
requires the living person's own activity. This concerns what the
goal would involve, regardless of the accuracy of any forecast. -/
theorem attainment {excellent : X → Prop}
    (want : seeks c m excellent base n b e u) (w : W) (achieved : f.holds w e) :
    IdeaEvents.input r w o.subject e ∧ f.holds w o.subject := by
  have check : panel e := by cases b <;> exact want.2.1.1.1
  have act := member c.need check achieved
  have ⟨_,_,my,on⟩ := act
  exact ⟨act,r.present _ _ _ (on _ my)⟩

/-- Check the forecast separately for the exercise and the
person. No rule for one is stipulated to contain a rule for the
other. The settings are possible represented outcomes. -/
def agrees (plan : PromotingAction.Plan X) (f : Frame X A W)
    (scene : Bool → W) (u y : X) :=
  ∀ setting, plan.forecast y u setting ↔ f.holds (scene setting) y

/-- The extra price of separately promoting life through the
same means. A bypass for existence need not allow living well. -/
theorem independent (plan : PromotingAction.Plan X) (subject : X)
    (yes : plan.forecast subject u true) :
    plan.turns subject true u ↔
      ∀ req, plan.rule subject req → plan.enough u req → req (plan.key u) := by
  rw [plan.turnsIff]
  apply and_iff_right
  obtain ⟨req,rule,all⟩ := yes
  refine ⟨req,rule,fun z key other => ?_⟩
  simpa only [ite_eq_right other] using all z key

end DesiringLife

open DesiringLife

/-- IV.21. Distinguish the actual determination of this person to
act, the exercise represented in a successful pursuit, and the
stronger claim that the same means is pivotal for being alive. -/
theorem p21 (excellent : X → Prop)
    (first : c.Trial base) (now : c.Trial n)
    (want : seeks c m excellent base n b e u)
    (scene : Bool → W)
    (work : agrees m.plan f scene u e)
    (person : agrees m.plan f scene u o.subject) :
    c.wants m base n b u ∧ simultaneous c n b e ∧
    IdeaEvents.input r (scene true) o.subject e ∧
    f.holds (scene true) o.subject ∧ m.plan.forecast o.subject u true ∧
    (m.plan.turns o.subject true u ↔ ¬ f.holds (scene false) o.subject) := by
  have ⟨ask,effort⟩ := determination c m first now want
  have success := (m.plan.turnsIff _ _ true).mpr want.2.2.1.2
  rw [want.2.2.2] at success
  obtain ⟨exercise,alive⟩ := attainment c m want _ ((work true).mp success.1)
  have forecast := (person true).mpr alive
  exact ⟨ask,effort,
    exercise,alive,forecast,⟨fun go off => go.2 ((person false).mpr off),
      fun missing => ⟨forecast,fun yes => missing ((person false).mp yes)⟩⟩⟩

end Ethica.Proofs.IV
