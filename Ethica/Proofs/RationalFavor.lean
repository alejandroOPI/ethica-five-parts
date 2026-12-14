import Ethica.Proofs.SharingUnderstanding
import Ethica.Proofs.ActiveLimit
import Ethica.Proofs.Attribution

namespace Ethica.Proofs.IV

open I II III III.ActiveJoy III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PromotingAction III.PowerVariation II.ConsequentIdeas
open SharingUnderstanding JudgingDesire ConsciousValue GuidedLife

variable {X A W O P J F B D K Y M : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {r : CausalAccount f} {d : Trials o Nat} {panel : X → Prop}
  {c : Circuit d r panel} {a x : X} {u v : Nat}

namespace RationalFavor

/-- The other person supplies one input. Withhold only that
contribution when testing whether a complete rule survives. -/
def passes (r : CausalAccount f) (w : W) (key e : X) (on : Bool) :=
  ∃ req, r.rule e req ∧ ∀ z, req z → r.exerts w z e ∧ (z = key → on = true)

theorem switch {w b : W} {key e : X} (cause : PowerVariation.decisive r w b key e) :
    passes r w key e true ∧ ¬ passes r w key e false := by
  obtain ⟨⟨req,law,_,all⟩,_,needed⟩ := cause
  refine ⟨⟨_,law,fun z hit => ⟨all z hit,fun _ => rfl⟩⟩,?_⟩
  rintro ⟨other,rule,works⟩
  exact Bool.false_ne_true ((works key (needed other rule (fun z hit => (works z hit).1))).2 rfl)

/-- The provider is the person operating the identified input.
The accompanying description must settle who supplied it and
that it was decisive. The controller assignment is independent
of whether the lesson helps its recipient. -/
def role (c : Circuit d r panel) (a : X) (u : Nat) (owner : W → Y) (y : Y) (w : W) :=
  owner w = y ∧ PowerVariation.decisive r w (d.date u) (i.idea (c.source a)) (i.idea a)

def scene (c : Circuit d r panel) (a : X) (u : Nat) (owner : W → Y) (read : W → M) :
    V.Context Nat M Y where
  joy n := moreWays (mind d r panel u) (mind d r panel n)
  sadness n := moreWays (mind d r panel n) (mind d r panel u)
  withIdea n tag := tag = read (d.date n)
  presents tag y := ∀ w, tag = read w → role c a u owner y w

theorem loveIff (c : Circuit d r panel) (a : X) (u v : Nat)
    (owner : W → Y) (read : W → M)
    (joy : moreWays (mind d r panel u) (mind d r panel v))
    (cause : PowerVariation.decisive r (d.date v) (d.date u) (i.idea (c.source a)) (i.idea a)) :
    (scene c a u owner read).love (owner (d.date v)) v ↔
      Profiles.Settled read (role c a u owner (owner (d.date v))) (d.date v) := by
  constructor
  · rintro ⟨_,tag,eq,presents⟩ w same
    exact propext (iff_of_true ⟨rfl,cause⟩ (presents w (Eq.trans eq same)))
  intro known
  exact ⟨joy,_,rfl,fun w same => (known w same).mp ⟨rfl,cause⟩⟩

/-- Both the availability of the subject and the questioned
contribution enter this positive answer. -/
def signal (o : Observer i O) (question : W → Prop) (w : W) :=
  f.holds w o.subject ∧ question w

theorem rational {question : W → Prop}
    (alive : Reason o (fun w => f.holds w o.subject)) (learned : Reason o question) :
    Reason o (signal o question) := by
  let facts (b : Bool) := if b then question else fun w => f.holds w o.subject
  exact .infer facts (fun q => q false ∧ q true) (by intro b; cases b; exact alive; exact learned)

/-- III.Def.Aff.19 on a transmission reading. The packet is
made available by the thought receiving this very contribution.
The benefit is a new inference available to another person. -/
def favor (t : Lesson P J F Prop B D W) (who : P) (c : Circuit d r panel) (a : X)
    (u v : Nat) (owner : W → Y) (read : W → M) :=
  (scene c a u owner read).love (owner (d.date v)) v ∧
    t.teaches who (passes r (d.date v) (i.idea (c.source a)) (i.idea a))

end RationalFavor

open RationalFavor

/-- IV.51, alternative proof. A controlled gain on IV.37's
teaching exercise gives favor exactly when the listener can
benefit and the provider can be identified. Rational guidance
of that exercise is tested separately from the sign of the joy. -/
theorem rationalFavor (t : Lesson P J F Prop B D W)
    (rationalStock : ∀ j, Reason (d.during v) (t.stock j))
    (proof : RationalSources.From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a))
    {occasion : FavouredBelief.Occasion d r panel x a true} {plan : PromotingAction.Plan X}
    (j : JudgingDesire.Appraisal c occasion u v K) (known : certain c u v)
    (ready : Ready occasion plan) (law : reports c occasion plan)
    (alive : Reason (d.during v) (fun w => f.holds w o.subject))
    (guidance : guides (signal o t.question) c.t c.m (i.idea o.subject) (c.wire a) (d.date v))
    (owner : W → Y) (read : W → M) :
    Reason (d.during v) (signal o t.question) ∧
    ActiveJoy.joint c u v a ∧ ActiveJoy.freshInput c u v a ∧
    Starts occasion plan (c.source a) ∧
    ∀ who, favor t who c a u v owner read ↔
      Profiles.Settled read (role c a u owner (owner (d.date v))) (d.date v) ∧
      t.teaches who (plan.forecast x (c.source a)) := by
  obtain ⟨reason,_,_,_,act,_,forecast⟩ := IV.p37 t rationalStock proof topic j known ready law
  have fact := RationalFavor.rational alive reason
  have action : active c v a :=
    GuidedLife.understanding c.ground c.op fact guidance
  obtain ⟨joy,e,thought,seen,call⟩ :=
    (IV.p8 c j.evidence j.lower j.higher j.fixed j.extended j.dates true).mp known
  have check : panel e := by
    obtain ⟨z,inPanel,eq⟩ := thought.1.1
    exact (show z = e by simpa only [i.faithful] using congrArg i.object eq) ▸ inPanel
  obtain ⟨req,rule,used,_⟩ := seen.2.2.2.2.1.1
  have unique := j.one e check (r.produces _ _ rule _ used)
  subst e
  have joint : ActiveJoy.joint c u v a := ⟨joy,thought,call,action⟩
  have provider := seen.2.2.2.2.2.1
  refine ⟨fact,joint,contributor c joint,act,fun who => ?_⟩
  rw [favor,loveIff c a u v owner read joy provider,(forecast who).1,t.test (d.date v)]
  exact and_congr_right fun _ => and_iff_right (switch provider)

end Ethica.Proofs.IV
