import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.SelfPreservation
import Ethica.Proofs.HumanEssence
import Ethica.Proofs.Aspects

namespace Ethica.Proofs.IV

open I II III III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImage III.OriginOfAction III.AwareEffort II.IdeaEvents ConsciousValue

variable {X A W C O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {concept : Concepts f p.express C}
  {r : CausalAccount f} {d : Trials o Nat} {panel : X → Prop}
  {x y z e : X} {u v : Nat} {w : W} (c : Circuit d r panel)

namespace CommonPower

/-- IV.29's reading of 'something in common'. The frame's
primitive commonality need not itself carry an attribute. -/
def shares (p : Production f) (x y : X) := ∃ a, p.express x a ∧ p.express y a

/-- A4 expressed at the level of inventories. Requiring the
contributor in the causal order does not by itself say which
resources a successful conception of the effect supplies. -/
def through (concept : Concepts f p.express C) (x e : X) :=
  ∀ inventory, concept.form e inventory → concept.form x inventory

/-- At the weaker level of indispensable resources, the extra
transport required for singular causes is exactly identified. -/
theorem passageIff (h : Ground f) (ok : Passage concept)
    (explain : ExplanationBy concept) (source : ¬ Substance f x) (result : ¬ Substance f e) :
    (∀ b, Requires concept x b → Requires concept e b) ↔ shares p x e := by
  obtain ⟨g,root,each⟩ := II.fromRoles h p.articulate p.efficacy concept ok explain
  obtain ⟨a,expr⟩ := p.articulate x g root.1.1.1 (root.2 x).1
  obtain ⟨b,out⟩ := p.articulate e g root.1.1.1 (root.2 e).1
  constructor
  · intro keep
    have keyX := explain.a4 _ _ ((each x a source expr).2 (.inl a) |>.mpr rfl)
    have same := requiredKey h concept ok result out (keep _ keyX)
    have eq := ok.recognizes e b result out a (Sum.inl.inj same)
    exact ⟨a,expr,eq.symm ▸ out⟩
  rintro ⟨j,input,output⟩ key need
  rw [requiredKey h concept ok source input need]
  exact explain.a4 _ _ (((each e j result output).2 (.inl j)).mpr rfl)

/-- Two causes of one effect need not cause one another. The
attribute at the effect is fixed by its explanatory role in II.6. -/
theorem joint (h : Ground f) (ok : Passage concept)
    (explain : ExplanationBy concept) (left : ¬ Substance f x) (right : ¬ Substance f y)
    (result : ¬ Substance f e) (one : through concept x e) (two : through concept y e) :
    ∃ a, p.express x a ∧ p.express y a ∧ p.express e a := by
  obtain ⟨a,ax,ae⟩ := (passageIff h ok explain left result).mp
    (fun _ need inventory ready => need inventory (one inventory ready))
  obtain ⟨b,by',be⟩ := (passageIff h ok explain right result).mp
    (fun _ need inventory ready => need inventory (two inventory ready))
  obtain ⟨_,_,each⟩ := II.fromRoles h p.articulate p.efficacy concept ok explain
  have eq : b = a := Sum.inl.inj (((each e a result ae).2 (.inl b)).mp
    (((each e b result be).2 (.inl b)).mpr rfl))
  exact ⟨a,ax,eq ▸ by',ae⟩

/-- The actual effect is absent on the lower trial. The subject
is a mode by II.10. The contributor may still be present on the
lower trial, although its contribution to the effect is absent. -/
theorem inputs (low : c.Trial u) (high : c.Trial v)
    (fixed : control (atTime d u) (atTime d v) r panel x)
    (gain : new (body d r panel u) (body d r panel v) e) :
    ¬ Substance f o.subject ∧ ¬ Substance f e ∧
      input r (d.date v) o.subject e ∧ PowerVariation.decisive r (d.date v) (d.date u) x e := by
  obtain ⟨_,_,_,_,_,hit,_⟩ := helped c.ground c.need low.power high.power fixed gain
  have actual : input r (d.date v) o.subject e := by
    obtain ⟨_,_,works⟩ := gain.1
    exact works
  obtain ⟨reas⟩ := c.ground.reasons
  have missing : ¬ f.holds (d.date u) e :=
    fun yes => gain.2 ⟨gain.1.1,(),member c.need gain.1.1 yes⟩
  obtain ⟨req,_,key,acts⟩ := actual
  have occursHere := r.present _ _ _ (acts _ key)
  refine ⟨fun sub => II.p10 c.ground.cognition reas ⟨_,occursHere⟩ o.absent _ sub
    (fun _ => Iff.rfl),?_,gain.1.2.choose_spec,hit⟩
  exact fun sub => II.p10 c.ground.cognition reas ⟨_,occurs hit.1⟩ ⟨_,missing⟩ _ sub
    (fun _ => Iff.rfl)

/-- This temporal regress is for the mind's standing power. It
does not identify which partner made a particular difference. -/
theorem standing (present : c.q.present (i.idea o.subject) w 0) :
    (∃ chain : Nat → X, chain 0 = i.idea o.subject ∧
      (∀ n, c.q.present (chain n) w 0) ∧
      ∀ n, ModeWithGap c.q (chain n) ∧ Link c.q (chain (n+1)) (chain n)) ∧
    ∃ z, Link c.q (i.idea o.subject) z ∧ f.needs z (i.idea o.subject) ∧
      PartII.Path (Link c.q) z (i.idea o.subject) := by
  obtain ⟨chain,start,here,steps,_⟩ := I.regressFromOrigin c.ground c.q c.law.dates (c.law.live w 0)
    c.law.mode present
  obtain ⟨_,⟨z,edge,need,back,_⟩,_⟩ := III.p6 c.ground c.p c.law.dates
    c.law.attack c.law.supply (c.law.needed.withdrawal c.law.supply c.law.own)
  exact ⟨⟨chain,start,here,steps⟩,z,edge,need,back⟩

/-- IV.20's answer test on the current view. Choosing this
description does not identify it with unaided human nature. -/
theorem responseIff (trial : c.Trial v) (test : panel e) :
    body d r panel v e ↔ SelfPreservation.own c.q c.t c.m (i.idea o.subject)
      (view o) (d.date v) (c.wire e) := by
  obtain ⟨back,sent⟩ := c.via _ test
  rw [SelfPreservation.ownIff c.ground c.op c.law _ ⟨c.partner e,back,sent True⟩]
  constructor
  · intro hit w _ same
    have knows := (c.response trial test true).mpr (iff_of_true hit rfl)
    exact ⟨c.partner e,eq_true rfl ▸ (knows w ((c.view.same 1 _ _).mpr same)).2⟩
  intro credit
  apply Classical.byContradiction
  intro missing
  have knows := (c.response trial test false).mpr (iff_of_false missing Bool.false_ne_true)
  obtain ⟨live,_,rfl,_,_,off⟩ := knows _ rfl
  obtain ⟨_,_,rfl,_,_,on⟩ := credit _ live.1.1 rfl
  have yes := (readIff c.ground c.op _ _ _ _).mp on
  have no := (readIff c.ground c.op _ _ _ _).mp off
  exact Bool.false_ne_true ((yes.symm.trans no).mp trivial)

/-- Only the actual contributions to tested effects at the upper
endpoint need conceptual transmission. -/
def inherits (concept : Concepts f p.express C) (r : CausalAccount f) (panel : X → Prop)
    (w : W) := ∀ z e, panel e → input r w z e → through concept z e

theorem changed {concept : Concepts f c.p.express C} (ok : Passage concept)
    (explain : ExplanationBy concept) (low : c.Trial u) (high : c.Trial v)
    (fixed : control (atTime d u) (atTime d v) r panel x)
    (mode : ¬ Substance f x) (pass : inherits concept r panel (d.date v))
    (gain : new (body d r panel u) (body d r panel v) e) :
    (∃ a, c.p.express o.subject a ∧ c.p.express x a ∧ c.p.express e a) ∧
    f.cause o.subject e ∧ f.cause x e ∧
    new (SelfPreservation.own c.q c.t c.m (i.idea o.subject) (view o) (d.date u))
      (SelfPreservation.own c.q c.t c.m (i.idea o.subject) (view o) (d.date v)) (c.wire e) := by
  obtain ⟨human,variableEffect,act,decisive⟩ := inputs c low high fixed gain
  have actual := joint c.ground ok explain human mode variableEffect
    (pass _ _ gain.1.1 act) (pass _ _ gain.1.1 decisive.1)
  obtain ⟨_,law,uses,_⟩ := act
  obtain ⟨_,rule,took,_⟩ := decisive.1
  exact ⟨actual,r.produces _ _ law _ uses,r.produces _ _ rule _ took,
    (responseIff c high gain.1.1).mp gain.1,mt (responseIff c low gain.1.1).mpr gain.2⟩

end CommonPower

open CommonPower

/-- IV.29 for a controlled change in power, assessed in either
direction. Apply the argument to the shared exercise without a
premise that the helper directly causes the person. -/
theorem p29 {concept : Concepts f c.p.express C} (ok : Passage concept)
    (explain : ExplanationBy concept) (low : c.Trial u) (high : c.Trial v)
    (fixed : control (atTime d u) (atTime d v) r panel x)
    (mode : ¬ Substance f x) (pass : inherits concept r panel (d.date v))
    (ev : BodyEvidence o c.p r o.subject K)
    (ext : ∀ e, panel e → i.aspect e = i.extension)
    (dates : ∀ e, new (body d r panel u) (body d r panel v) e →
      ReflectiveOrder.CompleteAt (d.during v) e) :
    (∀ e, new (body d r panel u) (body d r panel v) e → shares c.p o.subject x) ∧
    (∀ joy, felt c x u v joy → shares c.p o.subject x) ∧
    (certain c u v → ∃ e a, c.p.express o.subject a ∧ c.p.express x a ∧ c.p.express e a ∧
      f.cause o.subject e ∧ f.cause x e ∧ reflected c x u v e ∧
      new (SelfPreservation.own c.q c.t c.m (i.idea o.subject) (view o) (d.date u))
        (SelfPreservation.own c.q c.t c.m (i.idea o.subject) (view o) (d.date v)) (c.wire e)) := by
  have assessed (knows : certain c u v) :
      ∃ e a, c.p.express o.subject a ∧ c.p.express x a ∧ c.p.express e a ∧
        f.cause o.subject e ∧ f.cause x e ∧ reflected c x u v e ∧
        new (SelfPreservation.own c.q c.t c.m (i.idea o.subject) (view o) (d.date u))
          (SelfPreservation.own c.q c.t c.m (i.idea o.subject) (view o) (d.date v)) (c.wire e) := by
    obtain ⟨_,e,hit,reflected,call⟩ := (IV.p8 c ev low high fixed ext dates true).mp knows
    have check : panel e := by
      obtain ⟨a,pick,eq⟩ := hit.1.1
      have same : a = e := by simpa only [i.faithful] using congrArg i.object eq
      exact same ▸ pick
    have gain : new (body d r panel u) (body d r panel v) e :=
      (c.callsIff low high (b := true) check).mp call
    obtain ⟨⟨a,left,right,out⟩,one,two,test⟩ := changed c ok explain low high fixed mode pass gain
    exact ⟨e,a,left,right,out,one,two,reflected,test⟩
  refine ⟨?_,?_,assessed⟩
  · intro e gain
    obtain ⟨⟨a,left,right,_⟩,_⟩ := changed c ok explain low high fixed mode pass gain
    exact ⟨a,left,right⟩
  intro joy value
  obtain ⟨_,a,left,right,_⟩ := assessed ((IV.p8 c ev low high fixed ext dates joy).mpr value)
  exact ⟨a,left,right⟩

end Ethica.Proofs.IV
