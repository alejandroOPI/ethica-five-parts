import Ethica.Proofs.ReciprocatedHatred
import Ethica.Proofs.Detachment
import Ethica.Proofs.JointAttachment

namespace Ethica.Proofs

open I II PartII PartIII Affect

namespace III.ChangeOfFocus

open ApprovalEffort ApprovalEffort.Audience ReciprocatedHatred FellowFeeling

variable {F X : Type} {x : X} (v : Audience F x)

/-- For each displayed sign, look for an exercised contributor to
the impression whose content includes the mark. A sufficient rule
for the impression can require many more things than this one
source of the mark. -/
def byMark : Reading v where
  story k req := shown v.frame v.mark v.feeling k ∧
    ∃ y, Involves v.frame y (v.mark k) ∧ req = (· = y)
  scene y := IdeaEvents.input v.account (v.trials.date v.start) y v.impact
  fits := by
    obtain ⟨_,_,row,law,_,key,on⟩ := v.hit
    intro k _
    refine ⟨fun ⟨_,rule,_⟩ => rule.1,fun shown => ⟨_,⟨shown,_,shown,rfl⟩,?_⟩⟩
    rintro _ rfl
    exact ⟨row,law,key,on⟩

theorem distinct : v.spectator ≠ v.feeling := by
  obtain ⟨_,_,_,law,member,_,_⟩ := v.other
  exact v.account.external _ _ law _ member

/-- III.27 supplies both presentations even after the change of
explanation. In particular, the other person has not been forgotten. -/
theorem images :
    Reading.image v v.spectator ∧ Reading.image v v.feeling := by
  obtain ⟨person,feeling,_⟩ :=
    III.p27 v.ground v.registered v.other v.hit (.inl ⟨rfl,v.recognition⟩)
      v.later v.clear v.unopposed (fun lt => ⟨v.cover lt,v.cover lt⟩)
      v.detect v.bodies v.pictured v.like v.safe v.neutral
  exact ⟨person,feeling⟩

/-- The observed affection is itself one of the actual inputs.
Thus omitting any other contributor preserves all the signs. -/
theorem retained {y : v.Y} (ne : y ≠ v.feeling) :
    (byMark v).without y = shown v.frame v.mark v.feeling := by
  obtain ⟨_,_,row,law,_,key,on⟩ := v.hit
  funext k
  apply propext
  refine ⟨fun ⟨_,rule,_⟩ => rule.1,fun yes => ⟨_,⟨yes,_,yes,rfl⟩,?_⟩⟩
  rintro _ rfl
  exact ⟨⟨row,law,key,on⟩,ne.symm⟩

/-- Only for a present encounter does separation of current marks
apply directly to the original impact. No assumption of a unique
physical rule or sole cause is needed. -/
theorem baseline (now : v.start = v.date) :
    v.own.body.number ((byMark v).without v.feeling) =
    v.own.body.number (fun _ => False) := by
  apply v.own.limited
  intro k test
  apply iff_false_intro
  rintro ⟨_,⟨_,y,mark,rfl⟩,on⟩
  obtain ⟨⟨row,law,key,_⟩,away⟩ := on y rfl
  have needs := v.ground.cognition _ _ (v.account.produces _ _ law y key)
  have event : v.trials.event v.date v.observer.subject v.impact := now ▸ v.hit.1
  obtain ⟨_,_,_,hit,_,input,_⟩ := v.hit
  exact (v.safe k test _ event (v.account.external _ _ hit _ input).symm).2 y needs away mark

theorem credits (now : v.start = v.date) :
    (byMark v).reply.cause v.feeling () := by
  obtain ⟨up,down,_⟩ := v.own.body.direction ((byMark v).without v.feeling)
  rw [baseline v now] at up down
  exact ⟨_,⟨(images v).2,fun _ hit => Nat.lt_irrefl _ (up.mp hit),
    fun _ hit => Nat.lt_irrefl _ (down.mp hit)⟩,rfl⟩

theorem only {b : Bool} (feel : reacts b v.response) {y : v.Y}
    (credit : (byMark v).reply.cause y ()) : y = v.feeling := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,⟨_,denyJoy,denyPain⟩,(rfl : z = y)⟩ := credit
  rw [retained v ne] at denyJoy denyPain
  have same := FellowFeeling.echo v.like (input := shown v.frame v.mark v.feeling)
    (source := shown v.frame v.mark v.feeling) (fun _ _ => Iff.rfl)
  have copy := v.imitation.2.2.1
  cases b
  · exact denyPain feel (same.2.1.mpr (copy.2.1.mp feel))
  exact denyJoy feel (same.1.mpr (copy.1.mp feel))

/-- III.48 applied to two explanations of the same response.
The original attribution can come from any reading of these signs.
The replacement is derived from the tested contributors to them. -/
theorem redirect (r : Reading v) (now : v.start = v.date) (b : Bool) :
    Reading.image v v.spectator ∧
    (¬ ∃ t, (byMark v).reply.attachment v.spectator b t) ∧
    ∀ t, (byMark v).reply.attachment v.feeling b t ↔ r.reply.feeling b t := by
  refine ⟨(images v).1,replaced r.reply (byMark v).reply _ _ (distinct v).symm b
    (fun _ => Iff.rfl) (fun _ _ => credits v now) ?_⟩
  intro t feel p here z named
  have sign : reacts b v.response := by cases b <;> exact feel
  exact only v sign ⟨p,here,named⟩

end III.ChangeOfFocus

namespace V.ChangeOfFocus

open III III.PowerVariation III.HelpfulImage III.RecalledAffect III.AccidentalAffect
  III.JointAttachment III.ResemblingAffect II.BodilyDispositions

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    (d : Trials o Nat) {r : CausalAccount f} {gain loss : X → Prop}
    {marks : X → X → K → Prop} {excludes : X → X → Prop}
    {base bare solo t n : Nat} {a : Topic X} {y e b : X}

/-- Two parts of one encounter in III.17. The joy credits the cue
through recall. The loss credits the contact by obstruction. A
thought is indexed by which change it accompanies. -/
def together (positive negative : Context Unit X X) : Context Bool (Bool × X) X where
  joy t := t = true ∧ positive.joy ()
  sadness t := t = false ∧ negative.sadness ()
  withIdea t p := p.1 = t ∧
    (if t then positive.withIdea () p.2 else negative.withIdea () p.2)
  presents p z := if p.1 then positive.presents p.2 z else negative.presents p.2 z

def encounter (r : CausalAccount f) (gain loss : X → Prop) (base n : Nat) (good bad : X) :=
  together (context d r gain base n good (fun _ => True))
    (obstructionCredit d r loss base n bad)

/-- Attend to the ideas of the bodily events registered on the
selected panel. The test makes no reference to the name of a cause. -/
def attend (n : Nat) (panel : X → Prop) (part : Bool) (p : Bool × X) :=
  p.1 = part ∧ ∃ z, panel z ∧ d.event n o.subject z ∧ p.2 = i.idea z

def chosen (part : Bool) := part = true

/-- Every thought in this focus is perceived, and none can be a
new description of the original cue as cause of the learned joy.
The reason is the exclusion of the cue from every production rule
for an exercise on the gain panel in the controls of III.15. -/
theorem other (h : Ground f) (reg : d.Registered r o.subject)
    (inc : Incidental d r gain marks excludes base bare solo t n y e a)
    {part : Bool} {p : Bool × X} (pick : chosen part) (joined : attend d n gain part p) :
    (d.during n).sees p.2 ∧
    ¬ (encounter d r gain loss base n a.effect b).presents p y := by
  obtain ⟨eq,z,check,event,same⟩ := joined
  refine ⟨same.symm ▸ d.represented h reg n z event,?_⟩
  have pos : p.1 = true := eq.trans pick
  simp only [encounter,together,pos,ite_true,context]
  rintro ⟨u,id,⟨_,_,req,law,_,key,_⟩,_⟩
  have equal : z = u := by simpa only [i.faithful] using congrArg i.object (same.symm.trans id)
  exact inc.controls.indirect u (equal ▸ check) req law key

/-- Filter the ideas associated with the gain by their objects.
No judgment about the cue occurs in this operation. -/
def focus (c : Context Bool (Bool × X) X) (n : Nat) (panel : X → Prop) :
    Context Bool (Bool × X) X :=
  { c with withIdea := fun part p =>
      c.withIdea part p ∧ (chosen part → attend d n panel part p) }

/-- Realize V.2 for the cause in question. The filter can also
drop unrelated thoughts, so the contexts need not be identical. -/
theorem realization {c : Context Bool (Bool × X) X}
    (separate : ∀ part p, chosen part → attend d n gain part p → ¬ c.presents p y) :
    let narrowed := focus d c n gain
    (∀ part, narrowed.love y part ↔ c.love y part ∧ ¬ chosen part) ∧
    (∀ part, narrowed.hate y part ↔ c.hate y part ∧ ¬ chosen part) ∧
    ¬ narrowed.fluctuation y chosen := by
  intro narrowed
  let edited := c.rejoin y chosen (attend d n gain)
  have same (part) : narrowed.cause y part ↔ edited.cause y part := by
    rw [Context.remaining]
    constructor
    · rintro ⟨p,⟨before,keep⟩,credit⟩
      exact .inl ⟨⟨p,before,credit⟩,fun pick => separate part p pick (keep pick) credit⟩
    rintro (⟨⟨p,old,credit⟩,skip⟩|⟨pick,p,on,credit⟩)
    · exact ⟨p,⟨old,fun sel => (skip sel).elim⟩,credit⟩
    exact (separate part p pick on credit).elim
  obtain ⟨love,hate,none⟩ := V.p2 c y chosen (attend d n gain) separate
  have up (part) : narrowed.love y part ↔ edited.love y part := and_congr_right fun _ => same part
  have down (part) : narrowed.hate y part ↔ edited.hate y part := and_congr_right fun _ => same part
  refine ⟨fun p => (up p).trans (love p),fun p => (down p).trans (hate p),?_⟩
  rintro ⟨p,q,yes,no,hit⟩
  exact none ⟨p,q,(up _).mp yes,(down _).mp no,hit⟩

/-- V.2 on the simultaneous changes of III.17. Focusing on the
gain leaves the ordinary hurt untouched. Widening attention to
include the original contact brings the conflict back. -/
theorem separate (h : Ground f) (reg : d.Registered r o.subject)
    (probe : TrialsOfPower (atTime d n) r gain)
    (inc : Incidental d r gain marks excludes base bare solo t n y e a)
    (joy : a.helps = true) (pain : Hurt d r loss base n y b)
    (cost : obstructs r o.subject e b) :
    let c := encounter d r gain loss base n a.effect b
    let focused := focus d c n gain
    let wider := focus d c n (fun z => gain z ∨ z = e)
    c.fluctuation y chosen ∧
    (d.during n).sees (i.idea a.effect) ∧
    focused.withIdea true (true,i.idea a.effect) ∧
    (d.during n).sees (i.idea e) ∧ ¬ focused.withIdea true (true,i.idea e) ∧
    focused.joy true ∧ ¬ focused.love y true ∧ focused.hate y false ∧
    ¬ focused.fluctuation y chosen ∧ wider.fluctuation y chosen := by
  intro c focused wider
  have love := (incidentalAttachment d h reg inc.controls.off inc).1
  rw [joy] at love
  have hate := ordinaryHate d h reg inc.controls.off inc.cause cost pain
  have up : c.love y true :=
    ⟨⟨rfl,love.1⟩,(true,i.idea e),⟨rfl,d.represented h reg _ _ inc.cause.1⟩,
      e,rfl,inc.cause,inc.controls.off,inc.path,trivial⟩
  have down : c.hate y false :=
    ⟨⟨rfl,hate.1⟩,(false,i.idea e),⟨rfl,d.represented h reg _ _ inc.cause.1⟩,
      e,rfl,inc.cause,inc.controls.off,cost⟩
  have gainAt := inc.change.2.1
  rw [joy] at gainAt
  have exercised : PowerVariation.bodily (atTime d n) r gain a.effect := gainAt.1
  obtain ⟨_,event⟩ := probe.observed _ exercised
  have cut := realization d (c := c) (y := y) (n := n) (gain := gain)
    (fun _ _ pick joined => (other d h reg inc (loss := loss) (b := b) pick joined).2)
  have outside : ¬ chosen false := Bool.false_ne_true
  have kept : wider.hate y false := by
    obtain ⟨sad,p,ac,ref⟩ := down
    exact ⟨sad,p,⟨ac,fun pick => (outside pick).elim⟩,ref⟩
  refine ⟨⟨true,false,up,down,.inl rfl⟩,d.represented h reg _ _ event,
    ⟨⟨rfl,d.represented h reg _ _ event⟩,fun _ => ⟨rfl,_,exercised.1,event,rfl⟩⟩,
    d.represented h reg _ _ inc.cause.1,?_,up.1,
    fun yes => ((cut.1 _).mp yes).2 rfl,(cut.2.1 _).mpr ⟨down,outside⟩,
    cut.2.2,true,false,?_,kept,.inl rfl⟩
  · intro keep
    exact (other d h reg inc (loss := loss) (b := b) (part := true) rfl (keep.2 rfl)).2
      ⟨e,rfl,inc.cause,inc.controls.off,inc.path,trivial⟩
  exact ⟨up.1,(true,i.idea e),⟨⟨rfl,d.represented h reg _ _ inc.cause.1⟩,
      fun _ => ⟨rfl,e,.inr rfl,inc.cause.1,rfl⟩⟩,
    e,rfl,inc.cause,inc.controls.off,inc.path,trivial⟩

end V.ChangeOfFocus

end Ethica.Proofs
