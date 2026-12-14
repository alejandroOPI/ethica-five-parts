import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence PowerVariation HelpfulImage
open RecalledAffect ApprovalEffort

namespace StrengthOfDesire

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}

/-- One subject, one panel of exercises. Each sensor reads a
single contributor to a thought. Its output goes to a partner
whose contribution returns to the subject. -/
structure Circuit (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) where
  K : Type
  Act : Type
  N : Type
  q : Scope f Nat
  t : History f W Act
  m : Mechanism f Act K Prop
  out : Output X K Prop
  p : Production f
  ground : Ground f
  op : Operation p t m
  reg : d.Registered r o.subject
  need : requiresBody r o.subject panel
  members : X → Prop
  nature : X → W → N
  world : World X
  view : Form.Display o
  dates : IdeaEvents.agrees i o.subject
  law : Laws q nature world out (i.idea o.subject) members
  wire : X → K
  source : X → X
  partner : X → X
  via : ∀ e, panel e → route q out (i.idea o.subject) (partner e) (wire e)
  reads : ∀ e, panel e → ∀ w act, q.present (i.idea o.subject) w 0 →
    t.acts w (i.idea o.subject) act →
    (m.test act (wire e) ↔ r.exerts w (i.idea (source e)) (i.idea e))

namespace Circuit

variable (c : Circuit d r panel) {b : Bool} {n base l : Nat}
  {a : X}

structure Trial (n : Nat) : Prop where
  power : TrialsOfPower (atTime d n) r panel
  event : ∃ z, d.event n o.subject z
  within : ∀ v, c.view.atLevel 1 (d.date n) = c.view.atLevel 1 v →
    f.holds v (i.idea o.subject) → c.q.present (i.idea o.subject) v 0
  readable : ∀ a, panel a → ∀ v, c.view.atLevel 1 (d.date n) = c.view.atLevel 1 v →
    (r.exerts (d.date n) (i.idea (c.source a)) (i.idea a) ↔
      r.exerts v (i.idea (c.source a)) (i.idea a))
  standBy : ∀ a, panel a → ready d r a (i.idea (c.source a)) n
  sole : ∀ a, panel a → ¬ bypass d r a (i.idea (c.source a)) n

abbrev body (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) :=
  bodily (atTime d n) r panel
abbrev mind (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) :=
  thinking (atTime d n) r panel

/-- Conscious responses, including negative requests. An unchanged
affirmative response will not count as acquired desire. -/
def known (n : Nat) (a : X) (answer : Bool) :=
  Knows (fun w v => c.view.atLevel 1 w = c.view.atLevel 1 v)
    (fun v => indefinite c.q c.nature c.t c.m c.out (i.idea o.subject) (c.partner a)
      (c.wire a) v ∧ striving c.q c.t c.m c.out (i.idea o.subject) v (c.partner a)
      (c.wire a) (answer = true)) (d.date n)

theorem response (trial : c.Trial n) (check : panel a) (b : Bool) :
    c.known n a b ↔ (body d r panel n a ↔ b = true) := by
  let active := fun v => r.exerts v (i.idea (c.source a)) (i.idea a)
  have test : active (d.date n) ↔ mind d r panel n (i.idea a) := by
    constructor
    · intro works
      obtain ⟨req,law,own,_,rest⟩ := trial.standBy a check
      refine ⟨⟨a,check,rfl⟩,(),req,law,own,?_⟩
      intro z hit
      by_cases eq : z = i.idea (c.source a)
      · exact eq.symm ▸ works
      exact rest z hit eq
    rintro ⟨_,_,req,law,own,acts⟩
    exact acts _ (Classical.byContradiction fun no =>
      trial.sole a check ⟨req,law,own,no,acts⟩)
  have aligned : active (d.date n) ↔ body d r panel n a := by
    rw [test,mind,correspondence c.ground c.need trial.power]
    constructor
    · rintro ⟨z,here,eq⟩
      have same : z = a := by simpa only [i.faithful] using congrArg i.object eq
      exact same ▸ here
    exact fun here => ⟨a,here,rfl⟩
  constructor
  · intro knows
    obtain ⟨works,_,rfl,_,_,act,law,eq⟩ := knows _ rfl
    exact aligned.symm.trans ((c.reads a check _ act works.1.1 law).symm.trans eq.to_iff)
  intro value
  obtain ⟨z,hit⟩ := trial.event
  obtain ⟨_,_,_,all⟩ := SupportForImages.awareness c.ground c.op c.reg hit c.view c.dates
    c.law trial.within
  intro v same
  have here := (all v same).1.1
  have exercise := onRoute c.ground c.op c.law.returning (c.via a check) here
  obtain ⟨_,_,act,law,_,_,emit⟩ := exercise.1
  have eq := (c.reads a check v act here law).trans
    ((trial.readable a check v same).symm.trans (aligned.trans value))
  exact ⟨exercise,(propext eq) ▸ emit⟩

/-- A treatment of one change. A fresh affirmative answer calls
for maintaining the condition. A fresh negative answer calls for
its restoration. Test whether setting the proposed control would
actually make the difference in the forecast. -/
def calls (base n : Nat) (b : Bool) (a : X) :=
  c.known base a (!b) ∧ c.known n a b

theorem callsIff (before : c.Trial base) (now : c.Trial n) (check : panel a) :
    c.calls base n b a ↔ shift b (body d r panel base) (body d r panel n) a := by
  rw [calls,c.response before check,c.response now check]
  cases b <;> simp [shift,new,and_comm]

structure Means where
  move : c.K → X
  plan : PromotingAction.Plan X

variable (m : c.Means)

def useful (a : X) :=
  let u := m.move (c.wire a)
  m.plan.operations u ∧ m.plan.pivotal a u

def wants (base n : Nat) (b : Bool) (u : X) :=
  ∃ a, panel a ∧ m.move (c.wire a) = u ∧ c.calls base n b a ∧ m.plan.operations u ∧
    m.plan.forecast a u true ∧ ¬ m.plan.forecast a u false

theorem wantsIff (before : c.Trial base) (now : c.Trial n) (u : X) :
    c.wants m base n b u ↔ ∃ a, shift b (body d r panel base) (body d r panel n) a ∧
      c.useful m a ∧ m.move (c.wire a) = u := by
  constructor
  · rintro ⟨a,check,rfl,hit,op,turn⟩
    exact ⟨a,(c.callsIff before now check).mp hit,⟨op,(m.plan.turnsIff _ _ true).mp turn⟩,rfl⟩
  rintro ⟨a,hit,⟨op,key⟩,rfl⟩
  have check : panel a := by cases b <;> exact hit.1.1
  exact ⟨a,check,rfl,(c.callsIff before now check).mpr hit,op,(m.plan.turnsIff _ _ true).mpr key⟩

/-- For like changes with a common origin, measure affect by the
difference on a fixed strictly increasing scale of mental power.
The endpoints must be nested in the appropriate direction. -/
def extendsPower (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (b : Bool) (l n : Nat) :=
  if b then ∀ a, body d r panel l a → body d r panel n a
  else ∀ a, body d r panel n a → body d r panel l a

def stronger (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (b : Bool) (l n : Nat) :=
  if b then moreWays (mind d r panel l) (mind d r panel n)
  else moreWays (mind d r panel n) (mind d r panel l)

def fresh (base l n : Nat) (b : Bool) :=
  ∃ a, shift b (body d r panel base) (body d r panel n) a ∧
    ¬ shift b (body d r panel base) (body d r panel l) a ∧ c.useful m a ∧
    ∀ z, shift b (body d r panel base) (body d r panel l) z →
      c.useful m z → m.move (c.wire z) ≠ m.move (c.wire a)

theorem steps (first : c.Trial l) (last : c.Trial n)
    (more : stronger d r panel b l n) :
    ∃ a, shift b (body d r panel l) (body d r panel n) a := by
  cases b
  · apply SupportForImages.witness
    change moreWays (mind d r panel n) (mind d r panel l) at more
    simpa only [body,mind,moreWays,thresholds c.ground c.need first.power,
      thresholds c.ground c.need last.power] using more
  apply SupportForImages.witness
  change moreWays (mind d r panel l) (mind d r panel n) at more
  simpa only [body,mind,moreWays,thresholds c.ground c.need first.power,
    thresholds c.ground c.need last.power] using more

theorem keep (keep : extendsPower d r panel b l n)
    (old : shift b (body d r panel base) (body d r panel l) a) :
    shift b (body d r panel base) (body d r panel n) a := by
  cases b
  · exact ⟨old.1,mt (keep a) old.2⟩
  exact ⟨keep a old.1,old.2⟩

/-- A movement need not be the whole person whose power it
expresses. III.5 yields incompatibility on a destruction premise. -/
theorem contrary {y : X} (danger : c.world.canDestroy y a) :
    ¬ Compatible c.world y a :=
  (III.p5 c.ground c.law.dates c.law.live c.law.attack).2 y a danger

end Circuit
end StrengthOfDesire

open StrengthOfDesire StrengthOfDesire.Circuit

/-- III.37. Compare gains or losses from the same origin. A new
conscious demand follows from the larger affected power. It adds
to the number of distinct means precisely when a further exercise
is served by a means not already recruited. -/
theorem p37 {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
    {b : Bool} {base l n p q : Nat}
    (c : Circuit d r panel) (m : c.Means)
    (before : c.Trial base) (first : c.Trial l) (last : c.Trial n)
    (initial : stronger d r panel b base l) (increase : stronger d r panel b l n)
    (direction : extendsPower d r panel b base l) (nested : extendsPower d r panel b l n)
    (small : Capacity (c.wants m base l b) p) (large : Capacity (c.wants m base n b) q) :
    (∃ e, panel e ∧ c.calls base l b e) ∧
    (∃ e, panel e ∧ c.calls base n b e ∧ ¬ c.calls base l b e) ∧
    p ≤ q ∧ (p < q ↔ c.fresh m base l n b) ∧
    ((∀ a, shift b (body d r panel base) (body d r panel n) a → c.useful m a) →
      (∀ a z, panel a → panel z → m.move (c.wire a) = m.move (c.wire z) → a = z) →
      p < q) := by
  obtain ⟨e,old⟩ := c.steps before first initial
  obtain ⟨a,extra⟩ := c.steps first last increase
  have checked : panel e := by cases b <;> exact old.1.1
  have tested : panel a := by cases b <;> exact extra.1.1
  have fresh : shift b (body d r panel base) (body d r panel n) a ∧
      ¬ shift b (body d r panel base) (body d r panel l) a := by
    cases b
    · exact ⟨⟨direction a extra.1,extra.2⟩,fun prev => prev.2 extra.1⟩
    exact ⟨⟨extra.1,mt (direction a) extra.2⟩,fun prev => extra.2 prev.1⟩
  have kept (u) (go : c.wants m base l b u) : c.wants m base n b u := by
    obtain ⟨z,hit,use,rfl⟩ := (c.wantsIff m before first _).mp go
    exact (c.wantsIff m before last _).mpr ⟨z,keep nested hit,use,rfl⟩
  have exactTest : p < q ↔ c.fresh m base l n b := by
    rw [freshMovement small large kept]
    constructor
    · rintro ⟨u,new,none⟩
      obtain ⟨z,hit,good,rfl⟩ := (c.wantsIff m before last _).mp new
      exact ⟨z,hit,fun prev => none ((c.wantsIff m before first _).mpr ⟨z,prev,good,rfl⟩),good,
        fun y thenHit use eq => none ((c.wantsIff m before first _).mpr ⟨y,thenHit,use,eq⟩)⟩
    rintro ⟨z,hit,_,good,other⟩
    refine ⟨_,(c.wantsIff m before last _).mpr ⟨z,hit,good,rfl⟩,?_⟩
    intro prior
    obtain ⟨y,prev,use,eq⟩ := (c.wantsIff m before first _).mp prior
    exact other _ prev use eq
  refine ⟨⟨e,checked,(c.callsIff before first checked).mpr old⟩,
    ⟨a,tested,(c.callsIff before last tested).mpr fresh.1,
      mt (c.callsIff before first tested).mp fresh.2⟩,
    compareEvents small large ⟨id,kept,fun _ _ _ _ eq => eq⟩,exactTest,?_⟩
  intro effective injective
  apply exactTest.mpr
  refine ⟨a,fresh.1,fresh.2,effective _ fresh.1,?_⟩
  intro y prior _ eq
  have member : panel y := by cases b <;> exact prior.1.1
  exact fresh.2 (injective y a member tested eq ▸ prior)

end Ethica.Proofs.III
