import Ethica.Proofs.FavouredBelief
import Ethica.Proofs.SoughtRelief

namespace Ethica.Proofs.III

open I II PartII PowerVariation HelpfulImage AwareEffort PursuingImages
  RecallRelief FavouredBelief

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {r : CausalAccount f} {d : Trials o Nat} {panel : X → Prop} {a x : X} {up : Bool}

namespace PromotingAction

/-- A forecast of means. An operation u can supply or remove a
condition. The same background is kept for its two settings.
The rules concern the anticipated result and need not be rules
of the actual causal account. -/
structure Plan (X : Type) where
  operations : X → Prop
  key : X → X
  background : X → X → Prop
  rule : X → (X → Prop) → Prop

namespace Plan

variable (p : Plan X) (target u : X)

def enough (req : X → Prop) :=
  ∀ v, req v → v ≠ p.key u → p.background u v

open Classical in
def forecast (on : Bool) :=
  ∃ req, p.rule target req ∧ ∀ v, req v →
    if v = p.key u then on = true else p.background u v

/-- Ask whether the actual setting makes the intended difference
relative to reversing it. The negative case attempts removal. -/
def turns (target : X) (up : Bool) (u : X) :=
  if up then p.forecast target u true ∧ ¬ p.forecast target u false
  else ¬ p.forecast target u false ∧ p.forecast target u true

def pivotal :=
  (∃ req, p.rule target req ∧ p.enough u req) ∧
  ∀ req, p.rule target req → p.enough u req → req (p.key u)

/-- At least one rule must be otherwise ready, and all the
otherwise ready rules must require the controlled condition. -/
theorem turnsIff (up) : p.turns target up u ↔ p.pivotal target u := by
  have yes : p.forecast target u true ↔ ∃ req, p.rule target req ∧ p.enough u req := by
    refine exists_congr fun req => and_congr_right fun _ => ⟨?_,?_⟩
    · intro all v mem diff
      simpa only [ite_eq_right diff] using all v mem
    intro all v mem
    split
    · rfl
    exact all _ mem (by assumption)
  have no : ¬ p.forecast target u false ↔
      ∀ req, p.rule target req → p.enough u req → req (p.key u) := by
    constructor
    · intro off req law rest
      apply Classical.byContradiction
      intro none
      refine off ⟨req,law,?_⟩
      intro v mem
      have ne : v ≠ p.key u := fun eq => none (eq ▸ mem)
      rw [ite_eq_right ne]
      exact rest _ mem ne
    rintro all ⟨req,law,use⟩
    have complete : p.enough u req := by
      intro v mem ne
      simpa only [ite_eq_right ne] using use v mem
    simpa using use _ (all _ law complete)
  cases up <;> simp only [turns,pivotal,Bool.false_eq_true,ite_false,ite_true,yes,no,and_comm]

end Plan

variable (c : Occasion d r panel x a up) (plan : Plan X)

/-- The first partner on an exercised route. This is extracted
from the attempts to keep the marks present or to recall a
contrary object. It need not be the thing sought. -/
def issued (y : X) (k : c.K) :=
  route c.q c.out (i.idea o.subject) y k ∧
  exercise c.q c.t c.m c.out (i.idea o.subject) y k (d.date c.date) 0

theorem issues (aim : c.aim) : ∃ y k, issued c y k := by
  cases up
  · obtain ⟨_,_,⟨y,k,_,via,act,_⟩,_⟩ := aim
    exact ⟨y,k,via,act⟩
  obtain ⟨mark,was⟩ := c.depicted.2.2.2.2.2.2.1
  obtain ⟨_,_,_,y,k,via,_,_,act⟩ :=
    (show pursuit d c.q c.t c.m c.out (ImaginedAffection.signature i) c.e c.date from aim) mark was
  exact ⟨y,k,via,act⟩

def high := if up then c.date else c.base
def low := if up then c.base else c.date

/-- Additional physical premises. The actual choice of a route,
the presence of its recipient and its positive or negative answer
are left to the argument. Only the possible operations require
analysis and registration. -/
structure Motor : Prop where
  outputs : ∀ y k, route c.q c.out (i.idea o.subject) y k →
    ∃ u, plan.operations u ∧ y = i.idea u ∧
      Path (IdeaOrder f i) (i.idea o.subject) y
  dated : ∀ u, plan.operations u → c.q.present (i.idea u) (d.date c.date) 0 →
    f.holds (d.date c.date) (i.idea u)
  fidelity : ∀ u, plan.operations u → f.holds (d.date c.date) (i.idea u) →
    f.holds (d.date c.date) u
  analysis : FiniteAnalysis f plan.operations
  seen : ∀ u, plan.operations u → Path f.cause o.subject u →
    f.holds (d.date c.date) u → d.event c.date o.subject u
  need : requiresBody r o.subject panel
  before : TrialsOfPower (atTime d (low c)) r panel
  after : TrialsOfPower (atTime d (high c)) r panel
  isolate : ∀ u, plan.operations u →
    apart r (d.date (high c)) (d.date (low c)) u a ∧
    apart r (d.date (high c)) (d.date (low c)) (i.idea u) (i.idea a)

structure Ready extends Motor c plan where
  forecast : ∀ u, plan.operations u → plan.pivotal x u

/-- A bodily operation actually begun. Even in the negative
case the body is an *active* input to the operation. Its use
towards the further response a distinguishes the two settings. -/
def Starts (u : X) :=
  plan.operations u ∧ (∃ k, issued c (i.idea u) k) ∧
  First (d.during c.date).toActivity (i.idea o.subject) ∧
  Path f.cause o.subject u ∧ d.event c.date o.subject u ∧
  (d.during c.date).sees (i.idea u) ∧
  IdeaEvents.input r (d.date c.date) o.subject u ∧
  (r.exerts (d.date c.date) u a ↔ up = true) ∧
  (r.exerts (d.date c.date) (i.idea u) (i.idea a) ↔ up = true)

def Begins := ∃ u, Starts c plan u ∧ plan.turns x up u

theorem meansIff : Begins c plan ↔ ∃ u, Starts c plan u ∧ plan.pivotal x u := by
  simp only [Begins,Plan.turnsIff]

theorem settings (h : Ground f) (feel : c.feels) (motor : Motor c plan)
    (u : X) (op : plan.operations u) :
    (r.exerts (d.date c.date) u a ↔ up = true) ∧
    (r.exerts (d.date c.date) (i.idea u) (i.idea a) ↔ up = true) := by
  have gain : new (thinking (atTime d (low c)) r panel)
      (thinking (atTime d (high c)) r panel) (i.idea a) := by
    cases up <;> exact feel
  obtain ⟨b,live,same⟩ := (correspondence h motor.need motor.after _).mp gain.1
  have eq : b = a := by simpa only [i.faithful] using congrArg i.object same
  subst b
  have physical : new (bodily (atTime d (low c)) r panel)
      (bodily (atTime d (high c)) r panel) a :=
    ⟨live,fun yes => gain.2 ((correspondence h motor.need motor.before _).mpr ⟨a,yes,rfl⟩)⟩
  have here : f.holds (d.date (high c)) a := by
    obtain ⟨_,_,hit⟩ := physical.1
    exact occurs hit
  have gone : ¬ f.holds (d.date (low c)) a :=
    fun yes => physical.2 ⟨live.1,(),member motor.need live.1 yes⟩
  obtain ⟨_,mental⟩ := gain.1.2
  have one := isolate here gone (motor.isolate u op).1
  have two := isolate (occurs mental) (mt (d.fidelity (low c) a) gone) (motor.isolate u op).2
  obtain ⟨_,_,mem,acts⟩ := one.1
  obtain ⟨_,_,mem',acts'⟩ := two.1
  have body := acts _ mem
  have idea := acts' _ mem'
  cases up
  · exact ⟨iff_of_false one.2.1 Bool.false_ne_true,iff_of_false two.2.1 Bool.false_ne_true⟩
  exact ⟨iff_of_true body rfl,iff_of_true idea rfl⟩

theorem movement (h : Ground f) (reg : d.Registered r o.subject) (feel : c.feels)
    (motor : Motor c plan) : c.aim ∧ ∃ u, Starts c plan u := by
  have effort := c.personal h reg feel
  obtain ⟨y,k,via,act⟩ := issues c effort
  obtain ⟨u,op,rfl,depends⟩ := motor.outputs y k via
  have real := motor.fidelity u op (motor.dated u op act.2.1)
  have path := (II.byAnalysis h.cognition i motor.analysis o.subject u op).mpr depends
  have ev := motor.seen u op path real
  let atDate := d.during c.date
  obtain ⟨_,first,_,rfl,_⟩ := II.focused h atDate.toActivity atDate.a3 atDate.focus atDate.absent
  exact ⟨effort,u,op,⟨k,via,act⟩,first,path,ev,d.represented h reg _ _ ev,
    (reg.laws c.date).active _ _ o.includes ev,settings c plan h feel motor u op⟩

end PromotingAction
open PromotingAction

/-- III.28. Positive and negative settings lead to bodily attempts
to realize and remove, respectively. A means is tested in the
agent's forecast. Success in the actual world is not required. -/
theorem p28 (c : Occasion d r panel x a up) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject) (feel : c.feels)
    (support : Ready c plan) : c.aim ∧ Begins c plan := by
  obtain ⟨aim,u,started⟩ := movement c plan h reg feel support.toMotor
  exact ⟨aim,u,started,(plan.turnsIff _ _ up).mpr (support.forecast u started.1)⟩

namespace PromotingAction

/-- The gain needed to use the first half of III.28 for a remedy
can be read from the strict joy tested by III.20. One question
makes it possible to identify the exercise. -/
theorem reliefGain {b n : Nat}
    (only : ∀ u, panel u → u = a)
    (relief : (SoughtRelief.feeling d (atTime d b) r panel n).joy ()) :
    new (thinking (atTime d b) r panel) (thinking (atTime d n) r panel) (i.idea a) := by
  obtain ⟨v,gain⟩ := SupportForImages.witness relief
  obtain ⟨u,mem,eq⟩ := gain.1.1
  rw [only u mem] at eq
  exact eq.symm ▸ gain

/-- The second route in the demonstration. If relief actually
accompanies an incompatible state and the observer has means
to produce that state, promote it. The forecast rules are for
the remedy. Inferring absence in the actual world still requires
success. Exclusion alone cannot supply the relief premise. -/
theorem promoteRelief {y : X} (remedy : Occasion d r panel y a true) (plan : Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (incompatible : ∀ v, f.holds v y → ¬ f.holds v x)
    (only : ∀ u, panel u → u = a)
    (relief : (SoughtRelief.feeling d (atTime d remedy.base) r panel remedy.date).joy ())
    (support : Ready remedy plan) :
    remedy.aim ∧ ∃ u, Starts remedy plan u ∧ plan.turns y true u ∧
      ∀ v, f.holds v y → ¬ f.holds v x := by
  obtain ⟨aim,u,act,purpose⟩ := III.p28 remedy plan h reg
    (reliefGain only relief) support
  exact ⟨aim,u,act,purpose,incompatible⟩

end PromotingAction
end Ethica.Proofs.III
