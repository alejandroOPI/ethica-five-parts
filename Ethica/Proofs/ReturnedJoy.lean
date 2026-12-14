import Ethica.Proofs.RequitedLove
import Ethica.Proofs.Esteem

namespace Ethica.Proofs.III

open I II PartII PartIII Affect FellowFeeling ApprovalEffort FavouredBelief SelfAppraisal
open PromotingAction PowerVariation RequitedLove HelpfulImage

variable {X A W O F G : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X}

namespace ReturnedJoy

/-- An observation later than the remembered deed. Identify the
two people across the forecast and observation. The signs and
their power to elicit movements can differ from the forecast. -/
structure Report (G : Type) (u : Audience F x) where
  heard : Audience G x
  people : u.Y → heard.Y
  self : people u.observer.subject = heard.observer.subject
  beloved : people u.spectator = heard.spectator
  deed : heard.Y
  date : Nat
  registered : heard.trials.event date heard.observer.subject deed
  prior : date < heard.start
  view : Form.Display heard.observer
  dates : IdeaEvents.agrees heard.ideas heard.observer.subject
  back : heard.State → heard.State
  past : back (heard.trials.date heard.date) = heard.trials.date date
  retain : ∀ v, view.atLevel 1 (heard.trials.date heard.date) = view.atLevel 1 v →
    view.atLevel 1 (back (heard.trials.date heard.date)) = view.atLevel 1 (back v)
  code : heard.Y → X
  onto : Function.Surjective code

namespace Report

variable {u : Audience F x} (s : Report G u) (plan : PromotingAction.Plan X) (v : X)

def mine := owns s.heard.account s.view s.back (s.heard.trials.date s.heard.date) s.deed

/-- Interpret the report using the forecast's explanations of
the performance. In this reading the same requirements explain
each of the signs now attributed to that performance. -/
def explanation : Story s.heard.Y G :=
  fun k row => ∃ req, RequitedLove.story s.heard plan k req ∧
    row = fun y => req (s.code y)

def circumstances := fun y => RequitedLove.scene plan v true (s.code y)
def without := predicts (s.explanation plan) (omitAct (s.circumstances plan v) s.deed)
def pleased := credits seeks s.mine s.heard.response s.heard.own (s.without plan v)

/- Self-regarding joy in the demonstration. Further belief
that the deed is praised is left open. -/
open Classical in
noncomputable def glory := if s.pleased plan v then s.heard.response.joy else 0

def returned (name : X → Option u.Y) :=
  (reply s.heard plan v (fun k => (name k).map s.people)).love s.heard.observer.subject true

theorem credit (turn : plan.turns x true v) (key : s.code s.deed = plan.key v) :
    s.mine ∧ (s.pleased plan v ↔ seeks s.heard.depicted) := by
  let h := s.heard
  have fits (k) (_ : h.pictured.tests k) :
      predicts (s.explanation plan) (s.circumstances plan v) k ↔ shown h.frame h.mark h.feeling k := by
    constructor
    · rintro ⟨_,⟨_,law,_⟩,_⟩
      exact law.1
    intro sign
    obtain ⟨req,law,all⟩ := (show plan.forecast x v true from turn.1)
    exact ⟨_,⟨req,⟨sign,law⟩,rfl⟩,fun y => all (s.code y)⟩
  have depends (k) (_ : h.pictured.tests k) (_ : shown h.frame h.mark h.feeling k)
      (row) (law : s.explanation plan k row)
      (all : ∀ y, row y → s.circumstances plan v y) : row s.deed := by
    obtain ⟨req,rule,rfl⟩ := law
    have other : plan.enough v req := by
      intro w mem ne
      obtain ⟨y,rfl⟩ := s.onto w
      simpa only [circumstances,RequitedLove.scene,ite_eq_right ne] using all y mem
    exact key.symm ▸ ((plan.turnsIff _ _ _).mp turn).2 req rule.2 other
  obtain ⟨own,_,up,_⟩ := III.p30 h.ground h.registered s.registered s.prior h.other
    h.hit (.inl ⟨rfl,h.recognition⟩) h.later h.clear h.unopposed
    (fun lt => ⟨h.cover lt,h.cover lt⟩) h.detect
    h.bodies h.pictured h.like h.safe h.neutral s.view s.dates s.back s.past s.retain
    (s.explanation plan) (s.circumstances plan v) fits depends
  exact ⟨own,up⟩

theorem shared (turn : plan.turns x true v) (key : s.code s.deed = plan.key v)
    (name : X → Option u.Y) (signed : name (plan.key v) = some u.observer.subject)
    (happy : seeks s.heard.depicted) : s.returned plan v name ∧ s.pleased plan v := by
  refine ⟨(creditIff _ _ _ happy turn _ _).mpr ⟨plan.key v,?_,((plan.turnsIff _ _ _).mp turn).2⟩,
    (s.credit plan v turn key).2.mpr happy⟩
  rw [signed,Option.map_some,s.self]

def start := s.heard.pictured.body.number (fun _ => False)
def finish := s.heard.pictured.body.number (shown s.heard.frame s.heard.mark s.heard.feeling)

theorem amounts :
    s.heard.depicted.joy = s.heard.pictured.body.a.mental s.finish -
      s.heard.pictured.body.a.mental s.start ∧
    s.heard.response.joy = s.heard.own.body.a.mental s.finish -
      s.heard.own.body.a.mental s.start := by
  let h := s.heard
  obtain ⟨_,same,_⟩ := h.imitation
  have pair := h.own.body.sameNumber _ (h.own.similar _ h.like)
  have last : s.heard.own.body.number s.heard.signs = s.finish :=
    (h.own.limited same).trans (pair _)
  have first : s.heard.own.body.number (fun _ => False) = s.start := pair _
  simp only [Audience.depicted,Audience.response,Disposition.change,Disposition.level,
    last,first]
  exact ⟨rfl,trivial⟩

variable (t : Report G u)

def comparable := s.start = t.start ∧
  s.heard.pictured.body.a.mental = t.heard.pictured.body.a.mental ∧
  s.heard.own.body.a.mental = t.heard.own.body.a.mental

/-- Each person may have their own nonlinear scale. Common
starting capacities allow a comparison by endpoints. -/
theorem order (matched : s.comparable t) (happy : seeks s.heard.depicted) :
    (s.heard.depicted.joy < t.heard.depicted.joy ↔ s.finish < t.finish) ∧
    (s.heard.response.joy < t.heard.response.joy ↔ s.finish < t.finish) := by
  have rise : s.start < s.finish := (s.heard.pictured.body.direction _).1.mp happy
  obtain ⟨base,other,own⟩ := matched
  rw [s.amounts.1,t.amounts.1,s.amounts.2,t.amounts.2,← base,← own,← other]
  have left := s.heard.pictured.body.a.mindScale _ _ rise
  have right := s.heard.own.body.a.mindScale _ _ rise
  have external := scaleComparison s.heard.pictured.body.a.mindScale s.finish t.finish
  have internal := scaleComparison s.heard.own.body.a.mindScale s.finish t.finish
  omega

/-- A physical test of the comparative step. Calibrate the two
endpoints to counts of the giver's possible bodily exercises.
III.11 then decides strictness on the corresponding thoughts. -/
theorem exercise {S T : Type} {first : Trials o S} {last : Trials o T}
    (matched : s.comparable t) (happy : seeks s.heard.depicted)
    (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower first r panel) (after : TrialsOfPower last r panel)
    (up : control first last r panel z) (down : control last first r panel z)
    (low : Capacity (bodily first r panel) s.finish)
    (high : Capacity (bodily last r panel) t.finish) :
    (s.heard.depicted.joy < t.heard.depicted.joy ↔
      moreWays (thinking first r panel) (thinking last r panel)) ∧
    (s.heard.response.joy < t.heard.response.joy ↔
      moreWays (thinking first r panel) (thinking last r panel)) := by
  have body : s.finish < t.finish ↔ moreWays (bodily first r panel) (bodily last r panel) := by
    constructor
    · exact fun lt => ⟨_,high.1,fun yes => Nat.not_le_of_gt lt (low.2 _ yes)⟩
    rintro ⟨k,yes,no⟩
    exact Nat.lt_of_not_ge fun le => no ((fitsIffCount low _).mpr (Nat.le_trans (high.2 _ yes) le))
  have test := body.trans (III.p11 h need before after up down).1
  exact ⟨(s.order t matched happy).1.trans test,(s.order t matched happy).2.trans test⟩

end Report
end ReturnedJoy


open ReturnedJoy

/-- III.34. Use the condition controlled by the attempt of III.33
to test the two imagined returns. The later reports need not agree
with the forecast in magnitude. Both interpret the registered deed
as supplying that condition and keep the explanations of the
performance fixed. The optional exercise test uses III.11. -/
theorem p34 (u : Audience F x) (b : RequitedLove.Bond u)
    (c : Occasion d r panel x a true) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (love : b.loves) (play : b.Replayable)
    (regard : seeks u.depicted) {site : u.own.body.a.Entity}
    (only : ApprovalEffort.isolated u.own u.signs site)
    (base : r.exerts (d.date c.base) z (i.idea a) ↔ u.own.body.available (fun _ => False) site)
    (link : r.exerts (d.date c.date) z (i.idea a) ↔
      b.attends ∧ u.own.body.available u.signs site)
    (check : panel a) (path : ApprovalEffort.ready d r a z c.date)
    (closed : ¬ bypass d r a z c.base) (support : PromotingAction.Ready c plan)
    (label : X → X → Option u.Y)
    (signed : ∀ v, plan.operations v → label v (plan.key v) = some (b.names b.viewer.subject))
    (s t : ReturnedJoy.Report G u)
    (described : ∀ v, plan.operations v → s.code s.deed = plan.key v ∧ t.code t.deed = plan.key v)
    (first : seeks s.heard.depicted) (second : seeks t.heard.depicted)
    (matched : s.comparable t) :
    b.attends ∧ ∃ v, Starts c plan v ∧ plan.turns x true v ∧
      (reply u plan v (label v)).love u.observer.subject true ∧
      ¬ (reply u plan v (label v)).love u.observer.subject false ∧
      s.returned plan v (label v) ∧ t.returned plan v (label v) ∧
      s.pleased plan v ∧ t.pleased plan v ∧
      (s.heard.depicted.joy < t.heard.depicted.joy ↔ s.glory plan v < t.glory plan v) ∧
      ∀ l n, TrialsOfPower (atTime d l) r panel → TrialsOfPower (atTime d n) r panel →
      control (atTime d l) (atTime d n) r panel v → control (atTime d n) (atTime d l) r panel v →
      Capacity (bodily (atTime d l) r panel) s.finish →
      Capacity (bodily (atTime d n) r panel) t.finish →
      (s.glory plan v < t.glory plan v ↔
        moreWays (thinking (atTime d l) r panel) (thinking (atTime d n) r panel)) := by
  obtain ⟨_,focus,_,_,v,start,turn,yes,no⟩ := III.p33 u b c plan h reg love play
    regard only base link check path closed support label signed
  obtain ⟨left,right⟩ := described v start.1
  have stamp := (signed v start.1).trans (congrArg some b.lover)
  obtain ⟨one,early⟩ := s.shared plan v turn left _ stamp first
  obtain ⟨two,later⟩ := t.shared plan v turn right _ stamp second
  refine ⟨focus,v,start,turn,yes,no,one,two,early,later,?_⟩
  simp only [Report.glory,early,later,ite_true]
  have order := s.order t matched first
  exact ⟨order.1.trans order.2.symm,fun _ _ old now up down low high =>
    (s.exercise t matched first h support.need old now up down low high).2⟩

end Ethica.Proofs.III
