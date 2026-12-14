import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.PromotingAction

namespace Ethica.Proofs.IV

open I II III III.FavouredBelief III.PromotingAction III.PowerVariation III.HelpfulImage
open III.AwareEffort III.ActualEssence III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.ImaginedAffection II.NecessityOfReason ConsciousValue

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {x a z : X} {up : Bool} {u v : Nat}
  {q : FavouredBelief.Occasion d r panel x a up} {plan : Plan X}

namespace JudgingDesire

/-- The subject values the change accompanying an image. Keep
the object x, its present carrier and the affected exercise a
distinct. The valuation and the occasion may use different
reference trials with the same available thoughts. -/
structure Appraisal (c : Circuit d r panel) (q : FavouredBelief.Occasion d r panel x a up)
    (u v : Nat) (K : Type) where
  evidence : BodyEvidence o c.p r o.subject K
  lower : c.Trial u
  higher : c.Trial v
  current : c.Trial q.date
  matchLow : mind d r panel u = mind d r panel (low q)
  matchHigh : mind d r panel v = mind d r panel (high q)
  fixed : control (atTime d u) (atTime d v) r panel (c.source a)
  one : ∀ y, panel y → f.cause (c.source a) y → y = a
  extended : ∀ y, panel y → i.aspect y = i.extension
  dates : ∀ y, new (body d r panel u) (body d r panel v) y →
    ReflectiveOrder.CompleteAt (d.during v) y
  detect : up = false → q.start < q.date → DetectsEarlier d o.subject q.date
  carrier : ∀ y, d.event q.date o.subject y → IncludesNature f y x → y = c.source a

/-- At contact the impression itself suffices. On a later gain the
positive clause of III.25 already separates earlier requirements.
Only a later loss needs the additional test. -/
theorem Appraisal.identify (j : JudgingDesire.Appraisal c q u v K) :
    Actual d r o.subject q.date (c.source a) ∧ IncludesNature f (c.source a) x := by
  have detect : q.start < q.date → DetectsEarlier d o.subject q.date := by
    by_cases flag : up = false
    · exact j.detect flag
    · exact fun _ => (q.positive (by grind)).1
  obtain ⟨y,now,origin⟩ := involving d c.ground c.reg q.depicted detect
  have eq := j.carrier y now.event origin
  subst y
  exact ⟨now,origin⟩

/-- Attributing love to an external cause requires more than
identifying what the judgment concerns. Apply II.7 only at the
identified carrier. -/
theorem Appraisal.traced (j : JudgingDesire.Appraisal c q u v K)
    (analysis : FiniteAnalysis f (· = c.source a)) :
    Actual d r o.subject q.date (c.source a) ∧ IncludesNature f (c.source a) x ∧
      PartII.Path f.cause x (c.source a) := by
  obtain ⟨now,origin⟩ := j.identify
  exact ⟨now,recover c.ground i analysis (by simpa only [IdeaOrder,i.faithful] using origin.1)⟩

theorem response (j : JudgingDesire.Appraisal c q u v K) (known : certain c u v) :
    Actual d r o.subject q.date (c.source a) ∧ IncludesNature f (c.source a) x ∧
    reflected c (c.source a) u v a ∧ q.feels := by
  obtain ⟨now,origin⟩ := j.identify
  obtain ⟨_,e,change,ref,_⟩ := IV.p8 c j.evidence j.lower j.higher j.fixed
    j.extended j.dates up |>.mp known
  obtain ⟨p,ok,eq⟩ := change.1.1
  have check : panel e := (show p = e by
    simpa only [i.faithful] using congrArg i.object eq) ▸ ok
  obtain ⟨req,law,acts,_⟩ := ref.2.2.2.2.1.1
  have same := j.one e check (r.produces _ _ law _ acts)
  subst e
  rw [j.matchLow,j.matchHigh] at change
  refine ⟨now,origin,ref,?_⟩
  cases up <;> exact change

/-- A readout of the issuing act, fixed across worlds. The same
carrier supplies the test on the panel and receives the command.
The law specifies neither the act nor its sign. -/
def reports (c : Circuit d r panel) (q : FavouredBelief.Occasion d r panel x a up) (plan : Plan X) :=
  ∀ y, plan.operations y → ∀ k, route q.q q.out (i.idea o.subject) (i.idea y) k →
    y = c.source a ∧
    ∀ w act, q.q.present (i.idea o.subject) w 0 → q.t.acts w (i.idea o.subject) act →
        (q.m.test act k ↔ r.exerts w (i.idea y) (i.idea a))

/-- The same positive or negative contribution is made both on
the alternatives the subject leaves open and under fixed inputs
to this answer. Other answers may change. -/
def command (q : FavouredBelief.Occasion d r panel x a up) (y : X) :=
  ∃ k, issued q (i.idea y) k ∧
    ∀ w, (o.view (i.idea o.subject) (d.date q.date) = o.view (i.idea o.subject) w ∨
      inputs q.t q.m (i.idea o.subject) k (d.date q.date) w) →
      striving q.q q.t q.m q.out (i.idea o.subject) w (i.idea y) k (up = true)

theorem necessary (j : JudgingDesire.Appraisal c q u v K) (check : panel a)
    (law : reports c q plan) (start : Starts q plan z) : command q z := by
  obtain ⟨op,⟨k,issuedNow⟩,_,_,hit,_,_,_,answer⟩ := start
  obtain ⟨same,sensor⟩ := law z op k issuedNow.1
  subst z
  have fixed (w) (eq : o.view (i.idea o.subject) (d.date q.date) =
      o.view (i.idea o.subject) w) :
      OriginOfAction.value q.t q.m (i.idea o.subject) k w = (up = true) := by
    have here := q.within w ((q.view.same _ _ _).mpr eq)
      ((q.dates w).mpr (BodilyKnowledge.byEvent d c.reg o.includes hit w eq))
    obtain ⟨_,_,act,works,_⟩ :=
      (onRoute c.ground q.op q.law.returning issuedNow.1 here).1
    have setting := j.current.readable a check w ((c.view.same _ _ _).mpr eq)
    have eqAct := (sensor w act here works).trans
      (setting.symm.trans answer)
    exact (OriginOfAction.readIff c.ground q.op _ _ _ _).mp ⟨act,works,propext eqAct⟩
  have rule := (necessaryIff c.ground q.op
    (OriginOfAction.expressed q.op (i.idea o.subject) k) (d.date q.date) _).mpr (fixed _ rfl)
  refine ⟨k,issuedNow,fun w agreement =>
    ⟨_,rfl,issuedNow.1.1,issuedNow.1.2 _,?_⟩⟩
  exact (OriginOfAction.readIff c.ground q.op _ _ _ _).mpr
    (agreement.elim (fixed w) (rule w))

end JudgingDesire

open JudgingDesire

/-- IV.19 on the certain comparisons of IV.8. Pursuit or
aversion is directed to the depicted object. The bodily attempt
to bring it about or remove it works through its present carrier,
and its efficacy is evaluated only in the agent's forecast. -/
theorem p19 (j : JudgingDesire.Appraisal c q u v K)
    (known : certain c u v) (ready : Ready q plan) (law : reports c q plan) :
    IncludesNature f (c.source a) x ∧ reflected c (c.source a) u v a ∧ q.aim ∧
    Starts q plan (c.source a) ∧ plan.turns x up (c.source a) ∧ command q (c.source a) := by
  obtain ⟨_,origin,ref,change⟩ := JudgingDesire.response j known
  obtain ⟨aim,y,start,turn⟩ := III.p28 q plan c.ground c.reg change ready
  obtain ⟨k,issue⟩ := start.2.1
  have same := (law y start.1 k issue.1).1
  subst y
  have check : panel a := by
    have key := change
    cases up <;> rw [Occasion.feels,RecalledAffect.shift] at key
    all_goals
      obtain ⟨e,yes,eq⟩ := key.1.1
      exact (show e = a by simpa only [i.faithful] using congrArg i.object eq) ▸ yes
  exact ⟨origin,ref,aim,start,turn,JudgingDesire.necessary j check law start⟩

end Ethica.Proofs.IV
