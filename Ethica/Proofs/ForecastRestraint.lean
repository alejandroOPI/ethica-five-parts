import Ethica.Proofs.RequitedLove
import Ethica.Proofs.DatedAffect
import Ethica.Proofs.StrengthOfDesire
import Ethica.Proofs.PerceptualCounts

namespace Ethica.Proofs.III

open I II PartII PartIII Affect Imagery PowerVariation HelpfulImage RecalledAffect
open FavouredBelief ApprovalEffort PromotingAction RequitedLove StrengthOfDesire
open StrengthOfDesire.Circuit

variable {X F A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {x y a z : X} {b : Bool} {plan : PromotingAction.Plan X} {n k m : Nat}

namespace ForecastRestraint

/-- The recipient enjoys an opportunity y. For help, ask if the
proposed setting gives this joy compared to the opposite setting.
For harm, ask if the setting removes it. Losing the agent's
company and losing the opportunity need not coincide. -/
def affects (u : Audience F y) (plan : PromotingAction.Plan X) (v : X) (b : Bool) :=
  if b then seeks (RequitedLove.reaction u plan v b) ∧ ¬ seeks (RequitedLove.reaction u plan v (!b))
  else ¬ seeks (RequitedLove.reaction u plan v b) ∧ seeks (RequitedLove.reaction u plan v (!b))

theorem affectsIff (u : Audience F y) (regard : seeks u.depicted)
    (plan : PromotingAction.Plan X) (v : X) (b : Bool) :
    affects u plan v b ↔ plan.pivotal y v := by
  rw [← plan.turnsIff _ _ b]
  cases b <;> simp only [affects,PromotingAction.Plan.turns,ite_true,Bool.false_eq_true,
    ite_false,Bool.not_true,Bool.not_false,joyIff u plan v regard]

/-- Use III.28 on the loss attributed to the person. It suffices
that every thought on this panel except the monitored one survives.
Withdrawing leaves open how the recipient will fare. -/
theorem hostile (c : Occasion d r panel x a false) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (hate : (SoughtRelief.feeling d (atTime d c.base) r panel c.date).hate x ())
    (rest : ∀ z, z ≠ i.idea a → mind d r panel c.base z → mind d r panel c.date z)
    (means : Ready c plan) (u : Audience F y) (regard : seeks u.depicted) :
    c.aim ∧ Begins c plan ∧ ∀ v, Starts c plan v →
      (affects u plan v false ↔ plan.pivotal y v) := by
  obtain ⟨e,hit,miss⟩ := SupportForImages.witness hate.1
  have eq : e = i.idea a :=
    Classical.byContradiction fun ne => miss (rest _ ne hit)
  subst e
  obtain ⟨aim,start⟩ := III.p28 c plan h reg ⟨hit,miss⟩ means
  exact ⟨aim,start,fun v _ => affectsIff u regard plan v false⟩

/-- The positive route of III.33. The projected benefit is
already present before considering the recipient's attribution.
An anonymous benefactor can obtain this much as well. -/
theorem help (u : Audience F x) (c : Occasion d r panel x a true)
    (plan : PromotingAction.Plan X) (regard : seeks u.depicted)
    (start : Begins c plan) :
    ∃ v, Starts c plan v ∧ plan.turns x true v ∧ affects u plan v true := by
  obtain ⟨v,op,turn⟩ := start
  exact ⟨v,op,turn,(affectsIff u regard plan v true).mpr ((plan.turnsIff _ _ _).mp turn)⟩

theorem loved (u : Audience F x) (bond : Bond u)
    (c : Occasion d r panel x a true) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (love : bond.loves) (play : bond.Replayable)
    (regard : seeks u.depicted) {site : u.own.body.a.Entity}
    (only : ApprovalEffort.isolated u.own u.signs site)
    (base : r.exerts (d.date c.base) z (i.idea a) ↔ u.own.body.available (fun _ => False) site)
    (link : r.exerts (d.date c.date) z (i.idea a) ↔
      bond.attends ∧ u.own.body.available u.signs site)
    (check : panel a) (path : ApprovalEffort.ready d r a z c.date)
    (closed : ¬ bypass d r a z c.base) (support : PromotingAction.Ready c plan)
    (label : X → X → Option u.Y)
    (signed : ∀ v, plan.operations v → label v (plan.key v) = some (bond.names bond.viewer.subject)) :
    c.aim ∧ ∃ v, Starts c plan v ∧ plan.turns x true v ∧ affects u plan v true := by
  obtain ⟨_,_,_,aim,v,op,turn,_⟩ := III.p33 u bond c plan h reg love play regard only base
    link check path closed support label signed
  exact ⟨aim,help u c plan regard ⟨v,op,turn⟩⟩

/-- Each act has a forecast of the agent's own injury. The
antecedents of injury are represented by sufficient sets. The
relevant signal does not have to identify the actual alternative.
Omission leaves the remaining circumstances unchanged. -/
structure Risk (X : Type) where
  State : Type
  Report : Type
  here : State
  signal : State → Report
  background : State → X → Prop
  law : (X → Prop) → Prop

namespace Risk

variable (q : Risk X) (v : X)

def possible (w : q.State) := q.signal q.here = q.signal w

def exposed (w : q.State) := fun k => k = v ∨ q.background w k

def injury (setting : X → Prop) := ∃ req, q.law req ∧ ∀ k, req k → setting k

def unsettled := (∃ w, q.possible w ∧ q.injury (q.exposed v w)) ∧
  ∃ w, q.possible w ∧ ¬ q.injury (q.exposed v w)

def avoidsByOmission :=
  ∀ w, q.possible w → ¬ q.injury (SelfAppraisal.omitAct (q.exposed v w) v)

def necessary :=
  ∀ w, q.possible w → ∀ req, q.law req → (∀ k, req k → q.exposed v w k) → req v

/-- A second way of suffering the feared loss can undermine
restraint even with exactly the same uncertainty about acting. -/
theorem omissionIff : q.avoidsByOmission v ↔ q.necessary v :=
  forall_congr' fun w => forall_congr' fun _ =>
    SelfAppraisal.erased (fun (_ : Unit) => q.law) (q.exposed v w) () v

end Risk

structure Dating (X O : Type) where
  marks : X → X → X → Prop
  excludes : X → X → Prop
  clock : DatedAffect.Clock X O
  t : Nat
  slot : TemporalRecall.Phase

/-- The forecasted self-injury must be pictured as future on
this very trial. The imagined date is distinct from the trial
index. Sadness is the loss from the common baseline. -/
def warning (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (base n : Nat) (injury : X) (stamp : Dating X O) :=
  stronger d r panel false base n ∧
    DatedAffect.Pictured d r stamp.marks stamp.excludes stamp.clock stamp.t n stamp.slot .gt injury

/-- A prevention effort counters the proposed act only if its
danger is live, unsettled and avoidable by withholding that act.
This is a reading of the exception, not a rule for deciding all
conflicts of motives. -/
def counters (risk : Risk X) (v : X) (alarm : Prop) (stop : X → Prop) (k : X) :=
  alarm ∧ risk.unsettled v ∧ risk.avoidsByOmission v ∧ stop k

/-- The proposed operation survives if each finite demand of
the counter-effort can be met by as many distinct resources of
its own. A tie leaves both efforts possible. -/
def stands (risk : Risk X) (v : X) (alarm : Prop) (go stop : X → Prop) :=
  ∀ l, Fits (counters risk v alarm stop) l → Fits go l

theorem defeatIff (risk : Risk X) (v : X) (alarm : Prop) {go stop : X → Prop}
    (small : Capacity go k) (large : Capacity stop m) :
    ¬ stands risk v alarm go stop ↔
      alarm ∧ risk.unsettled v ∧ risk.necessary v ∧ k < m := by
  constructor
  · intro fail
    obtain ⟨_,⟨offer,enabled,distinct⟩,none⟩ :=
      Classical.byContradiction (p := ∃ l, Fits (counters risk v alarm stop) l ∧ ¬ Fits go l)
        (fun no => fail fun l fit => Classical.byContradiction fun miss => no ⟨l,fit,miss⟩)
    have gt := (PerceptualCounts.moreWaysIff small large).mp
      ⟨_,⟨offer,fun j => (enabled j).2.2.2,distinct⟩,none⟩
    have who : ∃ z, counters risk v alarm stop z := by
      apply Classical.byContradiction
      intro empty
      exact none ⟨offer,fun j => (empty ⟨_,enabled j⟩).elim,distinct⟩
    obtain ⟨_,yes,live,safe,_⟩ := who
    exact ⟨yes,live,(risk.omissionIff v).mp safe,gt⟩
  rintro ⟨yes,live,needed,gt⟩ passes
  obtain ⟨offer,enabled,distinct⟩ := large.1
  exact Nat.not_le_of_gt gt (small.2 _ (passes m ⟨offer,fun j =>
    ⟨yes,live,(risk.omissionIff v).mpr needed,enabled j⟩,distinct⟩))

/-- The initial comparison singles out a particular loss or
gain. When the monitored exercise has an effective control,
its conscious demand accounts for the whole original effort
on the chosen panel. -/
theorem singleResponse (c : Occasion d r panel x a b)
    (circuit : Circuit d r panel) (means : circuit.Means)
    (before : circuit.Trial c.base) (now : circuit.Trial c.date)
    (motive : stronger d r panel b c.base c.date)
    (focus : ∀ z, z ≠ i.idea a →
      ¬ shift b (mind d r panel c.base) (mind d r panel c.date) z)
    (useful : circuit.useful means a) :
    (∀ u, circuit.wants means c.base c.date b u ↔ means.move (circuit.wire a) = u) ∧
    Capacity (circuit.wants means c.base c.date b) 1 := by
  have aligns {j} (trial : circuit.Trial j) (e) :
      mind d r panel j (i.idea e) ↔ body d r panel j e := by
    rw [mind,correspondence circuit.ground circuit.need trial.power]
    refine ⟨?_,fun hit => ⟨_,hit,rfl⟩⟩
    rintro ⟨z,hit,eq⟩
    have same : z = e := by simpa only [i.faithful] using congrArg i.object eq
    exact same ▸ hit
  have unique (e) (hit : shift b (body d r panel c.base) (body d r panel c.date) e) : e = a := by
    have changed : shift b (mind d r panel c.base) (mind d r panel c.date) (i.idea e) := by
      cases b <;> simpa only [shift, Bool.false_eq_true,ite_true,ite_false,new,
        aligns before,aligns now] using hit
    have eq : i.idea e = i.idea a := Classical.byContradiction fun ne => focus _ ne changed
    simpa only [i.faithful] using congrArg i.object eq
  have one (u) : circuit.wants means c.base c.date b u ↔ means.move (circuit.wire a) = u := by
    rw [circuit.wantsIff means before now]
    constructor
    · rintro ⟨e,hit,_,rfl⟩
      rw [unique e hit]
    intro eq
    obtain ⟨e,hit⟩ := circuit.steps before now motive
    rw [unique e hit] at hit
    exact ⟨a,hit,useful,eq⟩
  refine ⟨one,⟨fun _ => _,fun _ => (one _).mpr rfl,fun ⦃i j⦄ _ => Subsingleton.elim i j⟩,?_⟩
  rintro k ⟨pick,ok,inj⟩
  by_cases gt : 1 < k
  · let first : Fin k := ⟨0, by omega⟩
    let second : Fin k := ⟨1,gt⟩
    have eq := inj (((one _).mp (ok first)).symm.trans ((one _).mp (ok second)))
    exact (Nat.zero_ne_one (congrArg Fin.val eq)).elim
  omega

end ForecastRestraint

open ForecastRestraint

/-- III.39. Both attitudes use the same test against an
anticipated injury. For hatred III.37 supplies a sharper
comparison of losses. For love the two directions can have
different scales, so retain the test of the efforts themselves. -/
theorem p39 (c : Occasion d r panel x a b) (plan : PromotingAction.Plan X)
    (u : Audience F y) (regard : seeks u.depicted) (ready : Ready c plan)
    (hostility : b = false →
      (SoughtRelief.feeling d (atTime d c.base) r panel c.date).cause x ())
    (focus : ∀ z, z ≠ i.idea a →
      ¬ shift b (mind d r panel c.base) (mind d r panel c.date) z)
    (opportunity : ∀ v, plan.operations v → plan.pivotal y v)
    (risk : Risk X) (injury : X) (stamp : ForecastRestraint.Dating X O) (circuit : Circuit d r panel) (means : circuit.Means)
    (before : circuit.Trial c.base) (now : circuit.Trial c.date)
    (threat : circuit.Trial n) (danger : warning d r panel c.base n injury stamp)
    (motive : stronger d r panel b c.base c.date)
    (useful : circuit.useful means a)
    (large : Capacity (circuit.wants means c.base n false) m) :
    let go := circuit.wants means c.base c.date b
    let stop := circuit.wants means c.base n false
    let alarm := warning d r panel c.base n injury stamp
    ∃ v, Starts c plan v ∧ plan.turns x b v ∧ affects u plan v b ∧
      (¬ stands risk v alarm go stop ↔ risk.unsettled v ∧ risk.necessary v ∧ 1 < m) ∧
      (b = false → stronger d r panel false c.date n →
        extendsPower d r panel false c.base c.date →
        extendsPower d r panel false c.date n →
        (¬ stands risk v alarm go stop ↔ risk.unsettled v ∧ risk.necessary v ∧
          circuit.fresh means c.base c.date n false)) := by
  intro go stop alarm
  have attain : Begins c plan := by
    cases b
    · have rest : ∀ z, z ≠ i.idea a → mind d r panel c.base z → mind d r panel c.date z := by
        intro z ne hit
        exact Classical.byContradiction fun miss => focus z ne ⟨hit,miss⟩
      exact (hostile c plan circuit.ground circuit.reg ⟨motive,hostility rfl⟩
        rest ready u regard).2.1
    obtain ⟨e,felt⟩ := SupportForImages.witness motive
    have eq : e = i.idea a := Classical.byContradiction fun ne => focus _ ne felt
    subst e
    exact (III.p28 c plan circuit.ground circuit.reg felt ready).2
  obtain ⟨v,started,turn⟩ := attain
  have small := (singleResponse c circuit means before now motive focus useful).2
  have iff := (defeatIff risk v alarm small large).trans (and_iff_right danger)
  refine ⟨v,started,turn,(affectsIff u regard plan v b).mpr (opportunity _ started.1),iff,?_⟩
  rintro rfl bigger one two
  have test := III.p37 circuit means before now threat motive bigger one two small large
  exact iff.trans (and_congr_right fun _ => and_congr_right fun _ => test.2.2.2.1)

end Ethica.Proofs.III
