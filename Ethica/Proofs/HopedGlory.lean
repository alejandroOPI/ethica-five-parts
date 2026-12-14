import Ethica.Proofs.UngratefulResponse

namespace Ethica.Proofs.III.HopedGlory

open I II PartII PartIII Affect ApprovalEffort FavouredBelief PromotingAction
open PowerVariation HelpfulImage Imagery ImaginedAffection PreservingLove
open RequitedLove ReturnedJoy UngratefulResponse

variable {X A W O F G S R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a : X}
  {u : Audience F x} {plan : PromotingAction.Plan X} {c : Occasion d r panel x a true}

/-- Anticipate the reports before identifying an operation.
The measured gain must belong to the trial of contemplating the
prospective benefit. No exercise at the later date is assumed. -/
theorem renewed {s t : Report G u} (hope : Anticipation c s t)
    (h : Ground f) (reg : d.Registered r o.subject)
    (only : ∀ e, new (bodily (atTime d c.base) r panel)
      (bodily (atTime d c.start) r panel) e → e = a)
    (play : Replay d r panel x c.e c.start c.date)
    (now : TrialsOfPower (atTime d c.date) r panel)
    (control : ∀ z, d.event c.date o.subject z → IncludesNature f z x →
      PowerVariation.control (atTime d c.base) (atTime d c.date) r panel z) :
    c.feels ∧ ∃ z, Actual d r o.subject c.date z ∧ IncludesNature f z x ∧
      PursuingImages.toward c.q c.t c.m c.out (i.idea o.subject) (i.idea z) (d.date c.date) := by
  have gain := (s.exercise t hope.matched hope.low h hope.need hope.base hope.first
    hope.up hope.down hope.initial hope.final).1.mp hope.wanted
  have growth : moreWays (bodily (atTime d c.base) r panel)
      (bodily (atTime d c.start) r panel) := by
    simpa only [moreWays,thresholds h hope.need hope.base,thresholds h hope.need hope.first]
      using gain
  obtain ⟨e,added⟩ := SupportForImages.witness growth
  have eq := only e added
  subst e
  obtain ⟨small,common,_,inside,minimal⟩ := c.positive rfl
  obtain ⟨_,up,_,_,⟨z,act,has,route,_⟩,_⟩ := III.p12 h c.op reg c.depicted
    small common hope.need hope.hit added
    (fun b key live => ⟨(),(hope.up () b key live).choose_spec.1⟩)
    play hope.base now control c.view c.dates c.law c.within inside minimal
  exact ⟨up,z,act,has,route⟩

/-- The controls impose a substantive restriction. If the image
carrier and a candidate operation could each be varied alone
against the very same baseline, both must be the same input.
The result also applies to operations that were never selected. -/
theorem coincidence (h : Ground f) (motor : Motor c plan) (felt : c.feels)
    {z : X} (ev : d.event c.date o.subject z) (has : IncludesNature f z x) :
    decisive r (d.date c.date) (d.date c.base) (i.idea z) (i.idea a) ∧
    ∀ v, plan.operations v → v = z := by
  have up : new (thinking (atTime d c.base) r panel)
      (thinking (atTime d c.date) r panel) (i.idea a) := felt
  obtain ⟨_,act⟩ := up.1.2
  have off : ¬ f.holds (d.date c.base) (i.idea a) := by
    intro yes
    obtain ⟨b,check,eq⟩ := up.1.1
    have id : b = a := by simpa only [i.faithful] using congrArg i.object eq
    subst b
    exact up.2 ((correspondence h motor.need motor.before _).mpr
      ⟨a,⟨check,(),member motor.need check (d.fidelity c.base a yes)⟩,rfl⟩)
  have key := isolate (occurs act) off ((c.positive rfl).2.2.1 z ev has)
  refine ⟨key,fun v op => ?_⟩
  obtain ⟨_,_,mem,used⟩ := key.1
  have eq : i.idea z = i.idea v := Classical.byContradiction fun ne =>
    key.2.1 ((motor.isolate v op).2 _ ne (used _ mem))
  simpa only [i.faithful] using congrArg i.object eq.symm

/-- On the same trial the anticipation now gives rise to an
operation. The two possibilities are fixed before the feedback.
This does not assert that glory was the exclusive motive. -/
theorem start (b : Delivery u G S R) (low high blank : S)
    (hope : Anticipation c (b.report low) (b.report high))
    (before : S → Prop) (openCases : before high ∧ before blank)
    (cold : ¬ seeks (b.report blank).heard.depicted)
    (h : Ground f) (reg : d.Registered r o.subject)
    (only : ∀ e, new (bodily (atTime d c.base) r panel)
      (bodily (atTime d c.start) r panel) e → e = a)
    (play : Replay d r panel x c.e c.start c.date)
    (control : ∀ z, d.event c.date o.subject z → IncludesNature f z x →
      PowerVariation.control (atTime d c.base) (atTime d c.date) r panel z)
    (support : PromotingAction.Ready c plan) (positive : seeks u.depicted)
    (same : ∀ v, plan.operations v → ∀ s, (b.report s).code (b.report s).deed = plan.key v) :
    ∃ v, Deed u c plan v ∧ (∀ y, plan.operations y → y = v) ∧
      IncludesNature f v x ∧
      decisive r (d.date c.date) (d.date c.base) (i.idea v) (i.idea a) ∧
      (b.report low).glory plan v < (b.report high).glory plan v ∧
      (∃ s, before s ∧ 0 < (b.report s).glory plan v) ∧
      (∃ s, before s ∧ ¬ 0 < (b.report s).glory plan v) := by
  obtain ⟨felt,z,act,has,_⟩ := renewed hope h reg only play support.after control
  obtain ⟨key,unique⟩ := coincidence h support.toMotor felt act.event has
  obtain ⟨_,v,begins,turn⟩ := III.p28 c plan h reg felt support
  have eq := unique v begins.1
  subst v
  have code := same z begins.1
  have rank := (expected c h hope turn (code _) (code _)).1
  exact ⟨z,⟨begins,turn,positive⟩,unique,has,key,rank,
    ⟨high,openCases.1,Nat.lt_of_le_of_lt (Nat.zero_le _) rank⟩,
    ⟨blank,openCases.2,mt (b.joy turn blank (code blank)).mp cold⟩⟩

end Ethica.Proofs.III.HopedGlory
