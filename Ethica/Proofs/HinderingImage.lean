import Ethica.Proofs.HelpfulImage
import Ethica.Proofs.ImageCessation
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III.HinderingImage

open I II PartII Imagery ImaginedAffection PowerVariation HelpfulImage

variable {X A W V S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {panel : X → Prop} {before : Trials o S}
  {t n : Nat} {x e a u : X} {excludes : X → X → Prop}

/-- One resource shared between the body's participation in
an affection and a contributor's exercise towards a tested result.
The upper bound concerns simultaneous activity in any history.
It says nothing about which images or results occur. -/
structure Resource (r : CausalAccount f) (body a : X) where
  limit : W → Nat
  load : X → Nat
  cost : X → Nat
  joint : ∀ w z u, r.exerts w body z → r.exerts w u a → load z + cost u ≤ limit w

/-- Each possible rule for a has some input too expensive to
combine with this kind of bodily affection at the current budget.
Alternative rules can have different expensive inputs. -/
def competes (budget : Resource r o.subject a) (n : Nat) (x : X) :=
  ∀ z, d.event n o.subject z → IncludesNature f z x →
    ∀ req, r.rule a req → ∃ y, req y ∧ budget.limit (d.date n) < budget.load z + budget.cost y

/-- For each route, some original mark costs too much alongside at
least one required input, whichever event carries the mark. A
different mark can interfere with each route. This test concerns
the budget and possible pairings, before checking coverage. -/
def competesForMark {K : Type} (budget : Resource r o.subject a)
    (marks : X → K → Prop) (e : X) (n : Nat) :=
  ∀ req, r.rule a req → ∃ k, marks e k ∧ ∀ z, d.event n o.subject z → marks z k →
    ∃ y, req y ∧ budget.limit (d.date n) < budget.load z + budget.cost y

variable {K : Type} {marks : X → K → Prop} {budget : Resource r o.subject a}

/-- Failure of this particular budget test means that one route
admits a separately affordable carrier for each mark. That does
not imply that the route is exercised. -/
theorem affordableIff :
    ¬ competesForMark d budget marks e n ↔
      ∃ req, r.rule a req ∧ ∀ k, marks e k →
        ∃ z, d.event n o.subject z ∧ marks z k ∧
          ∀ y, req y → budget.load z + budget.cost y ≤ budget.limit (d.date n) := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro bad
    apply no
    intro req law
    apply Classical.byContradiction
    intro none
    apply bad
    refine ⟨req,law,?_⟩
    intro k key
    apply Classical.byContradiction
    intro cheap
    apply none
    refine ⟨k,key,?_⟩
    intro z ev mark
    apply Classical.byContradiction
    intro low
    exact cheap ⟨z,ev,mark,fun y mem => Nat.le_of_not_gt fun over => low ⟨y,mem,over⟩⟩
  · rintro ⟨req,law,cheap⟩ tight
    obtain ⟨k,key,over⟩ := tight req law
    obtain ⟨z,ev,mark,low⟩ := cheap k key
    obtain ⟨y,mem,high⟩ := over z ev mark
    exact Nat.not_le_of_lt high (low y mem)

theorem coverOfImage (image : presents d o.subject marks excludes t e n x) :
    covered d o.subject marks e n := by
  obtain ⟨_,_,_,_,_,_,_,all,_⟩ := image
  intro k key
  obtain ⟨z,ev,_,mark⟩ := all k key
  exact ⟨z,ev,mark⟩

/-- An actual carrier consumes the resource even at a date with
a veto. A bodily effect and its idea are both ruled out. -/
theorem barrier (h : Ground f) (reg : d.Registered r o.subject)
    (cover : covered d o.subject marks e n)
    (tight : competesForMark d budget marks e n) :
    ¬ f.holds (d.date n) a ∧ ¬ f.holds (d.date n) (i.idea a) := by
  have off : ¬ f.holds (d.date n) a := by
    intro here
    obtain ⟨req,law,works⟩ := r.covers _ _ here
    obtain ⟨k,key,over⟩ := tight req law
    obtain ⟨z,ev,mark⟩ := cover k key
    obtain ⟨y,mem,high⟩ := over z ev mark
    obtain ⟨_,_,own,acts⟩ := (ImaginedAffection.actual d h reg ev).input
    exact Nat.not_le_of_lt high (budget.joint _ z y (acts _ own) (works y mem))
  exact ⟨off,mt (d.fidelity n a) off⟩

/-- Recover the old reading by taking immediate requirements as
marks. Omission detection recovers their coverage. The object x
itself gives a costly mark, without any converse causal inference. -/
theorem requirements (h : Ground f) (reg : d.Registered r o.subject)
    (image : presents d o.subject (signature i) excludes t e n x)
    (detect : DetectsOmissions d o.subject n) (tight : competes d budget n x) :
    presents d o.subject f.needs excludes t e n x ∧ competesForMark d budget f.needs e n := by
  have cover := coverOfImage d image
  obtain ⟨le,ev,seen,on,dep,order,_,_,clear⟩ := image
  refine ⟨⟨le,ev,seen,on,dep,order,⟨x,dep.1⟩,?_,clear⟩,
    fun req law => ⟨x,dep.1,fun z hit key => tight z hit (natureOfNeed key) req law⟩⟩
  intro y key
  obtain ⟨z,hit,mark⟩ := (coverageIff d detect).mp cover y
    (by simpa only [IdeaOrder,i.faithful] using key)
  exact ⟨z,hit,d.represented h reg n z hit,by simpa only [IdeaOrder,i.faithful] using mark⟩

/-- For a finite stock of distinguishable requirements, one test
selects the original requirement among all current candidates.
This also works when no carrier now passes that test. -/
theorem pricedOfTests (disc : Discernible f) (small : bounded d o.subject n)
    (key : IdeaOrder f i (i.idea x) (i.idea e)) (tight : competes d budget n x) :
    competesForMark d budget (signature i) e n := by
  obtain ⟨stock,all⟩ := small
  obtain ⟨test,yes,only⟩ := ImaginedAffection.isolate disc i x stock
  intro req law
  refine ⟨test,⟨x,key,yes⟩,?_⟩
  rintro z ev ⟨u,order,passes⟩
  have eq := only u (all z ev u order) passes
  subst u
  exact tight z ev (natureOfNeed (by simpa only [IdeaOrder,i.faithful] using order)) req law

/-- The bodily and mental losses, without a causal attribution
about the source of the present image. -/
def Restraint (before : Trials o S) (r : CausalAccount f) (panel : X → Prop)
    (n : Nat) (a u : X) :=
  new (bodily (atTime d n) r panel) (bodily before r panel) a ∧
  new (thinking (atTime d n) r panel) (thinking before r panel) (i.idea a) ∧
  ∃ s, decisive r (before.date s) (d.date n) u a ∧
    decisive r (before.date s) (d.date n) (i.idea u) (i.idea a)

theorem restraint (h : Ground f) (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (old : bodily before r panel a) (same : control (atTime d n) before r panel u)
    (off : ¬ f.holds (d.date n) a) : Restraint d before r panel n a u := by
  have loss : new (bodily (atTime d n) r panel) (bodily before r panel) a :=
    ⟨old,fun ⟨_,_,act⟩ => off (occurs act)⟩
  obtain ⟨thought,_,_,s,_,one,two⟩ := helped h need now base same loss
  exact ⟨loss,thought,s,one,two⟩

/-- Identify an actual carrier of the image and the particular
effect and thought which are unavailable in comparison with the
baseline. The missing input u need not be the imagined object. -/
def Constraint (before : Trials o S) (r : CausalAccount f) (panel : X → Prop)
    (n : Nat) (x a u : X) :=
  (∃ z, Actual d r o.subject n z ∧ IncludesNature f z x ∧ Path f.cause x z) ∧
  Restraint d before r panel n a u

/-- The competition argument only needs a perceived carrier. The
image tests in III.13 and the causal attribution in hatred give
two independent ways of supplying it. -/
theorem fromCarrier (h : Ground f) {z : X} (carrier : Actual d r o.subject n z)
    (origin : IncludesNature f z x) (path : Path f.cause x z)
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (old : bodily before r panel a) (same : control (atTime d n) before r panel u)
    {budget : Resource r o.subject a} (tight : competes d budget n x) :
    Constraint d before r panel n x a u := by
  refine ⟨⟨z,carrier,origin,path⟩,restraint d h need base now old same ?_⟩
  intro here
  obtain ⟨req,rule,acts⟩ := r.covers _ _ here
  obtain ⟨y,member,over⟩ := tight _ carrier.event origin _ rule
  obtain ⟨_,_,body,active⟩ := carrier.input
  exact Nat.not_le_of_lt over (budget.joint _ z y (active _ body) (acts _ member))

/-- III.13, opening inference. Derive a blocked bodily effect by
testing every possible sufficient rule. Apply the restraint
direction of III.11 with control on just the side used. -/
theorem constraint (h : Ground f) (reg : d.Registered r o.subject)
    (image : presents d o.subject (signature i) excludes t e n x)
    (detect : DetectsOmissions d o.subject n) (analysis : FiniteAnalysis f (d.event n o.subject))
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (old : bodily before r panel a) (same : control (atTime d n) before r panel u)
    {budget : Resource r o.subject a} (tight : competes d budget n x) :
    Constraint d before r panel n x a u := by
  obtain ⟨z,_,_,_,carrier,origin,path⟩ := imaginedAffection d h reg image detect analysis
  exact fromCarrier d h carrier origin path need base now old same tight

/-- For a finite repertoire, lack of compensating additions
turns restraint of one effect into a strict decrease in both
powers. No comparison of total powers is a premise. -/
theorem decrease (h : Ground f) (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (loss : Constraint d before r panel n x a u) {k : Nat}
    (boundedNow : Capacity (bodily (atTime d n) r panel) k)
    (noGain : ∀ b, bodily (atTime d n) r panel b → bodily before r panel b) :
    moreWays (bodily (atTime d n) r panel) (bodily before r panel) ∧
    moreWays (thinking (atTime d n) r panel) (thinking before r panel) := by
  have more : moreWays (bodily (atTime d n) r panel) (bodily before r panel) :=
    ⟨k+1,adjoinMovement boundedNow.1 noGain loss.2.1.1 loss.2.1.2,
      fun fit => Nat.not_succ_le_self _ (boundedNow.2 _ fit)⟩
  exact ⟨more,by simpa only [moreWays,thresholds h need now,thresholds h need base] using more⟩

/-- At the first veto the same competition can persist. If
coverage is maintained, changing only the exclusion leaves the
argument from the bodily carriers intact. -/
theorem afterVeto (h : Ground f) (reg : d.Registered r o.subject)
    (hit : BodilyDispositions.contact d.event r d.date t o.subject x e)
    (image : presents d o.subject (signature i) excludes t e n x)
    (b : Balance d o.subject (signature i))
    (keep : ∀ k, signature i e k → b.outgoing n k < b.count n k + b.incoming n k)
    (stop : veto d o.subject excludes (n+1) x)
    (detect : DetectsOmissions d o.subject (n+1)) (analysis : FiniteAnalysis f (d.event (n+1) o.subject))
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d (n+1)) r panel)
    (old : bodily before r panel a) (same : control (atTime d (n+1)) before r panel u)
    {budget : Resource r o.subject a} (tight : competes d budget (n+1) x) :
    ¬ presents d o.subject (signature i) excludes t e (n+1) x ∧
    covered d o.subject (signature i) e (n+1) ∧
    Constraint d before r panel (n+1) x a u := by
  have gone := (ImageCessation.firstBreak d h reg hit b image keep).mpr stop
  have marks : covered d o.subject (signature i) e (n+1) := by
    intro k key
    apply (b.visible _ _).mpr
    have yes := keep k key
    have book := b.book n k
    omega
  have free : ¬ veto d o.subject (fun _ _ => False) (n+1) x := fun ⟨_,_,bad⟩ => bad
  have pattern := (II.p17 d h reg hit (.inr rfl) image.2.2.2.2.2.2.1
    (Nat.le.step image.1) free).mpr marks
  exact ⟨gone,marks,constraint d h reg pattern detect analysis need base now old same tight⟩

/-- When each rule needs some supplier from a given family and
each such supplier has a route whose partners are ready, recovery
of the bodily effect and of the thought both turn exactly on the
exercise of at least one supplier. No veto occurs in this test. -/
theorem releaseIff (h : Ground f) (need : requiresBody r o.subject panel)
    (now : TrialsOfPower (atTime d n) r panel) (check : panel a)
    (suppliers : X → Prop)
    (required : ∀ req, r.rule a req → ∃ z, suppliers z ∧ req z)
    (ready : ∀ z, suppliers z → ∃ req, r.rule a req ∧ req z ∧
      ∀ y, req y → y ≠ z → r.exerts (d.date n) y a) :
    let returns := ∃ z, suppliers z ∧ r.exerts (d.date n) z a
    (bodily (atTime d n) r panel a ↔ returns) ∧
    (thinking (atTime d n) r panel (i.idea a) ↔ returns) := by
  intro returns
  have body : bodily (atTime d n) r panel a ↔ returns := by
    constructor
    · rintro ⟨_,_,req,law,_,active⟩
      obtain ⟨z,member,used⟩ := required _ law
      exact ⟨z,member,active _ used⟩
    · rintro ⟨z,member,active⟩
      obtain ⟨req,law,_,others⟩ := ready z member
      refine ⟨check,(),req,law,need a check _ law,fun y part => ?_⟩
      by_cases eq : y = z
      · exact eq.symm ▸ active
      · exact others y part eq
  refine ⟨body,(correspondence h need now _).trans ⟨?_,fun back => ⟨a,body.mpr back,rfl⟩⟩⟩
  rintro ⟨y,on,eq⟩
  have same : y = a := by simpa only [i.faithful] using congrArg i.object eq
  exact body.mp (same ▸ on)

end Ethica.Proofs.III.HinderingImage
