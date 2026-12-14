import Ethica.Proofs.RationalSources
import Ethica.Proofs.OtherEnds

namespace Ethica.Proofs.IV

open I II III PartIII III.OriginOfAction III.ActualEssence III.AwareEffort
open II.ConsequentIdeas II.ConstitutiveAnswer GuidedLife OwnLaws SelfPreservation

variable {X A W O Act L F T N D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L Prop}
  {x y z : X} {j k : L} {q : Scope f Nat} {nature : X → W → N} {world : World X}
  {out : Output X L Prop} {members : X → Prop} {facts : W → F} {self : W → T}

namespace ReasonEnd

/-- A reusable explanation of the exercise makes its answer
available through reason. It is then an admissible reading for
II.40, for any question whose premise paths pass this test. -/
theorem consequence (h : Ground f) (op : Operation p t m)
    (reason : Reason o facts) (work : uniform facts t m (i.idea o.subject) j)
    {premise : X → L → Prop} {e : X} {target : W → D}
    (meaning : expresses t m (i.idea e) k target)
    (supported : ∀ u l, premise u l → covered o m (· = j) (i.idea u) l)
    (depends : follows i m premise e k) :
    First o.toActivity (i.idea o.subject) ∧ Profiles.Settled (view o) target o.now := by
  have known : Reason o (value t m (i.idea o.subject) j) :=
    .infer (fun _ : Unit => account t m (i.idea o.subject) j)
      (fun table => (table ()).1) (fun _ => GuidedLife.infer reason work)
  have access : readable o t m (· = j) := by
    apply Reason.access h op
    rintro _ rfl
    exact ⟨_,known,fun v a act => ((op.law _ _ _).mp act).2 _⟩
  obtain ⟨_,first,settled,_⟩ := II.answerFromPremises o h op meaning access supported depends
  exact ⟨first,settled⟩

/-- A stronger form of the II.40 step. With one rule for all
readings, cut any regress of differences at the exercised key.
The further question is then inferrable from those very readings,
without allowing a new common notion chosen after the fact. -/
theorem transmitted {J G : Type} {stock : J → W → G}
    (h : Ground f) (op : Operation p t m)
    (work : uniform (RationalSources.readings stock) t m (i.idea o.subject) j)
    {premise : X → L → Prop} {e : X} {target : W → D}
    (meaning : expresses t m (i.idea e) k target)
    (supported : ∀ u l, premise u l → covered o m (· = j) (i.idea u) l)
    (depends : follows i m premise e k) :
    RationalSources.From stock target := by
  have cuts := throughPremises depends supported
  obtain ⟨g,root,all⟩ := I.totalOperation h p op
  obtain ⟨read,explains⟩ := meaning
  obtain ⟨code,derives⟩ := work
  have determined (w v : W) (same : RationalSources.readings stock w =
      RationalSources.readings stock v) : target w = target v := by
    obtain ⟨a,first,_⟩ := (all w (i.idea e)).2
    obtain ⟨b,last,only⟩ := (all v (i.idea e)).2
    rw [explains w a first.1,explains v b last.1]
    apply congrArg read
    apply Classical.byContradiction
    intro diff
    have changed : Varies t m w v (i.idea e,k) := by
      intro stable
      obtain ⟨c,act,val⟩ := (stable (m.test a k)).mp ⟨a,first.1,rfl⟩
      rw [(only _ act).trans (only _ last.1).symm] at val
      exact diff val.symm
    have source := (root.1.2 _ (t.divine w).1).trans (root.1.2 _ (t.divine v).1).symm
    obtain ⟨chain,start,links⟩ := traceFrom op.law source all changed
    obtain ⟨n,mind,key⟩ := cuts chain start (fun l => (links l).1)
    have fixed := congrArg Prod.fst ((derives w).symm.trans
      ((congrArg code same).trans (derives v)))
    apply (links (n+1)).2
    change (chain (n+1)).2 = j at key
    intro d
    rw [mind,key,readIff h op,readIff h op]
    exact iff_of_eq (congrArg (· = d) fixed)
  classical
  let choose (b : J → G) :=
    if yes : ∃ u, RationalSources.readings stock u = b then Classical.choose yes else o.now
  apply RationalSources.factor.mpr
  refine ⟨fun b => target (choose b),fun w => determined _ _ ?_⟩
  have ok : ∃ u, RationalSources.readings stock u = RationalSources.readings stock w := ⟨w,rfl⟩
  simpa only [choose,dite_eq_left ok] using Classical.choose_spec ok

/-- Omit one contributor from the rule's actual table of inputs.
This is a probe of the law. It need not be a live history. -/
def without (t : History f W Act) (m : Mechanism f Act L Prop)
    (x : X) (w : W) (z : X) (j : L) :=
  m.answer (t.source w) x j (fun u l d => u ≠ z ∧ Readout t m w u l d)

theorem needed (op : Operation p t m) {w : W} (lost : value t m x j w) (gone : ¬ without t m x w z j) :
    f.cause z x ∧ ∃ k, m.uses (z,k) (x,j) ∧ Readout t m w z k (value t m z k w) := by
  apply Classical.byContradiction
  intro missing
  apply gone
  unfold without
  rw [m.localAnswer _ _ _ _ (Readout t m w) (by
    intro u l edge a
    refine ⟨And.right,fun yes => ⟨?_,yes⟩⟩
    rintro rfl
    refine missing ⟨m.causal _ _ edge,l,edge,?_⟩
    obtain ⟨b,act,eq⟩ := yes
    exact ⟨b,act,by exact ((op.law _ _ _).mp act).2 l⟩)]
  exact lost

/-- The panel limits which powers can matter at a fixed end.
A separately recorded goal can also affect the verdict. -/
def monotone (panel : L → Prop) (verdict : Prop → (L → Prop) → Prop) :=
  ∀ e a b, (∀ j, panel j → a j → b j) → verdict e a → verdict e b

/-- Exact price of extracting a positive difference somewhere in
the panel from every favourable comparison, whatever the goal. -/
theorem comparison (panel : L → Prop) (verdict : Prop → (L → Prop) → Prop) :
    (∀ e d a b, verdict e a → ¬ verdict d b → ∃ j, panel j ∧ a j ∧ ¬ b j) ↔
      monotone panel verdict ∧ ∀ a e d, verdict e a → verdict d a := by
  constructor
  · intro separate
    constructor
    · intro e a b more yes
      apply Classical.byContradiction
      intro no
      obtain ⟨j,key,on,off⟩ := separate _ _ _ _ yes no
      exact off (more _ key on)
    intro a e d yes
    apply Classical.byContradiction
    intro no
    obtain ⟨_,_,on,off⟩ := separate _ _ _ _ yes no
    exact off on
  rintro ⟨larger,same⟩ e d a b yes no
  apply Classical.byContradiction
  intro none
  exact no (larger d a b (fun j useful has => Classical.byContradiction fun off =>
    none ⟨j,useful,has,off⟩) (same a e d yes))

/-- IV.25 supplies one objective invariant throughout these
occasions. It does not prohibit evaluating other ends. -/
theorem standing (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out x members)
    (occasion : Bool → W) (alive : ∀ e, q.present x (occasion e) 0) :
    ∃ y j, route q out x y j ∧ ∀ a (verdict : Prop → (L → Prop) → Prop),
      verdict (indefinite q nature t m out x y j (occasion true)) a ↔
      verdict (indefinite q nature t m out x y j (occasion false)) a := by
  obtain ⟨y,j,_,via,every,_⟩ := IV.p25 h op law occasion alive
  exact ⟨y,j,via,fun _ _ => by rw [propext (iff_of_true (every true) (every false))]⟩

/-- Fix a family of exercises in advance. Each has a standing
route and a single explanation of its inputs from the given facts.
The two comparisons have the same scope as in IV.24. -/
structure Panel (o : Observer i O) (q : Scope f Nat) (t : History f W Act)
    (m : Mechanism f Act L Prop) (out : Output X L Prop) (description : W → T)
    (facts : W → F) (panel : L → Prop) : Prop where
  via : ∀ j, panel j → ∃ y, route q out (i.idea o.subject) y j
  rule : ∀ j, panel j → uniform facts t m (i.idea o.subject) j
  fromView : ∀ j, panel j → covers t m (view o) description o.now (i.idea o.subject) j
  fromSelf : ∀ j, panel j → covers t m description facts o.now (i.idea o.subject) j

variable {panel : L → Prop} {verdict : Prop → (L → Prop) → Prop}

theorem exercise (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0) (reason : Reason o facts)
    (tests : Panel o q t m out self facts panel) (key : panel j)
    (yes : value t m (i.idea o.subject) j o.now) :
    let x := i.idea o.subject
    Reason o (account t m x j) ∧ byNature t m self o.now x j ∧
      effort q t m out x o.now j ∧ ∃ y, indefinite q nature t m out x y j o.now := by
  obtain ⟨y,via⟩ := tests.via j key
  obtain ⟨iff,live,reuse⟩ := IV.p24 h op o self facts reason law here via (eq_true yes)
    (tests.fromView j key) (tests.fromSelf j key)
  have mine := (reuse.mp (tests.rule _ key)).1
  obtain ⟨_,_,ret,ongoing⟩ := live (iff.mp mine)
  exact ⟨GuidedLife.infer reason (tests.rule _ key),mine,ret,y,ongoing⟩

/-- A particular comparison needs only one control. Does the
verdict still hold with the original powers under the second goal? -/
theorem difference {a b : L → Prop} {d e : Prop}
    (more : monotone panel verdict) (yes : verdict e a) (no : ¬ verdict d b) :
    (verdict e a ∧ ¬ verdict d a) ∨ ∃ j, panel j ∧ a j ∧ ¬ b j := by
  by_cases same : verdict d a
  · right
    apply Classical.byContradiction
    intro none
    exact no (more d a b (fun j key hit => Classical.byContradiction fun miss =>
      none ⟨j,key,hit,miss⟩) same)
  exact .inl ⟨yes,same⟩

end ReasonEnd
open ReasonEnd

/-- IV.26. Evaluate an item by omitting it from the actual inputs.
The first clause concerns every exercised test in the family.
A favourable judgment stable in the control case identifies a
particular rational exercise for which that source makes a difference. -/
theorem p26 {panel : L → Prop} {verdict : Prop → (L → Prop) → Prop} {e d : Prop}
    (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0) (reason : Reason o facts)
    (tests : Panel o q t m out self facts panel)
    (more : ReasonEnd.monotone panel verdict)
    (yes : verdict e (fun k => value t m (i.idea o.subject) k o.now))
    (no : ¬ verdict d (without t m (i.idea o.subject) o.now z))
    (control : verdict e (fun k => value t m (i.idea o.subject) k o.now) →
      verdict d (fun k => value t m (i.idea o.subject) k o.now)) :
    let x := i.idea o.subject
    (∀ j, panel j → value t m x j o.now →
      Reason o (account t m x j) ∧ byNature t m self o.now x j ∧
      effort q t m out x o.now j ∧ ∃ y, indefinite q nature t m out x y j o.now) ∧
    ∃ j, panel j ∧ value t m x j o.now ∧ ¬ without t m x o.now z j ∧
      Reason o (account t m x j) ∧ effort q t m out x o.now j ∧
      f.cause z x ∧ ∃ k, m.uses (z,k) (x,j) ∧ clear o t m z k := by
  intro x
  have each := fun j key hit => ReasonEnd.exercise h op law here reason tests (j := j) key hit
  obtain ⟨j,key,hit,miss⟩ := (difference more yes no).resolve_left (fun bad => bad.2 (control yes))
  obtain ⟨origin,_,work,_⟩ := each j key hit
  obtain ⟨cause,k,uses,_⟩ := needed op hit miss
  have guide := ((uniformIff h op o.now).mp (tests.rule _ key)).1
  exact ⟨each,j,key,hit,miss,origin,work,cause,k,uses,(guide _ _ uses).refine reason.settled⟩

end Ethica.Proofs.IV
