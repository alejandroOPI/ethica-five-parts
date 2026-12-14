import Ethica.Proofs.Possession
import Ethica.Proofs.Ranges

namespace Ethica.Proofs.V

open PartIII

variable {X A W H Rule T Move N S K : Type} {f : I.Frame X A W} {i : II.Ideas f}
  {world : World X} {l : III.Life world T Move} {o : I.Order f H Rule}
  {p : I.Production f} (d : III.Dynamics l o N)

/-- An attribute is distinguished here by what the source brings
about under it. Two names for the same range count only once. -/
def extent (f : I.Frame X A W) (express : X → A → Prop) (g : X) (a : A) (x : X) :=
  f.has g a ∧ express x a ∧ f.cause g x

/-- The source judges itself to be its own cause and recognizes
the whole extent of a power. Its particular exercises are also
objects of the reflective attribution used in V.32–33. -/
def selfKnowledge (p : I.Production f) (i : II.Ideas f) (g : X) (q : X → Prop) :=
  (∃ a, f.has g a ∧ possesses i.idea g (fun y => f.cause y y ∧ extent f p.express y a = q)) ∧
  (∃ x, q x) ∧ ∀ x, q x →
    possesses i.idea x q ∧ intellectualLove d (fun _ : Unit => id) g i.idea () x

theorem extentIff (p : I.Production f) {g : X} (r : I.Root f g) (a : A) (x : X) :
    extent f p.express g a x ↔ p.express x a :=
  ⟨fun h => h.2.1,fun h => ⟨r.1.1.2.1 a,h,
    p.efficacy g x a r.1.1.1 (r.1.1.2.1 a) h⟩⟩

theorem separatesExtents (p : I.Production f) {g : X} (r : I.Root f g) :
    Function.Injective (extent f p.express g) ↔ I.DifferentRanges p.express := by
  have eq : extent f p.express g = fun a x => p.express x a :=
    funext fun a => funext fun x => propext (extentIff p r a x)
  rw [eq]
  rfl

/-- An idea together with its faithful object map makes every
true question about that object available for reflection. -/
theorem throughIdea (i : II.Ideas f) (x : X) (q : X → Prop) (trueAt : q x) :
    possesses i.idea x q := by
  apply (possessionIff _ _ _).mpr
  apply (III.judgedIff _ _ _).mpr
  refine ⟨trueAt,fun y z same => congrArg q ?_⟩
  simpa only [i.faithful] using congrArg i.object same

theorem p35 (b : III.Embodiment l o p) (i : II.Ideas f) :
    ∃ g, I.Root f g ∧ I.FromItself f g ∧ f.cause g g ∧
      i.object (i.idea g) = g ∧ f.inside (i.idea g) g ∧
      intellectualLove d (fun _ : Unit => id) g i.idea () g ∧
      (∀ a, (∃ x, p.express x a) → selfKnowledge d p i g (extent f p.express g a)) ∧
      (I.DifferentRanges p.express → PartI.InfinitelyMany (selfKnowledge d p i g)) ∧
      ∀ x, (∃ a, extent f p.express g a x) ∧ f.inside (i.idea x) g ∧
        (∀ w, I.Actual o w (i.idea x)) ∧
        intellectualLove d (fun _ : Unit => id) g i.idea () x := by
  obtain ⟨g,r,_,ideas⟩ := II.ideasInOrder b.ground p o b.real i
  obtain ⟨book⟩ := b.ground.reasons
  have own := I.substanceFromItself b.ground.cognition book r.1.1.1 (b.ground.realized r.1.1.1)
  obtain ⟨y,ry,_,range,_⟩ := I.p16 b.ground p.express
  have each := range.mp p.articulate
  rw [r.1.2 y ry.1.1.1] at each
  have law := sourceLaw d b.ground p r
  have reflects (x) : intellectualLove d (fun _ : Unit => id) g i.idea () x :=
    throughIdea i x _ ⟨(law x).1,(law x).2.2⟩
  have every (a) (active : ∃ x, p.express x a) : selfKnowledge d p i g (extent f p.express g a) := by
    obtain ⟨x,acts⟩ := active
    have attr := r.1.1.2.1 a
    exact ⟨⟨a,attr,throughIdea _ _ _ ⟨(law g).1,rfl⟩⟩,
      ⟨x,attr,acts,(law x).1⟩,fun _ yes => ⟨throughIdea _ _ _ yes,reflects _⟩⟩
  refine ⟨g,r,own,(law g).1,(ideas g).2.1,(ideas g).1,reflects g,every,?_,fun x => ?_⟩
  · intro different
    obtain ⟨_,_,_,_,ways,effects,inj,_,hit⟩ := I.rangePlenitude b.ground p.express different
    exact ⟨fun n => extent f p.express g (ways n),
      fun n => every _ ⟨effects n,(hit n).2⟩,fun n m eq =>
      inj n m (((separatesExtents p r).mpr different) eq)⟩
  obtain ⟨a,attr,acts⟩ := each x
  exact ⟨⟨a,attr,acts,(law x).1⟩,(ideas x).1,(ideas x).2.2,reflects x⟩

variable (topic : K → S → X) (mind : S → II.Mind i) (story : ∀ s, Biography (mind s))

/-- The identity criterion for an act of judgment is its answer
in every case for the same topic and standpoint. Implementations
and their values off the range of the signal are left open. -/
def humanAct (g : X) (k : K) (s : S) (answer : S → Prop) :=
  ∃ j : II.Judgment S (Option X → Move) Prop,
    j.signal = coreView d mind ∧ j.reality = creditedInsight d topic g k s ∧
    III.Active j ∧ j.interpret (j.signal s) ∧ (∀ n, II.Reflects j n s) ∧
    answer = fun t => j.interpret (j.signal t)

/-- The source compares its own law in the two particulars.
The first argument of the comparison does not use the human
judgment or its account of the essence. -/
def sourceAnswer (g x y : X) :=
  f.cause g y ∧ d.perform (o.law g x) = d.perform (o.law g y)

def divineAct (p : I.Production f) (i : II.Ideas f) (g : X) (k : K) (s : S)
    (answer : S → Prop) :=
  let x := topic k s
  (∃ a, selfKnowledge d p i g (extent f p.express g a) ∧ extent f p.express g a x) ∧
  f.inside (i.idea x) g ∧ possesses i.idea x (sourceAnswer d g x) ∧
  answer = fun t => sourceAnswer d g x (topic k t)

/-- Consider God's law only as expressed by this body. Retain
the judgments it can explain without any additional reports. -/
def throughMind (p : I.Production f) (g : X) (k : K) (s : S) (answer : S → Prop) :=
  divineAct d topic p i g k s answer ∧
  explainedBy (fun t => d.perform (o.law g (mind t).body)) answer

theorem humanActIff (g : X) (k : K) (s : S) (answer : S → Prop) :
    humanAct d topic mind g k s answer ↔
      intellectualLove d topic g (coreView d mind) k s ∧
      answer = creditedInsight d topic g k s := by
  unfold intellectualLove
  rw [possessionIff]
  have accurate (j : II.Judgment S (Option X → Move) Prop) (active : III.Active j) :
      (fun t => j.interpret (j.signal t)) = j.reality :=
    funext (II.supportedTruth j ((III.reportIff j).1.mp active))
  constructor
  · rintro ⟨j,signal,fact,active,assent,reflects,rfl⟩
    have right := (III.reportIff j).1.mp active
    have actual : j.reality s := Eq.mp (II.supportedTruth j right s) assent
    refine ⟨⟨fact ▸ actual,j,signal,fact,active,?_,reflects⟩,(accurate j active).trans fact⟩
    rwa [← signal]
  · rintro ⟨⟨_,j,signal,fact,active,assent,reflects⟩,rfl⟩
    refine ⟨j,signal,fact,active,?_,reflects,((accurate j active).trans fact).symm⟩
    rwa [signal]

theorem divineActIff (b : III.Embodiment l o p) (i : II.Ideas f) {g : X} (r : I.Root f g)
    (k : K) (s : S) (answer : S → Prop) :
    divineAct d topic p i g k s answer ↔ answer = creditedInsight d topic g k s := by
  obtain ⟨z,rz,_,_,_,_,_,each,_,all⟩ := p35 d b i
  rw [r.1.2 z rz.1.1.1] at each all
  have same (x) : sourceAnswer d g x =
      creditedInsight d (fun _ : Unit => id) g () x := by
    funext y
    unfold sourceAnswer creditedInsight expression
    simp only [id_eq,(sourceLaw d b.ground p r x).2.2]
  have eq : (fun t => sourceAnswer d g (topic k s) (topic k t)) =
      creditedInsight d topic g k s :=
    funext fun t => congrFun (same (topic k s)) (topic k t)
  constructor
  · exact fun act => act.2.2.2.trans eq
  · intro yes
    obtain ⟨⟨a,here⟩,inside,_,love⟩ := all (topic k s)
    exact ⟨⟨a,each a ⟨_,here.2.1⟩,here⟩,inside,(same _).symm ▸ love,yes.trans eq.symm⟩

theorem samePower (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) :
    coreView d mind = fun t => d.perform (o.law g (mind t).body) := by
  funext t
  obtain ⟨z,rz,_,_,source⟩ := formalSource d b.ground b.real (mind t)
  rw [r.1.2 z rz.1.1.1] at source
  exact source.2.2.1

theorem sameAct (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) :
    humanAct d topic mind g = throughMind d topic mind p g := by
  funext k s answer
  apply propext
  unfold throughMind
  rw [humanActIff,divineActIff d topic b i r,← samePower d mind b r,
    explanationIff _ _ False]
  unfold intellectualLove
  rw [possessionIff,III.judgedIff]
  have here : creditedInsight d topic g k s s :=
    ⟨(sourceLaw d b.ground p r _).1,(sourceLaw d b.ground p r _).2.2⟩
  exact ⟨fun ⟨⟨_,known⟩,eq⟩ => ⟨eq,eq.symm ▸ known⟩,
    fun ⟨eq,known⟩ => ⟨⟨here,eq ▸ known⟩,eq⟩⟩

/-- Restriction to the mind is proper precisely when its formal
content leaves some manifestation undetermined. A small family
of topics may already be fully available. -/
theorem p36 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (a : Aspects p topic) {g : X} (r : I.Root f g) :
    humanAct d topic mind g = throughMind d topic mind p g ∧
    (∀ k s answer, humanAct d topic mind g k s answer →
      divineAct d topic p i g k s answer) ∧
    (∀ k, (∀ s, ∃ answer, humanAct d topic mind g k s answer) ↔
      representedLaw d mind story topic g (fun _ _ => True) k) ∧
    (∀ k, inExercise d mind topic k → ∀ s, ∃ answer, humanAct d topic mind g k s answer) ∧
    ((∃ k s answer, divineAct d topic p i g k s answer ∧
        ¬ humanAct d topic mind g k s answer) ↔
      ∃ k u v, coreView d mind u = coreView d mind v ∧
        d.essence (topic k u) ≠ d.essence (topic k v)) := by
  have identity := sameAct d topic mind b r
  obtain ⟨z,rz,_,_,criterion,exercise,_⟩ := p31 d mind story topic b unique a
  rw [r.1.2 z rz.1.1.1] at criterion exercise
  have full (k) : (∀ s, ∃ answer, humanAct d topic mind g k s answer) ↔
      particular d topic (coreView d mind) k := by
    rw [← loveIff d topic b unique r]
    constructor
    · intro all s
      obtain ⟨q,act⟩ := all s
      exact ((humanActIff _ _ _ _ _ _ _).mp act).1
    · exact fun loves s => ⟨_,(humanActIff _ _ _ _ _ _ _).mpr ⟨loves s,rfl⟩⟩
  refine ⟨identity,?_,?_,fun k arises => (full k).mpr (exercise k arises).2.2.2.2,?_⟩
  · rw [identity]
    exact fun _ _ _ act => act.1
  · intro k
    rw [full,(criterion k).2,explanationIff _ _ (d.essence g)]
    rfl
  · constructor
    · rintro ⟨k,s,q,divine,missed⟩
      have eq := (divineActIff _ _ b i r _ _ _).mp divine
      have lost : ¬ intellectualLove d topic g (coreView d mind) k s :=
        fun present => missed ((humanActIff _ _ _ _ _ _ _).mpr ⟨present,eq⟩)
      exact ⟨k,(interruption d topic b unique r _ k).mp ⟨s,lost⟩⟩
    · rintro ⟨k,u,v,same,diff⟩
      obtain ⟨s,lost⟩ := (interruption d topic b unique r _ k).mpr ⟨u,v,same,diff⟩
      exact ⟨k,s,_,(divineActIff d topic b i r k s _).mpr rfl,
        fun act => lost ((humanActIff _ _ _ _ _ _ _).mp act).1⟩

/-- A boundary test that permits every way of picking a mode
under a fixed attribute. This is a liberal family of questions,
not an assumption that the agent can formulate all of them. -/
structure Inquiry (p : I.Production f) (S : Type) where
  aspect : A
  select : S → X
  mode : ∀ s, ¬ I.Substance f (select s)
  expresses : ∀ s, p.express (select s) aspect

def inquiries (p : I.Production f) (S : Type) : Aspects p (Inquiry.select (p := p) (S := S)) :=
  ⟨Inquiry.aspect,Inquiry.mode,Inquiry.expresses⟩

def contrast (d : III.Dynamics l o N) (p : I.Production f) :=
  ∃ a x y, ¬ I.Substance f x ∧ ¬ I.Substance f y ∧
    p.express x a ∧ p.express y a ∧ d.essence x ≠ d.essence y

/-- Binary coding needs two different response profiles under
one attribute. Different essences alone need not supply them. -/
def responseContrast (d : III.Dynamics l o N) (p : I.Production f) :=
  ∃ a x y, ¬ I.Substance f x ∧ ¬ I.Substance f y ∧
    p.express x a ∧ p.express y a ∧ d.response (d.essence x) ≠ d.response (d.essence y)

theorem contrast.responses (pair : contrast d p) (unique : separatesActual d) :
    responseContrast d p := by
  obtain ⟨a,x,y,mx,my,ex,ey,diff⟩ := pair
  exact ⟨a,x,y,mx,my,ex,ey,fun eq => diff (unique x y eq)⟩

/-- The inquiry may vary with the proposition. Equal truth values
select the same mode, so the coding adds no distinctions. -/
theorem binaryInquiry (h : I.Ground f) {g : X} (r : I.Root f g)
    (pair : responseContrast d p) (s : S) (q : S → Prop) (yes : q s) :
    ∃ k : Inquiry p S, let one := fun _ : Unit => k.select
      q = creditedInsight d one g () s ∧ separatesOn d one ∧
        ∀ u v, q u = q v → k.select u = k.select v := by
  classical
  obtain ⟨a,x,y,mx,my,ex,ey,diff⟩ := pair
  let k : Inquiry p S := ⟨a,fun t => if q t then x else y,
    fun t => by split <;> assumption,fun t => by split <;> assumption⟩
  refine ⟨k,?_,?_,?_⟩
  · funext t
    have law := sourceLaw d h p r (k.select t)
    unfold creditedInsight expression
    rw [and_iff_right law.1,← law.2.2]
    change q t = (d.response (d.essence (if q s then x else y)) =
      d.response (d.essence (if q t then x else y)))
    by_cases hit : q t <;> simp [yes,hit,diff]
  · intro j u v agree
    by_cases hu : q u <;> by_cases hv : q v <;>
      simp [k,hu,hv,diff,Ne.symm diff] at agree ⊢
  · intro u v eq
    change (if q u then x else y) = (if q v then x else y)
    simp only [eq]

/-- Conversely, any credited answer false somewhere supplies
two such modes within its own inquiry. -/
theorem contrastOfAct (b : III.Embodiment l o p) {g : X} (r : I.Root f g)
    {s t : S} {q : S → Prop} {k : Inquiry p S}
    (act : divineAct d Inquiry.select p i g k s q) (miss : ¬ q t) :
    q s ∧ responseContrast d p := by
  rw [(divineActIff _ _ b i r _ _ _).mp act] at miss ⊢
  have law := sourceLaw d b.ground p r
  exact ⟨⟨(law _).1,(law _).2.2⟩,k.aspect,k.select s,k.select t,k.mode s,k.mode t,
    k.expresses s,k.expresses t,fun same => miss ⟨(law _).1,same.trans (law _).2.2⟩⟩

/-- Every true test can be encoded as the choice between two
modes. The finite mind can perform exactly the tests settled
by its own powers. -/
theorem rangeOfActs (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S) (q : S → Prop) :
    ((∃ k : Inquiry p S, divineAct d Inquiry.select p i g k s q) ↔ q s) ∧
    ((∃ k : Inquiry p S, humanAct d Inquiry.select mind g k s q) ↔
      q s ∧ PartII.Determines (coreView d mind) q) := by
  have law := sourceLaw d b.ground p r
  have complete : (∃ j : Inquiry p S, divineAct d Inquiry.select p i g j s q) ↔ q s := by
    constructor
    · rintro ⟨j,act⟩
      rw [(divineActIff _ _ b i r _ _ _).mp act]
      exact ⟨(law _).1,(law _).2.2⟩
    · intro here
      obtain ⟨k,eq,_⟩ := binaryInquiry d b.ground r pair s q here
      exact ⟨k,(divineActIff d Inquiry.select b i r k s _).mpr eq⟩
  have identity := sameAct d (Inquiry.select (p := p)) mind b r
  rw [identity]
  have power := samePower d mind b r
  refine ⟨complete,?_,?_⟩
  · rintro ⟨j,act,explains⟩
    rw [power]
    exact ⟨complete.mp ⟨j,act⟩,(explanationIff _ _ False).mp explains⟩
  · rintro ⟨here,known⟩
    obtain ⟨j,act⟩ := complete.mpr here
    rw [power] at known
    exact ⟨j,act,(explanationIff _ _ False).mpr known⟩

/-- The stronger demand that two interpretations agree even on
unused signals succeeds for a realizable judgment exactly when
every signal occurs. -/
theorem uniqueInterpretation {U : Type} (view : S → U) (q : S → Prop)
    (available : explainedBy view q) :
    (∀ first second : U → Prop, (∀ t, first (view t) = q t) →
      (∀ t, second (view t) = q t) → first = second) ↔
    ∀ u, ∃ t, view t = u := by
  classical
  obtain ⟨read,correct⟩ := available
  constructor
  · intro unique u
    apply Classical.byContradiction
    intro missing
    let changed := fun v => if v = u then ¬ read v else read v
    have same : read = changed := unique read changed correct (fun t => by
      have diff : view t ≠ u := fun eq => missing ⟨t,eq⟩
      simp only [changed,ite_eq_right diff,correct])
    have flip : read u = (¬ read u) := by simpa only [changed,ite_true] using congrFun same u
    have no : ¬ read u := fun h => (Eq.mp flip h) h
    exact no (Eq.mpr flip no)
  · intro all first second yes also
    funext u
    obtain ⟨t,rfl⟩ := all u
    exact (yes t).trans (also t).symm

end Ethica.Proofs.V
