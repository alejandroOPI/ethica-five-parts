import Ethica.Proofs.CertainValue
import Ethica.Proofs.UniversalKnowledge

namespace Ethica.Proofs.IV

open I II III PartIII III.OriginOfAction III.ActualEssence III.AwareEffort
open II.ConsequentIdeas II.UniversalKnowledge II.EssentialKnowledge
open RationalSources SelfPreservation

variable {X A W O Act L F G T N K J B : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L Prop}
  {x z g : X} {q : Scope f Nat} {nature : X → W → N} {world : World X}
  {out : Output X L Prop} {members : X → Prop} {facts : W → F} {self : W → T}
  {panel : L → Prop} {verdict : Prop → (L → Prop) → Prop} {e : Prop}
  {stock : J → W → G} {carrier : J → X}

namespace HighestUnderstanding

/-- A test of conceptual dependence. Keep just those original
readings whose carriers can still be conceived without x.
Silencing an input to an actual causal rule is a different test. -/
def remaining (i : Ideas f) (carrier : J → X) (x : X) (stock : J → W → G)
    (j : {a // i.object (carrier a) ≠ x ∧ ¬ IdeaOrder f i (i.idea x) (carrier a)}) := stock j.val

def lost (i : Ideas f) (carrier : J → X) (stock : J → W → G) (x : X)
    (question : W → B) :=
  From stock question ∧ ¬ From (remaining i carrier x stock) question

def blocked (i : Ideas f) (carrier : J → X) (stock : J → W → G) (x : X)
    (t : History f W Act) (m : Mechanism f Act L Prop) (y : X) (k : L) (w : W) :=
  GuidedLife.guides (readings stock) t m y k w ∧
  ¬ GuidedLife.guides (readings (remaining i carrier x stock)) t m y k w

/-- Compare the breadth of lost deductions and of lost guidance.
The stock stays fixed in the comparison between concepts. -/
def greatest (i : Ideas f) (carrier : J → X) (stock : J → W → G) (g : X) :=
  ∀ x, (∀ {B : Type} (question : W → B),
    lost i carrier stock x question → lost i carrier stock g question) ∧
    ∀ {Act L : Type} (t : History f W Act) (m : Mechanism f Act L Prop) y k w,
      blocked i carrier stock x t m y k w → blocked i carrier stock g t m y k w

theorem constant (root : Root f g) (i : Ideas f) (carrier : J → X) (stock : J → W → G)
    (u v : W) :
    readings (remaining i carrier g stock) u = readings (remaining i carrier g stock) v := by
  funext j
  obtain ⟨j,ne,free⟩ := j
  have need := ((root.2 (i.object (carrier j))).2.1).resolve_left ne
  exact (free (by simpa only [IdeaOrder,i.faithful] using need)).elim

theorem erased (root : Root f g) (i : Ideas f) (carrier : J → X) (stock : J → W → G)
    {question : W → B} (known : From (remaining i carrier g stock) question) (u v : W) :
    question u = question v := by
  obtain ⟨read,law⟩ := factor.mp known
  rw [← law,← law,constant root i carrier stock u v]

/-- Exact test for ties. Every surviving reading must be
constant. A single varying survivor supplies its own witness. -/
theorem greatestIff (root : Root f g) (i : Ideas f) (carrier : J → X)
    (stock : J → W → G) (here : W) (x : X) :
    greatest i carrier stock x ↔
      ∀ u v, readings (remaining i carrier x stock) u =
        readings (remaining i carrier x stock) v := by
  constructor
  · intro top u v
    funext j
    apply Classical.byContradiction
    intro ne
    have gone : lost i carrier stock g (stock j.val) :=
      ⟨.read j.val,fun proof => ne (erased root i carrier stock proof u v)⟩
    exact ((top g).1 _ gone).2 (.read j)
  intro empty y
  constructor
  · rintro B question ⟨known,missing⟩
    refine ⟨known,fun survives => missing ?_⟩
    obtain ⟨read,law⟩ := factor.mp survives
    exact factor.mpr ⟨fun _ => question here,fun u => by rw [← law,← law,empty here u]⟩
  rintro Act L t m z k w ⟨yes,no⟩
  exact ⟨yes,fun works => no (fun a j use v _ => works a j use v (empty w v))⟩

end HighestUnderstanding

namespace HighestUnderstanding

/-- Original readings must come from a present encounter. Tie
each to the very perceived idea used in that common notion. -/
def source (o : Observer i O) (y : X) (answer : W → G) :=
  ∃ (d : Trials o Nat) (r : CausalAccount f) (body : X) (n : Nat) (x u : X) (feature : W → X → G),
    d.date n = o.now ∧ CommonFeatures.Perceived d r body n x u feature ∧
    y = i.idea u ∧ (answer = (fun w => feature w body) ∨ answer = (fun w => feature w x))

theorem reading {y : X} (given : source o y facts) : o.sees y ∧ Reason o facts := by
  obtain ⟨d,r,body,n,x,u,feature,today,event,rfl,answer⟩ := given
  have seen := event.encounter.seen
  refine ⟨by simpa only [Observer.sees,Trials.during,First,today] using seen,?_⟩
  rcases answer with rfl|rfl
  · exact .internal d today event
  exact .external d today event

/-- A varying account inferred from the stock is lost with the
ground. Failure of guidance concerns the present exercise too,
since no surviving reading can distinguish any alternative. -/
theorem act (h : Ground f) (op : Operation p t m) (root : Root f g)
    (i : Ideas f) (carrier : J → X) (access : From stock facts)
    {k : L} (rule : GuidedLife.uniform facts t m x k) {w v : W}
    (yes : value t m x k w) (no : ¬ value t m x k v) :
    lost i carrier stock g (account t m x k) ∧ blocked i carrier stock g t m x k w := by
  obtain ⟨decode,showing⟩ := rule
  have known : From stock (account t m x k) := by
    rw [← funext showing]
    exact .infer (fun _ : Unit => facts) (fun answers => decode (answers ())) (fun _ => access)
  have diff : account t m x k w ≠ account t m x k v :=
    fun eq => no (Eq.mp (congrArg Prod.fst eq) yes)
  exact ⟨⟨known,fun remains => diff (erased root i carrier stock remains w v)⟩,
    (globalTest h op stock w).mp known w,fun guide => diff
      ((GuidedLife.inputsIff h op).mp guide v (constant root i carrier stock w v))⟩

end HighestUnderstanding

open HighestUnderstanding

/-- IV.28. Among conceptual omissions, loss of the divine
prerequisite has maximal reach. Exhibit both a concrete utility
judgment and guidance of an actual exercise for which it matters.
The contrasting history is needed for these strict losses only. -/
theorem p28 {r : CausalAccount f} {body : X}
    (h : Ground f) (op : Operation p t m) (ev : BodyEvidence o p r body K)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0)
    (original : ∀ j, source o (carrier j) (stock j))
    (access : From stock facts) (tests : ReasonEnd.Panel o q t m out self facts panel)
    (more : ReasonEnd.monotone panel verdict)
    (useful : CertainValue.appraisal t m (i.idea o.subject) z verdict e (fun _ _ => False) false o.now)
    (other : ∃ v, ¬ verdict e (fun k => value t m (i.idea o.subject) k v)) :
    let x := i.idea o.subject
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      (∀ u a, understood o u a ↔ u = g ∧ f.has g a) ∧
      (∀ j, o.sees (carrier j) ∧ recover (A := A) (graph i (carrier j)) = understood o) ∧
      greatest i carrier stock g ∧
      lost i carrier stock g (CertainValue.appraisal t m x z verdict e (fun _ _ => False) false) ∧
      ∃ k, panel k ∧ value t m x k o.now ∧ Reason o (account t m x k) ∧
        OwnLaws.byNature t m self o.now x k ∧ effort q t m out x o.now k ∧
        lost i carrier stock g (account t m x k) ∧ blocked i carrier stock g t m x k o.now := by
  intro x
  obtain ⟨g,root,nec,inf,_,known⟩ := II.p47 h p i
  obtain ⟨_,_,content,read,_⟩ := known ev
  obtain ⟨v,no⟩ := other
  have reason := origin (fun j => (reading (original j)).2) access
  have proof := CertainValue.derived (danger := fun _ _ => False) (adverse := false)
    h op access tests more (fun impossible => nomatch impossible) z e
  refine ⟨g,root,nec,inf,content,fun j => ?_,
    (greatestIff root i carrier stock o.now g).mpr (constant root i carrier stock),
    ⟨proof,?_⟩,?_⟩
  · have seen := (reading (original j)).1
    exact ⟨seen,read _ seen⟩
  · intro remains
    exact no (Eq.mp (erased root i carrier stock remains o.now v) useful).1
  obtain ⟨k,key,yes,miss⟩ :=
    (ReasonEnd.difference more useful.1 no).resolve_left (fun bad => bad.2 bad.1)
  obtain ⟨explained,mine,active,_⟩ := ReasonEnd.exercise h op law here reason tests key yes
  exact ⟨k,key,yes,explained,mine,active,
    HighestUnderstanding.act h op root i carrier access (tests.rule k key) yes miss⟩

end Ethica.Proofs.IV
