import Ethica.Proofs.Eternity

namespace Ethica.Proofs.V

open PartIII

variable {X A W H Rule T Move N S U K : Type} {f : I.Frame X A W} {i : II.Ideas f}
  {world : World X} {l : III.Life world T Move} {o : I.Order f H Rule}
  {p : I.Production f} (d : III.Dynamics l o N) (mind : S → II.Mind i)
  (story : ∀ s, Biography (mind s))

/-- Records at an instant, including which past things one recalls. -/
def datedView (s : S) (t : Nat) :=
  let entry := story s
  (entry.embodied t, entry.image t, entry.remembers t)

def coreView (s : S) := formalContent d (mind s)

/-- Every pair of cases admits a common temporal report. The
instants may differ. This can also hold entirely within life. -/
def overlap (allowed : S → Nat → Prop) :=
  ∀ s u, ∃ t v, allowed s t ∧ allowed u v ∧ datedView mind story s t = datedView mind story u v

/-- A test of explanatory power. The undated subject matter must
be settled by the complete presentation under every admissible
variation of its dated component. No act of cognition at death is
asserted by comparing a presentation stripped of dated content. -/
def byBoth (allowed : S → Nat → Prop) (q : S → U) :=
  ∀ s u t v, allowed s t → allowed u v →
    (constituent d (mind s), datedView mind story s t) =
    (constituent d (mind u), datedView mind story u v) → q s = q u

def byDuration (allowed : S → Nat → Prop) (q : S → U) :=
  ∀ s u t v, allowed s t → allowed u v →
    datedView mind story s t = datedView mind story u v → q s = q u

theorem erased (a4 : I.A4 f) (s : S) (t : Nat) (gone : ¬ (story s).embodied t) :
    datedView mind story s t = (False,fun _ => False,fun _ => False) := by
  have no := (story s).silence a4 gone
  exact Prod.ext (propext (iff_false_intro gone)) (Prod.ext
    (funext fun x => propext (iff_false_intro (no x).1))
    (funext fun x => propext (iff_false_intro (no x).2)))

theorem commonAbsence (a4 : I.A4 f) : overlap mind story (fun _ _ => True) := by
  intro s u
  obtain ⟨t,first⟩ := (story s).ends
  obtain ⟨v,second⟩ := (story u).ends
  exact ⟨t,v,trivial,trivial,(erased mind story a4 s t first).trans (erased mind story a4 u v second).symm⟩

theorem sameConstituents (b : III.Embodiment l o p)
    (s u : S) :
    constituent d (mind s) = constituent d (mind u) ↔ coreView d mind s = coreView d mind u := by
  have eq (z) := profileIff d b (mind z)
  have obj (z) : coreView d mind z = d.response (d.essence (mind z).body) :=
    congrArg (fun x => d.response (d.essence x)) (II.bodyReport (mind z) b.ground).1
  rw [obj,obj]
  constructor
  · intro same
    have yes := (eq s _).mpr rfl
    rw [same] at yes
    exact (eq u _).mp yes
  · intro same
    exact funext fun n => propext (by rw [eq s,eq u,same])

theorem p29 (b : III.Embodiment l o p)
    {allowed : S → Nat → Prop} (common : overlap mind story allowed) (q : S → U) :
    (byBoth d mind story allowed q ↔ PartII.Determines (coreView d mind) q) ∧
    (byDuration mind story allowed q ↔ ∀ s u, q s = q u) := by
  have eq := sameConstituents d mind b
  constructor
  · constructor
    · intro both s u same
      obtain ⟨t,v,h,k,matchTime⟩ := common s u
      exact both s u t v h k (Prod.ext ((eq s u).mpr same) matchTime)
    · intro known s u _ _ _ _ same
      exact known s u ((eq s u).mp (congrArg Prod.fst same))
  · constructor
    · intro only s u
      obtain ⟨t,v,h,k,matchTime⟩ := common s u
      exact only s u t v h k matchTime
    · exact fun fixed s u _ _ _ _ _ => fixed s u

/-- III D1 read as intelligibility through a cause alone. A single
rule must recover the effect in every case. -/
def explainedBy {D : Type} (source : S → D) (effect : S → U) :=
  ∃ law : D → U, ∀ s, law (source s) = effect s

theorem explanationIff {D : Type} (source : S → D) (effect : S → U) (fallback : U) :
    explainedBy source effect ↔ PartII.Determines source effect := by
  classical
  constructor
  · rintro ⟨law,works⟩ s u same
    rw [← works s,← works u,same]
  · intro determined
    let read (v : D) := if h : ∃ s, source s = v then effect h.choose else fallback
    have valid (s) : read (source s) = effect s := by
      have yes : ∃ u, source u = source s := ⟨s,rfl⟩
      simp only [read,dite_eq_left yes]
      exact determined _ _ yes.choose_spec
    let j : II.Judgment S D U := ⟨source,effect,read,fun s => ⟨s,rfl,valid s⟩⟩
    exact (III.fromReport j).1 determined

variable (topic : K → S → X)

def representedLaw (g : X) (allowed : S → Nat → Prop) (k : K) :=
  byBoth d mind story allowed (fun s => expression d topic g s k)

theorem intuitionIff (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (a : Aspects p topic) {g : X} (r : I.Root f g)
    {allowed : S → Nat → Prop} (common : overlap mind story allowed) (k : K) :
    (representedLaw d mind story topic g allowed k ↔ insight d topic i a g (coreView d mind) k) ∧
    (representedLaw d mind story topic g allowed k ↔
      explainedBy (coreView d mind) (fun s => d.essence (topic k s))) := by
  have criterion : representedLaw d mind story topic g allowed k ↔
      IV.manifestation d g topic (coreView d mind) k :=
    (p29 d mind story b common _).1
  have matchLaw := expressionIff d topic unique r.1.1 (coreView d mind)
  have adequate := (p25 d topic b unique i a r).2.1 k
  constructor
  · refine ⟨fun learned => ⟨adequate.1,adequate.2.1,adequate.2.2.1,criterion.mp learned,?_⟩,
      fun got => criterion.mpr got.2.2.2.1⟩
    rw [matchLaw]
    exact criterion.mp learned
  · rw [explanationIff _ _ (d.essence g),criterion,← matchLaw]
    rfl

/-- One source of singular topics is the contribution that the
body itself makes in a given setting. A selector can pick out the
particular involved in the act. Interference with its outcome is
outside this description. -/
def inExercise (k : K) :=
  ∃ (c : Option X) (select : Move → X), ∀ s, ∃ a,
    III.Exercise d (mind s).body c a ∧ topic k s = select a

theorem exercisedTopic (b : III.Embodiment l o p) {k : K}
    (arises : inExercise d mind topic k) :
    PartII.Determines (coreView d mind) (topic k) := by
  obtain ⟨c,select,law⟩ := arises
  have given (s) : topic k s = select (coreView d mind s c) := by
    obtain ⟨a,acts,which⟩ := law s
    unfold coreView formalContent
    rw [(II.bodyReport _ b.ground).1,(III.determinedExercise d b _ _ _).mp acts,which]
  exact fun s u same => (given s).trans
    ((congrArg select (congrFun same c)).trans (given u).symm)

/-- Keep the particular expressions of the source's power separate
from the bare list of its attributes. The equivalence applies to each
topic. Closure under consequences applies to any family so obtained. -/
theorem p31 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (a : Aspects p topic) :
    ∃ g, I.Root f g ∧ II.Adequate (II.essenceView i) ∧
      (∀ s, Timeless o (mind s).mind ∧ fromSource d g (mind s).body (coreView d mind s) ∧
        ∀ knows : X → Prop, knows (mind s).body →
          (∀ x y, knows x → f.needs x y → knows y) →
          knows g ∧ f.inside (mind s).mind g ∧ f.needs (mind s).body g) ∧
      (∀ k, (representedLaw d mind story topic g (fun _ _ => True) k ↔
          insight d topic i a g (coreView d mind) k) ∧
        (representedLaw d mind story topic g (fun _ _ => True) k ↔
          explainedBy (coreView d mind) (fun s => d.essence (topic k s)))) ∧
      (∀ k, inExercise d mind topic k → insight d topic i a g (coreView d mind) k) ∧
      (∀ k, (∃ s u, d.essence (topic k s) ≠ d.essence (topic k u)) →
        ¬ byDuration mind story (fun _ _ => True) (fun s => d.essence (topic k s))) ∧
      ∀ {J B : Type} (choose : J → K),
        (∀ j, representedLaw d mind story topic g (fun _ _ => True) (choose j)) →
        ∀ read : (J → N) → B, explainedBy (coreView d mind)
          (fun s => read (fun j => d.essence (topic (choose j) s))) := by
  obtain ⟨g,r,_,_,_,clear,_⟩ := II.essenceReport b.ground i
  have common := commonAbsence mind story b.ground.cognition
  have result := intuitionIff d mind story topic b unique a r common
  refine ⟨g,r,clear,?_,result,?_,?_,?_⟩
  · intro s
    obtain ⟨z,rz,_,fixed,source⟩ := formalSource d b.ground b.real (mind s)
    rw [r.1.2 z rz.1.1.1] at source
    refine ⟨fixed,source,fun knows body closed => ?_⟩
    obtain ⟨y,ry,knowsG,inside,needs⟩ := p30 b.ground (mind s) knows body closed
    rw [r.1.2 y ry.1.1.1] at knowsG inside needs
    exact ⟨knowsG,inside,needs⟩
  · intro k arose
    apply (result k).1.mp
    apply (result k).2.mpr
    apply (explanationIff _ _ (d.essence g)).mpr
    exact fun _ _ same => congrArg d.essence (exercisedTopic d mind topic b arose _ _ same)
  · rintro k ⟨s,u,diff⟩ only
    exact diff ((p29 d mind story b common _).2.mp only s u)
  · intro J B choose all read
    apply (explanationIff _ _ (read (fun _ => d.essence g))).mpr
    apply II.functionalReport _ (fun j s => d.essence (topic (choose j) s)) read
    intro j
    exact ((result (choose j)).1.mp (all j)).2.2.2.2

end Ethica.Proofs.V
