import Ethica.Proofs.EqualOmissions
import Ethica.Proofs.JointTrials

namespace Ethica.Proofs.IV

open I II II.UniversalKnowledge II.EssentialKnowledge HighestUnderstanding EqualOmissions

variable {X A W O K P : Type} {f : Frame X A W} {p : Production f}
  {i : Ideas f} {people : P → Observer i O}
  {r : P → CausalAccount f} {body : P → X}

namespace CommonContent

/-- Each reader has a local source for the same content. -/
def enjoy (people : P → Observer i O) (access : P → X → Prop)
    (content : X → A → Prop) (pick : P → X) :=
  ∀ u, access u (pick u) ∧ (people u).sees (pick u) ∧
    recover (graph i (pick u)) = content ∧ understood (people u) = content

theorem anySource (h : Ground f) (p : Production f)
    (ev : ∀ u, BodyEvidence (people u) p (r u) (body u) K)
    {g : X} (root : Root f g) (u : P) {y : X} (seen : (people u).sees y) :
    recover (A := A) (graph i y) = understood (people u) ∧
    understood (people u) = fun z a => z = g ∧ f.has g a := by
  obtain ⟨z,rz,_,_,_,all⟩ := II.p47 h p i
  have same := root.1.2 _ rz.1.1.1
  subst z
  obtain ⟨_,_,read,fromIdea,_⟩ := all (ev u)
  exact ⟨fromIdea y seen,funext fun x => funext fun a => propext (read x a)⟩

/-- Under the common rule, a joint choice remains possible
exactly when each person has some accessible perception. -/
theorem possible (h : Ground f) (p : Production f)
    (ev : ∀ u, BodyEvidence (people u) p (r u) (body u) K)
    {g : X} (root : Root f g) (access : P → X → Prop) :
    (∃ pick, enjoy people access (fun z a => z = g ∧ f.has g a) pick) ↔
      ∀ u, ∃ y, access u y ∧ (people u).sees y := by
  constructor
  · exact fun ⟨pick,all⟩ u => ⟨pick u,(all u).1,(all u).2.1⟩
  intro each
  refine ⟨fun u => Classical.choose (each u),fun u => ?_⟩
  obtain ⟨allowed,seen⟩ := Classical.choose_spec (each u)
  obtain ⟨read,content⟩ := anySource h p ev root u seen
  exact ⟨allowed,seen,read.trans content,content⟩

/-- Agreement concerns even independently varying local perceptions.
One person's choice need not have any effect on the other's evidence. -/
theorem varying (h : Ground f) (p : Production f)
    (ev : ∀ u, BodyEvidence (people u) p (r u) (body u) K)
    {g : X} (root : Root f g) (u v : P) :
    JointTrials.matchOn (fun y z => (people u).sees y ∧ (people v).sees z)
      (fun y => recover (A := A) (graph i y)) (fun z => recover (A := A) (graph i z)) := by
  intro y z pair
  obtain ⟨a,b⟩ := anySource h p ev root u pair.1
  obtain ⟨c,d⟩ := anySource h p ev root v pair.2
  exact (a.trans b).trans (c.trans d).symm

end CommonContent

open CommonContent

/-- IV.36. Each human mind has access to the very same content,
independently of which of its perceptions we use. At every mind
it is the unique indispensable object, and a maximum under the
IV.28 omission test for *any* stock of perceived common notions.
No claim of equal degrees of joy is needed for equal possession. -/
theorem p36 (h : Ground f) (p : Production f)
    (ev : ∀ u, BodyEvidence (people u) p (r u) (body u) K) :
    ∃ g, Root f g ∧ Necessary f g ∧ InfiniteInKind f g ∧
      (∃ pick, enjoy people (fun _ _ => True) (fun z a => z = g ∧ f.has g a) pick) ∧
      (∀ u v, JointTrials.matchOn (fun y z => (people u).sees y ∧ (people v).sees z)
        (fun y => recover (A := A) (graph i y)) (fun z => recover (A := A) (graph i z))) ∧
      ∀ u, ¬ (people u).sees (i.idea g) ∧
        (∀ x, indispensable (people u) x ↔ x = g) ∧
        ∀ {J G : Type} (carrier : J → X) (stock : J → W → G),
          (∀ j, source (people u) (carrier j) (stock j)) → greatest i carrier stock g := by
  obtain ⟨g,root,need,inf,_,all⟩ := II.p47 h p i
  refine ⟨g,root,need,inf,(possible h p ev root _).mpr ?_,varying h p ev root,?_⟩
  · intro u
    obtain ⟨_,⟨e,_,seen,_⟩,_⟩ := all (ev u)
    exact ⟨_,trivial,seen⟩
  intro u
  obtain ⟨_,_,read,_,_,_,absent⟩ := all (ev u)
  have divine : known (people u) g := .inr
    ⟨i.thought,(read _ _).mpr ⟨rfl,root.1.1.2.1 _⟩⟩
  refine ⟨absent,fun x => ⟨?_,?_⟩,?_⟩
  · intro test
    rcases test.2 g divine with eq | need
    · exact eq.symm
    exact root.1.1.1.2 _ need
  · rintro rfl
    exact ⟨divine,fun y _ => (root.2 y).2.1⟩
  intro J G carrier stock original
  obtain ⟨z,rz,_,_,_,_,top,_⟩ := distinguish h p (ev u) original
  exact (root.1.2 _ rz.1.1.1) ▸ top

end Ethica.Proofs.IV
