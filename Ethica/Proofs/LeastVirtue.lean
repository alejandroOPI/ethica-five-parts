import Ethica.Proofs.Extremes
import Ethica.Proofs.VirtueKnowledge

namespace Ethica.Proofs.IV

open PartIII VirtueKnowledge

variable {X S Act A W H Rule N T O U V : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : III.Life world S Act} (d : III.Dynamics l o N)

namespace VirtueKnowledge

variable (who : T → X) (c : Option X)

/-- A fixed contribution is available even from a report
that does not distinguish any of the possible cases. -/
def fixed := ∀ u v, profile d (who u) c = profile d (who v) c

/-- Compare sets of settings in which one can act from virtue.
Keep the agent, its contributions and the comparison class fixed.
A minimum permits only exercises available under every practical
report about those same contributions. -/
def least (s : T) (j : Option X → II.Judgment T U Act) :=
  ∀ k, Virtuous d (who s) k (j k) →
    ∀ {Z : Type} (m : II.Judgment T Z Act), Answers d who k m → Virtuous d (who s) k m

def blind (s : T) : II.Judgment T Unit Act where
  signal _ := ()
  reality t := profile d (who t) c
  interpret _ := profile d (who s) c
  supported _ := ⟨s,rfl,rfl⟩

theorem unavoidable (b : III.Embodiment l o p) (s : T)
    (constant : fixed d who c) (m : II.Judgment T U Act) (answer : Answers d who c m) :
    Virtuous d (who s) c m := by
  have eq := (answersIff d b who c m).mp answer
  have keep := ((III.contribution d b (who s) c (profile d (who s) c)).mpr rfl).2
  apply (rationalSurvival l m _ _).mpr
  exact ⟨fun u v _ => (eq u).trans ((constant u v).trans (eq v).symm),keep⟩

theorem minimumIff (b : III.Embodiment l o p) (s : T)
    (j : Option X → II.Judgment T U Act) :
    least d who s j ↔ ∀ k, Virtuous d (who s) k (j k) → fixed d who k := by
  constructor
  · intro low k active u v
    have answer := (answersIff d b who k (blind d who k s)).mpr (fun _ => rfl)
    exact ((rationalSurvival l _ _ _).mp (low k active _ answer)).1 u v rfl
  · intro const k act _ m answer
    exact unavoidable d who k b s (const k act) m answer

variable (r : Ranking V) (self : II.Judgment T O V) (s : T)

/-- A variable contribution need only settle one nonconstant
increasing question about the power being estimated, within the
situations still open to the subject. -/
def revealsTest :=
  ∃ q, r.test q ∧ ∀ t, self.signal s = self.signal t →
    profile d (who s) c = profile d (who t) c → (q (self.reality t) ↔ q (self.reality s))

theorem conflictIff (b : III.Embodiment l o p)
    (j : Option X → II.Judgment T U Act) (answers : ∀ k, Answers d who k (j k)) :
    least d who s j ↔ ∀ k, ¬ fixed d who k →
      ∃ u v, (j k).signal u = (j k).signal v ∧ profile d (who u) k ≠ profile d (who v) k := by
  rw [minimumIff d who b s j]
  constructor
  · intro low k varies
    apply Classical.byContradiction
    intro no
    have eq := (answersIff d b who k _).mp (answers k)
    have safe := ((III.contribution d b (who s) k (profile d (who s) k)).mpr rfl).2
    apply varies
    apply low k
    apply (rationalSurvival l _ _ _).mpr
    refine ⟨fun u v same => ?_,safe⟩
    rw [eq,eq]
    exact Classical.byContradiction fun ne => no ⟨u,v,same,ne⟩
  · intro conflicts k active
    apply Classical.byContradiction
    intro notFixed
    obtain ⟨u,v,same,ne⟩ := conflicts k notFixed
    have eq := (answersIff d b who k _).mp (answers k)
    exact ne ((eq u).symm.trans ((((rationalSurvival l _ _ _).mp active).1 u v same).trans (eq v)))

end VirtueKnowledge

/-- IV.56. An extreme self-assessment disables every contribution
sensitive to one of the missed distinctions. If these include all
variable contributions the set of virtuous exercises is least.
It need not be empty. -/
theorem p56 (b : III.Embodiment l o p) (who : T → X)
    (r : Ranking V) (self : II.Judgment T O V) (s : T) {love sadness : Prop}
    (excess : r.extreme (self.reality s) (self.interpret (self.signal s)) love sadness)
    (j : Option X → II.Judgment T U Act)
    (common : ∀ k t, self.signal s = self.signal t → (j k).signal s = (j k).signal t)
    (answers : ∀ k, Answers d who k (j k)) :
    (∀ k, revealsTest d who k r self s → ¬ Virtuous d (who s) k (j k)) ∧
    ((∀ k, ¬ fixed d who k → revealsTest d who k r self s) → least d who s j) ∧
    (Measures d self who s → ∃ k, ¬ Virtuous d (who s) k (j k)) := by
  obtain ⟨_,_,miss,unclear,_⟩ := p55 r self s excess
  have blocks (k) (sensitive : revealsTest d who k r self s) :
      ¬ Virtuous d (who s) k (j k) := by
    obtain ⟨q,test,reads⟩ := sensitive
    obtain ⟨t,same,diff⟩ := miss q test
    exact noVirtueOfPair d b who k _ s t (answers k) (common k t same)
      (fun eq => diff (reads t same eq))
  refine ⟨blocks,fun scope => (minimumIff d who b s j).mpr fun k act =>
    Classical.byContradiction fun ne => blocks k (scope k ne) act,?_⟩
  exact fun measure => someFailure d b self who j s common answers measure unclear

end Ethica.Proofs.IV
