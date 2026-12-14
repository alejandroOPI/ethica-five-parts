import Ethica.Proofs.AppraisalRange
import Ethica.Proofs.LeastVirtue

namespace Ethica.Proofs.IV.VirtueKnowledge

open PartIII SelfError

variable {X S Act A W H Rule N T O U : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : III.Life world S Act} (d : III.Dynamics l o N)
  (b : III.Embodiment l o p) (who : T → X)
  (self : II.Judgment T O Nat) (s : T)

include b in
/-- An alternative to requiring each exercise to reveal an increasing
test. Allow even a response specific to a middle rank. If every rank
remains possible, any active contribution determined by rank must
be constant on the whole comparison class. -/
theorem leastWithoutGaps (cap : Nat) (bound : ∀ t, self.reality t ≤ cap)
    {love sadness : Prop}
    (excess : (Ranking.capped cap).extreme (self.reality s) (estimate self s) love sadness)
    (interval : noGaps self s)
    (determines : ∀ u v, self.reality u = self.reality v → profile d (who u) = profile d (who v))
    (j : Option X → II.Judgment T U Act)
    (common : ∀ k t, self.signal s = self.signal t → (j k).signal s = (j k).signal t)
    (answers : ∀ k, Answers d who k (j k)) :
    least d who s j := by
  have all := (allLevels self s).mp
    ((Ranking.fullIgnorance self s cap bound excess).2.mpr interval)
  apply (minimumIff d who b s j).mpr
  intro k active
  have same (u) : profile d (who s) k = profile d (who u) k := by
    obtain ⟨t,agree,level⟩ := all u
    exact (knowsContribution d b who k _ s t (answers k) (common k t agree.symm) active).trans
      (congrFun (determines t u level) k)
  exact fun u v => (same u).symm.trans (same v)

end Ethica.Proofs.IV.VirtueKnowledge
