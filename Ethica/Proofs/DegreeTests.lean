import Ethica.Proofs.Degree
import Ethica.Proofs.BodilyKindsTests

namespace Ethica.Proofs.III.DegreeTests

open BodilyKindsTests Encounters
noncomputable section

/-- One recipient gains under either cue. The other loses under
either cue. The objects still share only the first mark. -/
def both (b x t : Bool) : ProbeTrial where
  d := { scene true b x t with own := body b x b }
  cue := ()
  isolated := by rintro _ _; exact Subsingleton.elim (α := Unit) _ _
  specific := (BodilyKindsTests.probe true b x t).specific

def panel : Encounters Bool Bool Bool where
  trial := both
  mark := feature
  power b _ up := up = b
  sameMark := shown true
  samePower := by
    intro b x t up
    simp only [ProbeTrial.capacity,both,scene,Disposition.number,body,scaleFor,
      ite_true,ite_false]
    cases t <;> cases b <;> cases up <;> decide

/-- Both objects identify the two dispositions. Only the one
with both marks preserves their distance for every weighting. -/
theorem classAndDegree (x : Bool) (weight : Bool → Nat) :
    Matching panel.power (fun b => panel.feeling b x) ∧
    (distance weight (panel.feeling false x) (panel.feeling true x) [false,true] =
      distance weight (panel.power false) (panel.power true) [false,true] ↔ x = true) := by
  have diff (t : Bool) : panel.power false t ≠ panel.power true t := by
    intro eq
    have h := congrFun eq true
    simp [panel] at h
  constructor
  · apply (classifiedPeople panel x).2.mpr
    intro b c ne
    exact ⟨false,Or.inl rfl,fun eq => ne (funext fun _ => eq)⟩
  · rw [(panel.degree x false true weight [false,true]).2]
    exact ⟨fun h => (h true (by simp) (diff true)).resolve_left (by decide),
      fun yes _ _ _ => Or.inr yes⟩

end
end Ethica.Proofs.III.DegreeTests
