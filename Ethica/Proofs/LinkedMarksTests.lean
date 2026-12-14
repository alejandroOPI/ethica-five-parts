import Ethica.Proofs.LinkedMarks
import Ethica.Proofs.SharedPreferenceTests

namespace Ethica.Proofs.III.LinkedMarksTests

open LinkedMarks SharedPreferenceTests SharedPreferenceTests.Mark
open ApprovalEffortTests (audience regard)

noncomputable section

/-- A single photograph supplies both the face and the tune.
The room has an independent support. -/
def photograph (k : Mark) (u : Bool) := (k = room ↔ u = false)

theorem common (b : Bool) :
    (record false).firmer (first b b) (after b b b) ∧
    ¬ firmer (record false) photograph (first b b) (after b b b) := by
  refine ⟨(together b).1,?_⟩
  intro gain
  have independent := ((report (record false) photograph (audience b)
    (regard b) (audience b).names (first b b) 1).mp gain).2.2
  refine independent ⟨0,⟨rfl,rfl⟩,preserved false 0 (by decide),?_⟩
  rintro (_|_) _
  · exact ⟨room,.inl rfl,⟨fun _ => rfl,fun _ => rfl⟩⟩
  exact ⟨face,.inr (.inr ⟨by decide,rfl⟩),by simp [photograph]⟩

/-- The tune is also inscribed separately on the score. Losing
the score suffices for forgetting it, although loss of the picture
still takes the face and the tune together. -/
def withScore (k : Mark) (u : Option Bool) :=
  match u with
  | none => k = tune
  | some i => photograph k i

theorem separateScore (b : Bool) :
    firmer (record false) withScore (first b b) (after b b b) ∧
    ¬ (∀ lost, ∃ gone, erased withScore gone = lost) := by
  constructor
  · apply (report (record false) withScore (audience b) (regard b)
      (audience b).names (first b b) 1).mpr
    refine ⟨named b,preserved false 1 (by decide),?_⟩
    rintro ⟨s,⟨_,rfl⟩,_,sub⟩
    obtain ⟨k,mem,eq⟩ := sub none ⟨tune,.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
    change k = tune at eq
    subst k
    simp [SharedPreference.Memory.needs,record] at mem
  intro all
  obtain ⟨u,faceNeeds,only⟩ := (privateIff withScore).mp all face
  have same : tune = face := only tune (by
    cases u with
    | none => exact rfl
    | some i => simpa [withScore,photograph] using faceNeeds)
  cases same

end
end Ethica.Proofs.III.LinkedMarksTests
