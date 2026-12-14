import Ethica.Proofs.AwarenessTests
import Ethica.Proofs.Imagination

namespace Ethica.Proofs.III.StrivingTests

open V Image

def alone : Image Claim := can (observer.mind, none)
def together : Image Claim := can (observer.mind, some 2)
def rival : Image Claim := can (2, none)
def options := both alone (either rival together)

def agenda (u : Image Claim) := u = alone ∨ u = options

theorem constructive :
    agenda options ∧ ¬ agenda rival ∧
    ∀ u, agenda u → Plan play (play.essence observer.mind) u ∧
      Image.affirms (repertoire play (play.essence observer.mind)) u := by
  refine ⟨Or.inr rfl, ?_, positivePursuit play laws observer.mind agenda ?_ ?_⟩
  · rintro (h | h) <;> cases h
  · rintro _ (rfl | rfl)
    · exact True.intro
    · exact ⟨True.intro, True.intro, True.intro⟩
  · intro u h
    refine ⟨_, (strivingProfile play laws observer.mind _).mpr rfl, ?_⟩
    rcases h with rfl | rfl
    · exact .attempt none
    · exact .pair (.attempt none) (.right (.attempt (some 2)))

/-- Positivity alone permits a rival's act. -/
theorem wrongAgent :
    rival.positive ∧ ¬ Motivated play observer.mind rival ∧
      ¬ Image.affirms (repertoire play (play.essence observer.mind)) rival := by
  have no : ¬ Image.affirms (repertoire play (play.essence observer.mind)) rival := by
    rintro ⟨⟨c,h⟩, _⟩
    cases h
  exact ⟨True.intro, fun m => no ((motivationIff play laws _ (u := rival) True.intro).mp m), no⟩

/-- One executable alternative suffices for planning. An idle denial
in the other branch can make the image true even with no power. -/
theorem idleDenial :
    let u := either alone (deny rival)
    Motivated play observer.mind u ∧ ¬ u.positive ∧
      ¬ Image.affirms (repertoire play (play.essence observer.mind)) u := by
  exact ⟨⟨_, (strivingProfile play laws observer.mind _).mpr rfl, .left (.attempt none)⟩,
    fun pos => pos.2, fun yes => yes.2.1 (Or.inr id)⟩

end Ethica.Proofs.III.StrivingTests
