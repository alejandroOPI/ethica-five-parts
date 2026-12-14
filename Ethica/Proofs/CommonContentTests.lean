import Ethica.Proofs.CommonContent
import Ethica.Proofs.EqualOmissionsTests

namespace Ethica.Proofs.IV.CommonContentTests

open I II II.DurationKnowledge II.DurationKnowledgeTests II.UniversalKnowledge
open CommonContent HighestUnderstanding EqualOmissions

def read (u : Bool) : Nat → Nat := if u then id else fun _ => 0

def player (u : Bool) := viewer (read u) 0

def audience (u : Bool) : BodyEvidence (player u) powers account 4 Unit :=
  evidence (read u) 0

def content (z a : Nat) := z = 0 ∧ frame.has 0 a

theorem witness (u : Bool) : (player u).sees 12 := by
  obtain ⟨e,⟨_,eq⟩,seen⟩ := (evidence (read u) 0).felt
  subst e
  exact seen

/-- Agreement about the divine content survives the removal
of distinctions about duration from one player's evidence. -/
theorem difference :
    enjoy player (fun _ y => y = 12) content (fun _ => 12) ∧
    KnowsDuration clock ((player true).view 15) 4 (true,0) ∧
    ¬ KnowsDuration clock ((player false).view 15) 4 (true,0) ∧
    ∀ u, indispensable (player u) 0 ∧ ¬ (player u).sees (ideas.idea 0) := by
  obtain ⟨g,root,_,_,_,_,all⟩ := p36 ground powers audience
  have eq : g = 0 := (root.1.2 0 Witness.sub).symm
  subst g
  refine ⟨?_,(forecastIff (read true) 0).mpr (fun _ same => same),
    fun knows => Nat.zero_ne_one ((forecastIff (read false) 0).mp knows 1 rfl),?_⟩
  · intro u
    obtain ⟨a,b⟩ := anySource ground powers audience root u (witness u)
    exact ⟨rfl,witness u,a.trans b,b⟩
  intro u
  exact ⟨((all u).2.1 0).mpr rfl,(all u).1⟩

/-- Allow both readers the same perception, then require distinct
tokens from that same singleton inventory. -/
theorem exclusive :
    (∃ pick, enjoy player (fun _ y => y = 12) content pick) ∧
    ¬ ∃ pick, enjoy player (fun _ y => y = 12) content pick ∧
      pick true ≠ pick false := by
  refine ⟨⟨_,difference.1⟩,?_⟩
  rintro ⟨pick,available,apart⟩
  exact apart ((available true).1.trans (available false).1.symm)

theorem rational :
    greatest ideas HighestUnderstandingTests.carrier ConsequentIdeasTests.facts 0 ∧
    indispensable ConstitutiveAnswerTests.observer 0 ∧
    ∀ u, understood (player u) = understood ConstitutiveAnswerTests.observer := by
  refine ⟨EqualOmissionsTests.separate.2.1,EqualOmissionsTests.separate.2.2.2.2.1,?_⟩
  intro u
  exact (difference.1 u).2.2.2.trans
    ((difference.1 u).2.2.1.symm.trans HighestUnderstandingTests.mind.2.2.1)

end Ethica.Proofs.IV.CommonContentTests
