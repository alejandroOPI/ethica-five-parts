import Ethica.Proofs.Renewal
import Ethica.Proofs.ReflectionTests
import Ethica.Proofs.WillTests

namespace Ethica.Proofs.V.ReferenceTests

open I I.Witness II.Tests III.StrivingTests

theorem prior : ¬ III.knows III.blank experience.here (fun t => experience.live t observer.mind) :=
  fun knows => Bool.false_ne_true (knows (false,false) rfl)

theorem basic : Root frame 0 := by
  obtain ⟨g,rootG⟩ := root ground
  rwa [← only rootG.1.1.1]

theorem conscious :
    refers presentation (study observer) 2 0 ∧
    ¬ refers presentation observer.sees 2 0 ∧ frame.cause 0 2 := by
  obtain ⟨g,r,_,all⟩ := p14 experience ground production ⟨2,rfl⟩
  rw [only r.1.1.1] at all
  exact ⟨(all 2 rfl).1,fun h => noExplicitConcept.2.2.2.2.2.1 ⟨0,basic,h.2.2.1⟩,Or.inl rfl⟩

theorem clearer :
    love experience id III.blank reflected (study observer) 2 0 ∧
    stronger experience id III.blank reflected id (study observer) 2 0 ∧
    ¬ love experience id III.blank reflected observer.sees 2 0 ∧
    ¬ love experience id reflected reflected (study observer) 2 0 := by
  obtain ⟨g,r,all⟩ := p15 (U := TestCase) experience id ground production corresponds
    localEvidence canRemove (fun _ _ eq => congrArg reflected eq)
    III.blank (fun _ _ _ => rfl) prior ⟨2,rfl⟩
  rw [only r.1.1.1] at all
  have present := all 2 rfl
  have split : ∃ t, reflected experience.here = reflected t ∧ id experience.here ≠ id t :=
    ⟨(true,true),rfl,(by decide : (true,false) ≠ (true,true))⟩
  refine ⟨present.1,(present.2 id (fun _ _ eq => congrArg reflected eq)
    (fun _ _ eq => eq) split).2,?_, fun yes => sharperView.2.2.1 yes.1⟩
  rintro ⟨_,_,_,_,_,link⟩
  exact conscious.2.1 link

noncomputable def light := vivid experience id III.blank 2 0 (review presentation)

theorem renewalTest :
    chief light ∧ renewal experience id III.blank 2 0 (review presentation) 5 ∧
    ¬ chief (vivid experience id III.blank 2 0 (fun _ => observer.sees)) ∧
    ∀ days, visits light days = visits (fun _ => true) days := by
  obtain ⟨g,r,_,all⟩ := p16 experience id III.blank ground production corresponds
    localEvidence canRemove (fun _ _ eq => congrArg reflected eq) (fun _ _ _ => rfl)
    prior (a := 2) rfl
  rw [only r.1.1.1] at all
  have on := (chiefIff light).mp all
  exact ⟨all,(vividIff _ _ _ _ _ _ _).mp (on 5),
    fun rival => conscious.2.1 ((recallCriterion _ _ _ ground basic clearer.1 _).mp rival 2),
    fun days => Nat.le_antisymm (coverage _ _ days (fun _ _ => rfl)).1 (all days _)⟩

end Ethica.Proofs.V.ReferenceTests
