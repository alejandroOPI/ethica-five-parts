import Ethica.Proofs.FeltIncapacity
import Ethica.Proofs.SustainingPowerTests
import Ethica.Proofs.SelfAppraisalTests

namespace Ethica.Proofs.III.FeltIncapacityTests

open I II PartII PartIII Affect ImaginedAffection HelpfulImageTests
open StrengthOfDesire StrengthOfDesire.Circuit StrengthOfDesireTests
open SustainingPower SustainingPowerTests FeltIncapacity

def key : Test Nat Nat := .feature 11

private theorem marked : signature ideas 3 key :=
  ⟨2,by simp [IdeaOrder,ideas.faithful,frame,edge],.inr rfl⟩

private theorem link : engaged circuit (signature ideas) key 2 6 := by
  rintro z hit ⟨w,req,mark⟩
  change w + 10 = 0 ∨ w + 10 = 11 + 1 at mark
  have val : w = 2 := by omega
  subst w
  simp [IdeaOrder,ideas.faithful,frame,edge] at req
  have eq : z = 4 := by
    rcases req with rfl|rfl
    · exact (show False by exact (by decide : stage 2 ≠ .encounter) hit.2.2).elim
    · rfl
  subst z
  exact ⟨rfl,.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩

private theorem noSix : ¬ body d account panel 3 6 :=
  fun h => (by decide : (6 : Nat) ≠ 5) ((at3 6).mp h)

theorem checkedLoss :
    Imagery.presents d 1 (signature ideas) excludes 1 3 3 2 ∧
    imageEffort 3 ∧ supported 3 ∧ ¬ engaged circuit (signature ideas) key 3 6 ∧
    inability circuit 3 6 ∧ circuit.calls 2 3 false 6 ∧
    replies circuit 2 14 true True ∧ ¬ replies circuit 3 14 true True ∧
    (mind d account panel 2 16 ∧ ¬ mind d account panel 3 16) ∧
    moreWays (mind d account panel 3) (mind d account panel 2) := by
  have seen := (inabilityIff circuit (good 3 (by decide)) (.inr (rfl : 6 = 6))).mpr noSix
  obtain ⟨effort,yes,_⟩ := still 3 (by decide)
  have no : ¬ engaged circuit (signature ideas) key 3 6 := by
    intro active
    have can := earlier circuit (good 3 (by decide)) (.inr rfl) effort marked active
    exact seen.2 can.1
  exact ⟨image 3 (by decide),effort,yes,no,seen,III.p55 circuit
    (good 2 (by decide)) (good 3 (by decide)) (.inr rfl) (still 2 (by decide)).1
    marked link seen cap3 grow32⟩

theorem unmatched :
    moreWays (fun y => mind d account panel 3 y ∧ ¬ mind d account panel 2 y)
      (fun y => mind d account panel 2 y ∧ ¬ mind d account panel 3 y) :=
  (balance circuit (good 2 (by decide)) (good 3 (by decide)) mental2 mental3).mp more32

/-- Compare fatigue with a trial in which only exercise 5
returns. Both reports about 6 remain negative. -/
theorem recovery :
    inability circuit 4 6 ∧ inability circuit 3 6 ∧ imageEffort 4 ∧ imageEffort 3 ∧
    ¬ circuit.calls 4 3 false 6 ∧ moreWays (mind d account panel 4) (mind d account panel 3) ∧
    ¬ moreWays (mind d account panel 3) (mind d account panel 4) := by
  have before := good 4 (by decide)
  have now := good 3 (by decide)
  have check : panel 6 := .inr rfl
  exact ⟨(inabilityIff circuit before check).mpr (at4 6),
    (inabilityIff circuit now check).mpr noSix,fatigue.1,(still 3 (by decide)).1,
    fun call => at4 6 (((circuit.response before check true).mp call.1).mpr rfl),
    more43,mt (PerceptualCounts.moreWaysIff mental3 mental4).mp (by decide)⟩

/-- In chronological order the report can also recur without any
change on the panel. No reversal of trial order is needed. -/
theorem persistent :
    inability circuit 4 6 ∧ inability circuit 5 6 ∧ imageEffort 5 ∧
    ¬ moreWays (mind d account panel 5) (mind d account panel 4) := by
  have five := good 5 (by decide)
  have missing : ¬ body d account panel 5 6 := at4 6
  have same : Capacity (mind d account panel 5) 0 := mental4
  exact ⟨recovery.1,(inabilityIff circuit five (.inr rfl)).mpr missing,
    (still 5 (by decide)).1,mt (PerceptualCounts.moreWaysIff same mental4).mp (by decide)⟩

open SelfAppraisalTests (mine felt control regret)
open FellowFeelingTests (build)

abbrev blame := SelfAppraisal.credits avoids mine (felt false) (build false) (control false)

private theorem gate {n target : Nat} (trial : circuit.Trial n)
    (result : ∀ z, body d account panel n z ↔ z = 5 ∧ z ≠ target)
    (z : Nat) (check : panel z) :
    inputOn circuit n z ↔ inputOn circuit 3 z ∧ ¬ (z = target ∧ blame) := by
  rw [onIff circuit trial check,onIff circuit (good 3 (by decide)) check,result,at3]
  exact and_congr_right fun _ => not_congr (and_iff_left regret).symm

/-- Couple the same attributed sadness from III.30 to two
different exercises. Only sensitivity at 5 can deepen the loss.
The two accounts are related by the displayed rule on inputs. -/
theorem criticism :
    blame ∧
    (∀ z, panel z → (inputOn circuit 4 z ↔ inputOn circuit 3 z ∧ ¬ (z = 5 ∧ blame))) ∧
    (∀ z, panel z → (inputOn circuit 3 z ↔ inputOn circuit 3 z ∧ ¬ (z = 6 ∧ blame))) ∧
    (∃ z, z = 5 ∧ circuit.known 3 z true ∧ panel z) ∧
    ¬ (∃ z, z = 6 ∧ circuit.known 3 z true ∧ panel z) := by
  have quiet := good 3 (by decide)
  have heard := good 4 (by decide)
  have fresh := gate (target := 5) heard (fun z =>
    iff_of_false (at4 z) (fun h => h.2 h.1))
  have overlap := gate (target := 6) quiet (fun z =>
    (at3 z).trans ⟨fun eq => ⟨eq,by omega⟩,And.left⟩)
  exact ⟨regret,fresh,overlap,
    (censure circuit (· = 5) quiet heard mental3 mental4 (start := 2) (by decide)
      regret fresh).mp (by decide),
    mt (censure circuit (· = 6) quiet quiet mental3 mental3 (start := 2) (by decide)
      regret overlap).mpr (by decide)⟩

end Ethica.Proofs.III.FeltIncapacityTests
