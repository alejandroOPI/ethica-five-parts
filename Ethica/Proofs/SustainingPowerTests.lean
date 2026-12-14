import Ethica.Proofs.SustainingPower
import Ethica.Proofs.PursuingImagesTests
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.III.SustainingPowerTests

open I II PartII PartIII AwareEffort Sustaining PursuingImages PowerVariation HelpfulImage
open SustainingPower StrengthOfDesire StrengthOfDesire.Circuit

section

open PursuingImagesTests
open DurationKnowledgeTests (frame ground)
open ExternalDurationTests (history mechanism)
open ExternalDestructionTests (start)
open AwareEffortTests (loop out laws sync)
open ActualEssence (striving feeds)

private theorem noReturn : ¬ Path (Link loop) 14 15 := by
  have step {x y : Nat} (edge : Link loop x y) (small : x ≤ 14) : y ≤ 14 := by
    rcases edge.2.2.1 with ⟨_,eq⟩|⟨rfl,rfl⟩
    · change x = (if y ≤ 2 then 3-y else y+1) at eq
      split at eq <;> omega
    omega
  have limit {x y : Nat} (path : Path (Link loop) x y) (small : x ≤ 14) : y ≤ 14 := by
    induction path with
    | edge link => exact step link small
    | step link _ ih => exact ih (step link small)
  exact fun path => absurd (limit path (Nat.le_refl _)) (by decide)

abbrev work := striving loop history mechanism out 15 start

/-- Acknowledging an image's support does not require identifying
all the outputs with striving. The output numbered 2 goes to 14
and cannot return. -/
theorem sideEffect :
    pursuit (d true true) loop history mechanism out marks 3 0 ∧
    affirms (d true true) loop marks 3 0 work ∧
    ∃ a, history.acts start 15 a ∧
      affirms (d true true) loop marks 3 0
        (ActualEssence.marks mechanism out (fun _ => True) 15 a) ∧
      ActualEssence.marks mechanism out (fun _ => True) 15 a ≠ work := by
  have dates : IdeaEvents.agrees (ideas true) 4 := by
    intro v
    change 15 = 0 ∨ v.1 = true ↔ 4 = 0 ∨ v.1 = true
    simp
  obtain ⟨_,_,a,act,_,_,full,first,second⟩ :=
    III.p54 (e := 3) (tests := marks) (d true true) (display true) ground
      operation laws sync (ev true true) rfl dates ⟨(),rfl⟩
  have tries := effort true
  exact ⟨tries,first.mp tries,a,act,second.mp tries,
    fun eq => noReturn (full.mp eq 2 14 rfl).2⟩

theorem unmarked :
    pursuit (d true true) loop history mechanism out (fun _ (_ : Unit) => False) 3 0 ∧
    ¬ affirms (d true true) loop (fun _ (_ : Unit) => False) 3 0 work :=
  ⟨fun _ no => no.elim,fun yes => yes.2.1 (fun _ no => no.elim)⟩

theorem appearance :
    Imagery.presents (d false true) 4 marks quiet 0 3 0 2 ∧
    moreWays (thinking (before false) account panel)
      (thinking (atTime (d false true) 0) account panel) ∧
    ¬ affirms (d false true) loop marks 3 0 work := by
  obtain ⟨_,_,_,_,_,test,_⟩ := SustainingPower.profile (d := d false true) (n := 0) (e := 3) (tests := marks) ground operation
    laws (aware false true) ⟨(),rfl⟩
  exact ⟨bypass.1,bypass.2.1,mt test.mpr bypass.2.2.2.1⟩

end

open HelpfulImageTests ImaginedAffection
open StrengthOfDesireTests (circuit at4 more42 patternAt)
open SupportForImagesTests (partner)

abbrev imageEffort (n) :=
  pursuit d circuit.q circuit.t circuit.m circuit.out (signature ideas) 3 n
abbrev supported (n) := affirms d circuit.q (signature ideas) 3 n (replies circuit n)

theorem still (n : Nat) (later : 2 ≤ n) :
    imageEffort n ∧ supported n ∧
    ∃ a, circuit.t.acts (d.date n) 11 a ∧
      ActualEssence.marks circuit.m circuit.out (fun _ => True) 11 a = replies circuit n := by
  have trial := StrengthOfDesireTests.good n later
  have ev : d.event n 1 4 := ⟨rfl,.inr (.inl rfl),patternAt n later⟩
  have here : circuit.q.present 11 (d.date n) 0 := ⟨.inl rfl,rfl,patternAt n later⟩
  have via := circuit.via 6 (.inr rfl)
  have work := (onRoute circuit.ground circuit.op circuit.law.returning via here).1
  have effort : imageEffort n := by
    intro test key
    have same : signature ideas 4 test := by
      obtain ⟨x,req,yes⟩ := key
      refine ⟨x,?_,yes⟩
      simp only [IdeaOrder,ideas.faithful] at req ⊢
      simpa [frame,edge] using req
    exact ⟨4,ev,same,14,circuit.wire 6,via,.inl rfl,via.1.2,work⟩
  obtain ⟨_,_,_,_,_,_,mark,_⟩ := image n later
  obtain ⟨_,a,act,_,_,all,_⟩ := III.p7 ground circuit.op circuit.law.dates
    circuit.law.supply (circuit.law.needed.withdrawal circuit.law.supply circuit.law.own) circuit.out
    (fun y via => circuit.law.register y via.1) here
  refine ⟨effort,(circuitProfile circuit trial mark).mp effort,a,act,all.mpr ?_⟩
  intro k y output
  have eq : (14 : Nat) = y := Option.some.inj output
  exact eq ▸ via.1

/-- Every output here returns. Nevertheless at fatigue the
response to each productive test is negative, including test 6.
A claim to be able to exercise that power would be false. -/
theorem fatigue :
    imageEffort 4 ∧ supported 4 ∧
    (∃ a, circuit.t.acts (d.date 4) 11 a ∧
      ActualEssence.marks circuit.m circuit.out (fun _ => True) 11 a = replies circuit 4) ∧
    moreWays (mind d account panel 4) (mind d account panel 2) ∧
    (∀ y, ¬ decode circuit (replies circuit 4) y) ∧
    ¬ (Image.can (ideas.idea 6)).affirms (decode circuit (replies circuit 4)) := by
  have trial := StrengthOfDesireTests.good 4 (by decide)
  obtain ⟨effort,yes,same⟩ := still 4 (by decide)
  have empty (y) : ¬ decode circuit (replies circuit 4) y := by
    rintro ⟨a,key,_,answer⟩
    exact at4 a ((positiveIff circuit trial key).mp answer)
  exact ⟨effort,yes,same,more42,empty,fun claim => empty _ claim.1⟩

end Ethica.Proofs.III.SustainingPowerTests
