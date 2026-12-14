import Ethica.Proofs.RestoredLove
import Ethica.Proofs.HatredExchangeTests

namespace Ethica.Proofs.III.RestoredLoveTests

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ReciprocatedHatred
open HatredExchange StrengthOfDesire StrengthOfDesire.Circuit RestoredLove
open HelpfulImageTests StrengthOfDesireTests HatredExchangeTests
open ReturnedJoyTests (report origin endAt)

noncomputable section

/-- Old loss 2 to 3, ordinary gain 4 to 3, full gain 4 to 2.
The activated controls include 7, which enables 6. -/
theorem caseStudy :
    Experiment circuit (means false) joint code (remedy true) 4 2 3 2 2 1 2 where
  incomingLove := ⟨_,loved⟩
  source := earned.2.2.1
  original := sameObject.2.2.1
  old := good 2 (by decide)
  before := good 4 (by decide)
  first := good 3 (by decide)
  last := good 2 (by decide)
  final := good 2 (by decide)
  ordinary := more43
  low := by
    change Capacity _ (report 1 2).start
    rw [origin]
    exact mental3
  high := by
    change Capacity _ (report 1 2).finish
    rw [endAt]
    exact mental2
  direction := grow43
  nested := grow32
  retained := grow32
  hostile := (loss false).1
  small := (gain false).1
  large := (gain false).2.1
  wins := by decide
  still := cause 2 2 (by decide)
  realization := applies false true
  effective := (available false true).mpr rfl

abbrev admits := credit joint (remedy true) (help false)
abbrev parts (a b : Nat) (give : Nat → Prop) := lovingParts circuit a b 2 give

theorem complete :
    (state d account panel 2 3).hate 2 () ∧
    joint.reply.love audience.spectator () ∧
    ¬ (state d account panel 2 2).hate 2 () ∧
    (state d account panel 4 3).love 2 () ∧
    (state d account panel 3 2).love 2 () ∧
    (state d account panel 4 2).love 2 () ∧
    circuit.wants (means false) 2 3 false = circuit.wants (means false) 3 2 true ∧
    properPart (parts 4 3 admits) (parts 4 2 admits) ∧
    ∀ scale : Nat → Nat, (∀ i j, i < j → scale i < scale j) →
      scale 1 - scale 0 < scale 2 - scale 0 ∧
      scale 2 - scale 0 = (scale 1 - scale 0) + (scale 2 - scale 1) ∧
      scale 2 - scale 0 - (scale 2 - scale 1) = scale 1 - scale 0 := by
  obtain ⟨back,gone,ordinary,relief,total,effort,_,strict,scale⟩ :=
    III.p44 caseStudy mental4 mental3 mental2
  exact ⟨caseStudy.original,back,gone,ordinary,relief,total,effort,strict,scale⟩

private theorem missing : lost d account panel 2 3 6 :=
  ⟨(at2 _).mpr (.inr rfl),mt (at3 _).mp (by decide)⟩

theorem credited :
    parts 4 3 admits 5 ∧ ¬ parts 4 3 admits 6 ∧
    parts 3 2 admits 6 ∧ parts 4 2 admits 5 ∧ parts 4 2 admits 6 := by
  have five : parts 4 3 admits 5 := by
    have key : panel 5 := .inl rfl
    obtain ⟨z,seen,idea⟩ := cause 4 3 (by decide)
    refine ⟨⟨key,(circuit.callsIff caseStudy.before caseStudy.first key).mpr
      ⟨(at3 5).mpr rfl,at4 5⟩⟩,z,⟨?_,seen⟩,idea⟩
    rintro ⟨_,⟨bad,_⟩,_⟩
    cases bad
  have test := caseStudy.split rfl admits 6
  have six := test.2.2.mpr ⟨missing,(caseStudy.credited complete.2.1 missing).2⟩
  exact ⟨five,fun yes => test.2.1 ⟨yes,six⟩,six,
    (caseStudy.split rfl admits 5).1.mpr (.inl five),test.1.mpr (.inr six)⟩

/-- If only the directly enjoyed exercise is credited, recovery
still occurs but it adds no directed love under that test. -/
theorem selective :
    parts 4 3 (· = 5) 5 ∧
    ¬ properPart (parts 4 3 (· = 5)) (parts 4 2 (· = 5)) := by
  obtain ⟨_,_,_,_,_,_,strict,_⟩ := III.p44 caseStudy mental4 mental3 mental2
  obtain ⟨hit,z,⟨_,seen⟩,idea⟩ := credited.1
  refine ⟨⟨hit,z,⟨rfl,seen⟩,idea⟩,?_⟩
  intro more
  obtain ⟨e,loss,rfl⟩ := (strict (· = 5)).mp more
  exact loss.2 ((at3 _).mpr rfl)

/-- An alternative comparator is the increase at the message
itself. It already includes the entire restored exercise. -/
theorem alreadyCounted :
    Capacity (parts 4 3 admits) 1 ∧ Capacity (parts 3 2 admits) 1 ∧
    properPart (parts 4 3 admits) (fun e => parts 4 3 admits e ∨ parts 3 2 admits e) ∧
    ¬ properPart (parts 3 2 admits) (fun e => parts 3 2 admits e ∨ parts 3 2 admits e) := by
  refine ⟨CapacityTests.single 5 credited.1 ?_,CapacityTests.single 6 credited.2.2.1 ?_,
    (adds _ _).mpr ⟨6,credited.2.2.1,credited.2.1⟩,?_⟩
  · rintro e ⟨⟨key,hit⟩,_⟩
    exact (at3 _).mp ((circuit.callsIff caseStudy.before caseStudy.first key).mp hit).1
  · rintro e ⟨⟨key,hit⟩,_⟩
    have fresh := (circuit.callsIff caseStudy.first caseStudy.final key).mp hit
    exact ((at2 e).mp fresh.1).resolve_left (mt (at3 e).mpr fresh.2)
  intro more
  obtain ⟨e,lost,_,absent⟩ := (caseStudy.report rfl (cause 3 2 (by decide)) admits).mp more
  exact absent lost.1

end
end Ethica.Proofs.III.RestoredLoveTests
