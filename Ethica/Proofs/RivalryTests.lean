import Ethica.Proofs.Rivalry
import Ethica.Proofs.SharedPreferenceTests

namespace Ethica.Proofs.III.RivalryTests

open II Rivalry
open ApprovalEffortTests (audience only regard path sole)
open HelpfulImageTests FavouredBeliefTests PromotingAction
open PromotingActionTests (plan)
open SharedPreference (episode)

noncomputable section

abbrev viewer := audience true
abbrev positive := claim true
abbrev negative := claim false

/-- A single place. Either may use it. The allocation is the
number of the person who gets the place. -/
def place : Allotment Nat Nat Nat where
  openTo who person good := good = 2 ∧ person = who

theorem single : place.single 2 := fun _ _ _ left right => left.2.trans right.2.symm

/-- The second plan controls the other player's booking (18),
leaving the first player's booking (8) out of its rules. -/
def theirs : PromotingAction.Plan Nat :=
  { plan with key := fun _ => 18
              rule := fun x req => x = 2 ∧ req = pair 18 9 }

def tickets (who : Nat) := if who = 1 then theirs else plan

theorem block : Ready negative theirs := by
  have b := PromotingActionTests.motor false false
  refine ⟨⟨b.outputs,b.dated,b.fidelity,b.analysis,b.seen,b.need,b.before,b.after,b.isolate⟩,?_⟩
  rintro _ (rfl : _ = 4)
  refine ⟨⟨_,⟨rfl,rfl⟩,fun _ key diff => key.resolve_left diff⟩,?_⟩
  rintro _ ⟨_,rfl⟩ _
  exact .inl rfl

theorem calibration : ApprovalEffort.tracks viewer (2 : Nat) positive 14 := by
  have change := ApprovalEffort.movement (only true) (viewer.copy (regard true))
  exact ⟨iff_of_false (by simp [positive,claim,account,acts,d,stage,live,pattern]) change.2,iff_of_true ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩ change.1⟩

theorem compared : Comparison viewer positive negative place 14 where
  fromGain := rfl
  supplier := by
    apply iff_of_false
    · intro yes
      simp [negative,claim,account,acts,d,stage,ideas] at yes
    exact fun hit => place.blocks viewer.distinct single hit.2
  rest := by
    intro b diff hit
    change acts (true,.recall) b 16 at hit
    change acts (true,.idle) b 16
    rcases hit.2 with rfl|rfl|⟨rfl,_⟩
    · exact ⟨rfl,.inl rfl⟩
    · cases hit.1
    contradiction

/-- The observer seeks their own turn and seeks to prevent the
spectator's turn. The attempted settings are opposite, on distinct
days and for different bookings of the same place. -/
theorem onePlace :
    (episode viewer viewer.names).love 2 () ∧
    positive.aim ∧ Starts positive plan 4 ∧ plan.turns 2 true 4 ∧
    negative.aim ∧ Starts negative theirs 4 ∧ theirs.turns 2 false 4 ∧
    account.exerts (d.date 2) 4 6 ∧ ¬ account.exerts (d.date 3) 4 6 := by
  obtain ⟨love,_,yes,⟨u,start,turn⟩,_,no,v,stop,reverse⟩ :=
    III.p32 viewer positive negative place tickets ground reg (regard true)
      (SharedPreferenceTests.named true) (only true) calibration (.inr rfl) path (sole true)
      compared (place.blocks viewer.distinct single) (sole false)
      (PromotingActionTests.ready true) block
  have first : u = 4 := start.1
  have second : v = 4 := stop.1
  subst u v
  exact ⟨love,yes,start,turn,no,stop,reverse,
    start.2.2.2.2.2.2.2.1.mpr rfl,mt stop.2.2.2.2.2.2.2.1.mp Bool.false_ne_true⟩

/-- Both can use the same object. The exercise on considering
the other player's booking remains available on trial 2. -/
def room : Allotment Nat Nat Nat where
  openTo _ person good := good = 2 ∧ (person = 1 ∨ person = 3)

theorem both : room.joint viewer.observer.subject viewer.spectator 2 :=
  ⟨0,⟨rfl,.inr rfl⟩,rfl,.inl rfl⟩

theorem shares : Comparison viewer positive misplaced room 14 where
  fromGain := rfl
  supplier := ⟨fun yes => ⟨yes,both⟩,And.left⟩
  rest := fun _ _ => id

/-- The spectator's joy, the attachment, our own effort and
even the image of the rival claim remain in place. No negative
effort is issued. The physical distribution could still be
single-use if the subject has made a mistake about the room. -/
theorem sharing :
    (episode viewer viewer.names).love 2 () ∧
    Begins positive plan ∧ room.joint viewer.observer.subject viewer.spectator 2 ∧
    ¬ misplaced.feels ∧ ¬ misplaced.aim ∧ ¬ Begins misplaced theirs ∧
    place.single 2 := by
  have active := (ApprovalEffortTests.performance true)
  refine ⟨onePlace.1,active.2.2.2,both,fun hit =>
    ((lossIff viewer positive misplaced room active.2.1 shares).mp hit).1 both,
    failedDenial.2.2.2.2.2,?_,single⟩
  rintro ⟨v,start,_⟩
  have eq : v = 4 := start.1
  subst v
  exact Bool.false_ne_true (start.2.2.2.2.2.2.2.1.mp onePlace.2.2.2.2.2.2.2.1)

/-- Same physical allocations, but only the colour of the
programme is read. The colour is common to both alternatives.
It preserves each individual option and invents a joint one. -/
def colour (_ : Nat) := ()

theorem confused :
    place.single 2 ∧ ¬ place.joint 3 1 2 ∧
    (place.read colour).joint 3 1 2 ∧
    Comparison viewer positive misplaced (place.read colour) 14 ∧
    ¬ misplaced.feels ∧ ¬ misplaced.aim := by
  have marks : ∃ s t, place.openTo s 3 2 ∧ place.openTo t 1 2 ∧ colour s = colour t :=
    ⟨3,1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  have seen := (place.signs colour 3 1).mpr marks
  have cmp : Comparison viewer positive misplaced (place.read colour) 14 :=
    reading viewer positive misplaced place colour rfl
      ⟨fun yes => ⟨yes,marks⟩,And.left⟩ shares.rest
  have gain := (ApprovalEffortTests.performance true).2.1
  exact ⟨single,place.blocks (by decide) single,seen,cmp,fun loss =>
    ((lossIff viewer positive misplaced _ gain cmp).mp loss).1 seen,failedDenial.2.2.2.2.2⟩

open EmulationTests
open IncidentalDesireTests (wants)

/-- Each of two objects can go to one person. False denotes the
first. Read both conscious desires through the tests of III.27S. -/
def prizes : Allotment (Bool → Bool) Bool Bool where
  openTo seat person good := seat good = person

theorem competingWishes :
    ¬ ∃ t, prizes.satisfies EmulationTests.theirs (wants true) false t ∧
      prizes.satisfies (mine id) (wants true) true t :=
  prizes.conflict (Ne.symm Bool.false_ne_true)
    (fun _ _ _ a b => a.symm.trans b) shared.1 shared.2.1

end
end Ethica.Proofs.III.RivalryTests
