import Ethica.Proofs.PromotingAction
import Ethica.Proofs.FavouredBeliefTests
import Ethica.Proofs.SoughtReliefTests

namespace Ethica.Proofs.III.PromotingActionTests

open I II PartII PowerVariation HelpfulImage AwareEffort PursuingImages
  FavouredBelief PromotingAction HelpfulImageTests HinderingImageTests
  SupportForImagesTests FavouredBeliefTests

/-- A signal to open or cancel a booking. The forecast requires
both the reservation 8 and available time 9 for the performance 2.
With a standing invitation, free time alone suffices. -/
def booking (invited : Bool) : PromotingAction.Plan Nat where
  operations u := u = 4
  key _ := 8
  background _ v := v = 9
  rule x req := x = 2 ∧ (req = pair 8 9 ∨ (invited = true ∧ req = (· = 9)))

abbrev plan := booking false

theorem motor (up invited : Bool) : Motor (claim up) (booking invited) where
  outputs := by
    intro y k via
    have eq : y = 14 := (Option.some.inj (via.2 True)).symm
    subst y
    exact ⟨4,rfl,rfl,.edge (by simp [IdeaOrder,ideas,frame,edge,o])⟩
  dated := by
    rintro _ (rfl : _ = 4) live
    exact live.2.2.imp_right Or.inl
  fidelity := by
    intro u _ yes
    exact (HelpfulImageTests.dated u _).mp yes
  analysis := (show CausalReading frame from fun _ _ need => .edge need).onTargets _
  seen := by
    rintro _ (rfl : _ = 4) _ live
    exact ⟨rfl,.inr (.inl rfl),live⟩
  need := need
  before := power _
  after := power _
  isolate := by
    rintro _ (rfl : _ = 4)
    cases up
    · exact ((matched 3) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec
    exact ((isolated 2 (by decide)) () 6 (.inr rfl) ⟨rfl,.inr rfl⟩).choose_spec

theorem critical : plan.pivotal 2 4 := by
  refine ⟨⟨_,⟨rfl,.inl rfl⟩,?_⟩,?_⟩
  · intro z mem diff
    exact mem.resolve_left diff
  rintro _ ⟨_,rfl|⟨bad,_⟩⟩ _
  · exact .inl rfl
  cases bad

theorem ready (up : Bool) : Ready (claim up) plan :=
  ⟨motor up false,fun _ (eq : _ = 4) => eq.symm ▸ critical⟩

theorem active (up : Bool) : (claim up).aim ∧ Begins (claim up) plan :=
  III.p28 (claim up) plan ground reg (favour up).1 (ready up)

/-- The body is an actual contributor to 4 on both occasions.
The signal through 4 towards 6 and through 14 towards 16 is
positive on trial 2 and negative on trial 3. -/
theorem settings (up : Bool) :
    Starts (claim up) plan 4 ∧
    plan.turns 2 up 4 ∧
    IdeaEvents.input account (d.date (claim up).date) 1 4 ∧
    (account.exerts (d.date (claim up).date) 4 6 ↔ up = true) ∧
    (account.exerts (d.date (claim up).date) 14 16 ↔ up = true) := by
  obtain ⟨_,u,go,turn⟩ := active up
  have eq : u = 4 := go.1
  subst u
  exact ⟨go,turn,go.2.2.2.2.2.2⟩

/-- The whole bodily experiment and effort survive adding a
second sufficient rule. On this forecast the controlled condition
can neither secure the performance nor prevent it by its removal. -/
theorem bypass (up : Bool) :
    (claim up).aim ∧ (∃ u, Starts (claim up) (booking true) u) ∧
    ¬ Begins (claim up) (booking true) := by
  obtain ⟨effort,start⟩ := movement (claim up) (booking true)
    ground reg (favour up).1 (motor up true)
  refine ⟨effort,start,?_⟩
  intro attempt
  obtain ⟨u,_,_,must⟩ := (meansIff _ _).mp attempt
  have used := must (· = 9) ⟨rfl,.inr ⟨rfl,rfl⟩⟩ (fun _ yes _ => yes)
  exact (by decide : (8 : Nat) ≠ 9) used

open SoughtReliefTests Imagery

/-- The same initial effort to remove 2 followed by two exclusions.
Only the continuation in which the supplier 4 participates again
provides the gain for the argument from relief. -/
theorem twoExclusions :
    Begins (claim false) plan ∧
    (∀ b, veto (run b) 1 (news (next b)) 4 2) ∧
    new (thinking (day 3) account question) (thinking (day 2) account question) 16 ∧
    joy true ∧ ¬ joy false := by
  have happy := (outcomes true).2.2.2.2.2.mpr rfl
  exact ⟨(active false).2,fun b => (outcomes b).2.2.2.1,
    reliefGain (d := run true) (n := 4) (b := 3) (a := 6) (r := account)
      (panel := question) (fun _ yes => yes) happy,
    happy,mt (outcomes false).2.2.2.2.2.mp Bool.false_ne_true⟩

end Ethica.Proofs.III.PromotingActionTests
