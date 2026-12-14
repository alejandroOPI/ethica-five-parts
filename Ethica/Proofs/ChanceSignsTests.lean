import Ethica.Proofs.ChanceSigns
import Ethica.Proofs.DatedAffectTests

namespace Ethica.Proofs.III.ChanceSignsTests

open I II PartII TemporalRecall Phase PowerVariation HelpfulImage
  RecalledAffect DatedAffect AccidentalAffect ChanceSigns
open AccidentalAffectTests DatedAffectTests

/-- The current trial is fixed. In one admissible history 3 was
or will be present at noon. In the other history it is absent.
The second bit describes a detail irrelevant to this event. -/
abbrev History := Bool × Bool

def options : Prospects d clock noon History where
  trial s := if s.1 then 1 else 0
  phase s := by cases s with | mk b _ => cases b <;> rfl

def quiet (_ : History) := ()
def today : History := (true,true)

theorem openQuestion : options.undecided d quiet today 3 :=
  ⟨⟨today,rfl,rfl⟩,(false,true),rfl,by change ¬ 0 = (1 : Nat); decide⟩

abbrev omen {R : Type} (news : History → R) (b : Bool) :=
  decisiveSign d account (panel b) ink excludes options news today 0 4 3 1 2 2 4 (topic b)

theorem morning (b : Bool) :
    Incidental d account (panel b) ink excludes 0 4 3 1 2 2 4 (topic b) ∧
    thinking (day 1) account (panel b) = thinking (day 2) account (panel b) ∧
    ∀ {R : Type} (news : History → R) (s : History),
      decisiveSign d account (panel b) ink excludes options news s 0 4 3 1 2 2 4 (topic b) ↔
        date d clock 2 noon ≠ .eq ∧ ¬ Profiles.Settled news (options.occurs d 3) s :=
  p50 d (archive := archive) (x := 2) (a := topic b) ground reg morningTest ⟨rfl,.inl rfl⟩ (link 2 (.inl rfl)) (react 2 b)
    (learned b) (first b) (fun _ key => ⟨key,.inl ⟨rfl,.inl rfl⟩⟩) (clear _ _)
    (connection (.inl ⟨rfl,rfl⟩)) (show 2 ≠ 1 by decide) (power _ _) (readsObject b) options

theorem future (b) :
    omen quiet b ∧ options.reversal d quiet today account (panel b) 2 (topic b) := by
  obtain ⟨cause,_,law⟩ := morning b
  refine ⟨(law quiet today).mpr ⟨by change Ordering.gt ≠ .eq; decide,
    (options.question d quiet today 3).mp openQuestion⟩,?_⟩
  apply options.opposite d quiet today ground (need b) (power 0 b) cause.change openQuestion
  rintro ⟨(_|_),c⟩ _ away
  · exact ⟨power 0 b,fun _ _ _ _ _ _ => Iff.rfl⟩
  exact (away rfl).elim

theorem both :
    omen quiet true ∧ omen quiet false ∧
    moreWays (thinking (day 0) account (panel true)) (thinking (day 2) account (panel true)) ∧
    moreWays (thinking (day 2) account (panel false)) (thinking (day 0) account (panel false)) :=
  ⟨(future true).1,(future false).1,gainsAndLosses⟩

/-- The very same date can be in the past. The stranger 9
supplies the learned mark by an impression different from 4. -/
theorem retrospective (b) :
    date d clock 5 noon = .lt ∧
    decisiveSign d account (panel b) ink excludes options quiet today 0 4 6 1 5 9 8 (topic b) := by
  obtain ⟨_,_,law⟩ :=
    p50 d (archive := archive) (x := 2) (a := topic b) ground reg eveningTest ⟨rfl,.inl rfl⟩ (link 5 (.inr rfl))
      (react 5 b) (learned b) (second b) (fun _ key => ⟨key,.inl ⟨rfl,.inr rfl⟩⟩)
      (clear _ _) (connection (.inr ⟨rfl,rfl⟩)) (show 5 ≠ 1 by decide)
      (power _ _) (readsObject b) options
  exact ⟨rfl,(law quiet today).mpr ⟨by change Ordering.lt ≠ .eq; decide,
    (options.question d quiet today 3).mp openQuestion⟩⟩

/-- Information about the occurrence settles that question.
Some detail of the outcome is still open, and the acquired change
of thought and the nonpresent image both remain. -/
theorem update (b) :
    omen quiet b ∧ ¬ omen Prod.fst b ∧ ¬ Profiles.Settled Prod.fst id today ∧
    Pictured d account ink excludes clock 1 2 noon .gt 3 ∧
    Felt d (day 0) account (panel b) ink excludes 1 2 (topic b) := by
  have known : Profiles.Settled Prod.fst (options.occurs d 3) today := by
    intro s same
    dsimp only [Prospects.occurs,options]
    rw [same]
  exact ⟨(future b).1,fun yes => ((morning b).2.2 Prod.fst today).mp yes |>.2 known,
    fun all => (by decide : today ≠ (true,false)) (all (true,false) rfl),
    (bothDates b).2.1,(morning b).1.change⟩

/-- Holding the reaction, cue and alternatives fixed while
moving the reading of the present clock to noon removes the
nonpresent date required in III.18S2. -/
def now : Clock Nat World := { clock with read := fun _ => noon }

def simultaneous : Prospects d now noon History where
  trial := options.trial
  phase _ := rfl

theorem current (b) :
    simultaneous.undecided d quiet today 3 ∧
    Pictured d account ink excludes now 1 2 noon .eq 3 ∧
    Incidental d account (panel b) ink excludes 0 4 3 1 2 2 4 (topic b) ∧
    ¬ decisiveSign d account (panel b) ink excludes simultaneous quiet today
      0 4 3 1 2 2 4 (topic b) :=
  ⟨openQuestion,⟨rfl,(bothDates b).2.1.2⟩,(morning b).1,fun yes => yes.2.2.2.1.1 rfl⟩

/-- The universal claim cannot require the same fixed trials
for every candidate. The subject is present in every one. -/
theorem noControl (b) (e) : ¬ decisiveSign d account (panel b) ink excludes options
    quiet today 0 4 3 1 2 1 e (topic b) :=
  permanent d options quiet today (fun _ => rfl)

/-- The noon history without 3 can also contain a substitute.
The calendar now assigns that experiment to noon. -/
def later : Clock Nat World := { clock with read := fun w => if w.2 = 2 then Phase.morning else noon }

def backup : Prospects d later noon Bool where
  trial s := if s then 1 else 5
  phase s := by cases s <;> rfl

theorem sameChange (b) :
    decisiveSign d account (panel b) ink excludes backup (fun _ => ()) true
      0 4 3 1 2 2 4 (topic b) ∧
    ¬ backup.reversal d (fun _ => ()) true account (panel b) 2 (topic b) := by
  have doubt : backup.undecided d (fun _ => ()) true 3 :=
    ⟨⟨true,rfl,rfl⟩,false,rfl,by change ¬ (5:Nat) = 1; decide⟩
  refine ⟨(criterion d backup _ _ (morning b).1 (bothDates b).2.1).mpr
    ⟨by change Ordering.gt ≠ .eq; decide,(backup.question d _ _ 3).mp doubt⟩,?_⟩
  rintro ⟨(_|_),_,off,reverse⟩
  · have eq := (morning b).2.1.symm.trans (bothDates b).2.2.2.2.2.2.2.1
    change shift _ (thinking (day 2) account (panel b)) (thinking (day 5) account (panel b)) _
      at reverse
    rw [eq] at reverse
    cases b <;> exact reverse.2 reverse.1
  exact off rfl

end Ethica.Proofs.III.ChanceSignsTests
