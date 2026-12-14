import Ethica.Proofs.UnsteadyHope
import Ethica.Proofs.ChanceSignsTests
import Ethica.Proofs.LimitedPleasureTests

namespace Ethica.Proofs.IV.UnsteadyHopeTests

open I II III II.TemporalRecall Phase PowerVariation HelpfulImage
open RecalledAffect DatedAffect DatedAffectTests ChanceSigns UnsteadyHope

namespace Rehearsal
open HelpfulImageTests RecalledAffectTests PassionStrength
open StrengthOfDesireTests (circuit good)

def noonCases : Prospects d secondClock noon Bool where
  trial s := if s then 1 else 0
  phase s := by cases s <;> rfl

def silent (_ : Bool) := ()
def listen (_ : Bool) := True
def replay (_ : Bool) := 3

abbrev forecast (base n : Nat) (a : Topic Nat) :=
  ChanceSigns.anticipation d account panel ink excludes noonCases silent true base 1 n a

theorem openNoon : noonCases.undecided d silent true 2 :=
  ⟨⟨true,rfl,rfl⟩,false,rfl,by change ¬ Scene.base = Scene.encounter; decide⟩

theorem hope : forecast 3 2 b := by
  have rise := LimitedPleasureTests.delight
  have mind := rise
  rw [readings circuit (good 3 (by decide)) (good 2 (by decide))] at rise
  rw [thinkingChange circuit (good 3 (by decide)) (good 2 (by decide))] at mind
  exact ⟨by change Ordering.gt ≠ .eq; decide,substitute.1,
    ⟨remembered _ (.inl rfl),rise,mind⟩,openNoon⟩

theorem noRule (req) (law : account.rule 6 req) :
    ∃ z, req z ∧ ¬ account.exerts (d.date 3) z 6 := by
  change Rule 6 req at law
  cases law with
  | general _ _ _ bad => exact (bad rfl).elim
  | old => exact ⟨3,.inr rfl,by simp [account,acts,d,live,stage]⟩
  | fresh => exact ⟨4,.inr rfl,by simp [account,acts,d,live,stage]⟩

theorem absent : ¬ available d account 3 6 := by
  rintro ⟨req,law,on⟩
  obtain ⟨z,member,off⟩ := noRule req law
  exact off (on z member)

/-- The second movement is itself the fear of a past event.
Although still remembered, the carrier does not supply 6. -/
theorem eveningFear : forecast 2 3 (opposite b) :=
  (UnsteadyHope.companion ground need (power 3) hope rfl
    (by change Ordering.lt ≠ .eq; decide)
    (picture d ground reg (replayAt 3 (.inr rfl)))).mpr absent

theorem reversal :
    ¬ withoutLoss d noonCases silent true 3 2 b listen replay ∧
    ¬ withoutLoss d noonCases silent true 2 3 (opposite b) (fun _ => False) replay ∧
    cost d 6 2 3 ∧ LimitedPleasureTests.wider 3 := by
  have regret := UnsteadyHope.present ground need (power 2) (power 3) eveningFear.2.2.1
  refine ⟨byFailure ground need (power 3) (power 2) hope listen replay ?_,
    fun free => free.1 (regret.2.1.mpr rfl),regret.2.1.mpr rfl,
    LimitedPleasureTests.restoration.2.2.2.2⟩
  exact fun _ => ⟨false,rfl,(show ¬ Scene.base = Scene.encounter by decide),trivial,power 3,noRule⟩

theorem attended (look : Bool → Prop) :
    (¬ withoutLoss d noonCases silent true 3 2 b look replay) ↔ look false := by
  have other : ¬ available d account 0 6 := by
    rintro ⟨req,law,on⟩
    have bad : live (true,stage 0) 6 := account.sufficient _ _ law _ on
    simp [live,stage] at bad
  have yes : noonCases.occurs d b.source true := rfl
  have no : ¬ noonCases.occurs d b.source false := by
    change ¬ Scene.base = Scene.encounter
    decide
  have obey (v) (_ : silent true = silent v) (off : ¬ noonCases.occurs d b.source v)
      (_ : look v) : TrialsOfPower (day (replay v)) account panel ∧
        (available d account (replay v) b.effect ↔ available d account (noonCases.trial v) b.effect) := by
    cases v
    · exact ⟨power 3,iff_of_false absent other⟩
    exact (off yes).elim
  rw [(p47 ground need (power 3) (power 2) hope look replay obey).2]
  constructor
  · rintro (bad|⟨(_|_),_,off,seen,_⟩)
    · cases bad
    · exact seen
    exact (off yes).elim
  exact fun seen => .inr ⟨false,rfl,no,seen,other⟩

theorem ignored : withoutLoss d noonCases silent true 3 2 b (fun _ => False) replay :=
  Classical.byContradiction ((attended _).mp)

/-- The same image may persist once news determines whether
the noon event occurred. -/
theorem settledLater :
    ¬ RationalSources.From (fun _ : Unit => silent) (noonCases.occurs d 2) ∧
    Profiles.Settled id (noonCases.occurs d 2) true ∧
    ¬ ChanceSigns.anticipation d account panel ink excludes noonCases id true 3 1 2 b ∧
    Felt d (day 3) account panel ink excludes 1 2 b := by
  have yes : Profiles.Settled id (noonCases.occurs d 2) true := fun _ eq => congrArg _ eq
  exact ⟨undecidable hope _ (fun _ _ _ => rfl),yes,
    fun clear => (noonCases.question d id true _).mp clear.2.2.2 yes,hope.2.2.1⟩

end Rehearsal

namespace Stranger
open AccidentalAffectTests ChanceSignsTests

/-- Attention to both alternatives is still insufficient. In
the absence of 3, the stranger 9 supplies pattern 5 via 8. -/
theorem substitute :
    decisiveSign d account (panel true) ink excludes backup (fun _ => ()) true
      0 4 3 1 2 2 4 (topic true) ∧
    withoutLoss d backup (fun _ => ()) true 0 2 (topic true) (fun _ => True) backup.trial := by
  have start := (sameChange true).1
  refine ⟨start,Classical.byContradiction ?_⟩
  have criterion := (p47 ground (need true) (power 0 true) (power 2 true)
    start.2.2.2.1 (fun _ => True) backup.trial (fun v _ _ _ => ⟨power _ _,Iff.rfl⟩)).2
  intro loss
  rcases criterion.mp loss with bad|⟨(_|_),_,off,_,failed⟩
  · cases bad
  · apply failed
    exact account.covers (d.date 5) 6 ⟨rfl,.inr (.inr rfl)⟩
  exact off rfl

end Stranger
end Ethica.Proofs.IV.UnsteadyHopeTests
