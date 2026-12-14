import Ethica.Proofs.ContraryCredit
import Ethica.Proofs.ThirdPartyCauseTests
import Ethica.Proofs.OpposedTransitionTests

namespace Ethica.Proofs.III.ContraryCreditTests

open II SharedTransition ThirdPartyCause ThirdPartyCauseTests ContraryCredit

noncomputable abbrev c := OpposedTransitionTests.response

/-- The same interventions, now read through the exercise of
III.23. No identification of either musician is assumed in the
anonymous version. -/
theorem reports (up actor : Bool) :
    let s := some actor
    let k := count up s
    let result := c.reverseResponse [k,k+1] ∘ count up
    let hidden := report.context result (count up)
    c.token = 16 ∧ (report.context result id).attachment actor (!up) s ∧
    hidden.feeling (!up) s ∧ ¬ hidden.attachment actor (!up) s ∧
    ¬ hidden.attachment (!actor) (!up) s := by
  intro s k result hidden
  have known := contraryCredit c report (count up) id (depicted up actor)
    (by rintro v (rfl : some actor = _); rfl)
  have unknown := contraryCredit c report (count up) (count up) (depicted up actor)
    (fun _ same => same)
  refine ⟨OpposedTransitionTests.coarse.1,
    known.2.mpr (by rintro v (rfl : some actor = _); rfl),unknown.1,?_,?_⟩
  · intro yes
    have precise := unknown.2.mp yes
    obtain ⟨_,on,_⟩ := (precise (some (!actor)) rfl).mp ⟨up,depicted up actor⟩
    change some (!actor) = some actor at on
    cases actor <;> contradiction
  · intro yes
    have cause := ((V.Context.attachmentIff _ _ _ _).mp yes).2
    obtain ⟨_,on,_⟩ := (report.causeIff _ _ _ _).mp cause s rfl
    change some actor = some (!actor) at on
    cases actor <;> contradiction

/-- In a duet the whole performance is audible at level one.
Both musicians can be credited at level two. -/
theorem duetBlame (actor : Bool) :
    let scene := fun k => duet.context (c.reverseResponse [k] ∘ level) id
    (scene 1).sadness (true,true) ∧ ¬ (scene 1).hate actor (true,true) ∧
    (scene 2).hate actor (true,true) := by
  intro scene
  have same (k) := ContraryCredit.switch c duet level id SharedTransitionTests.channel [k]
    (together actor)
  obtain ⟨_,miss,credit⟩ := missedContribution actor
  exact ⟨(c.reverseOrder [1] 0 2).mpr ⟨1,by simp,by decide,by decide⟩,
    mt (same 1).mp miss,(same 2).mpr credit⟩

open Imagery PowerVariation HelpfulImage HelpfulImageTests HinderingImageTests SoughtReliefTests
open OpposedTransitionTests RecallRelief RecallReliefTests SupportForImagesTests
/-- Use the actual restored thought of III.23. Both musicians
can act on the same pianist. A report of the final count alone
preserves the observer's response while losing the name. -/
theorem performance (up actor : Bool) :
    let s := some actor
    let trials := fun v k => if k ≤ ThirdPartyCauseTests.count up v then 3 else 4
    let mind := fun l => thinking (atTime (run true) l) account panel
    let power := fun v => exercised mind 16 [ThirdPartyCauseTests.count up s,ThirdPartyCauseTests.count up s+1] (trials v)
    (SoughtRelief.feeling (run true) (day 2) account panel 3).hate 2 () ∧
    (report.context power id).attachment actor (!up) s ∧
    (report.context power (ThirdPartyCauseTests.count up)).feeling (!up) s ∧
    ¬ (report.context power (ThirdPartyCauseTests.count up)).attachment actor (!up) s := by
  intro s trials mind power
  have off : ¬ seen 4 := OpposedTransitionTests.absent
  let tests := [ThirdPartyCauseTests.count up s,ThirdPartyCauseTests.count up s+1]
  have sample (v) : Graded seen 3 4 tests
      (thinking (AccidentalAffectTests.day (ThirdPartyCauseTests.index v)) AccidentalAffectTests.account
        (AccidentalAffectTests.panel up)) (trials v) := by
    constructor
    · intro k _
      unfold trials
      split <;> simp
    intro k _
    rw [fitsIffCount (measuredMind up v)]
    unfold trials
    by_cases high : k ≤ ThirdPartyCauseTests.count up v
    · simp [high,OpposedTransitionTests.present]
    simp [high,off]
  have applyTo {M : Type} (view : Option Bool → M) :=
    III.p24 (d := run true) (n := 3) (before := day 2) (u := 4) (a := 6)
      (x := 2) (e := 3) (j := 1) (news := reliefSign)
      ground (registered true) need wideLoss present priorHatred
      (HelpfulImageTests.power 3) (HelpfulImageTests.power 2) controls survivor.2.2 (contrasts true).2.1 coupling supported
      report (ThirdPartyCauseTests.count up) tests view (measuredMind up) sample (depicted up actor)
  have named := (applyTo id).2.2 rfl (by rintro _ (rfl : some actor = _); rfl)
  have number := (applyTo (ThirdPartyCauseTests.count up)).2.2 rfl (fun _ same => same)
  refine ⟨priorHatred,named.2.mpr (by rintro _ (rfl : some actor = _); rfl),number.1,?_⟩
  intro attached
  obtain ⟨_,on,_⟩ := ((number.2.mp attached) (some (!actor)) rfl).mp ⟨up,depicted up actor⟩
  change some (!actor) = some actor at on
  cases actor <;> contradiction

end Ethica.Proofs.III.ContraryCreditTests
