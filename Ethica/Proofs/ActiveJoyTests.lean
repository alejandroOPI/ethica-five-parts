import Ethica.Proofs.ActiveJoy
import Ethica.Proofs.EnjoyingPowerTests
import Ethica.Proofs.OriginOfActionTests
import Ethica.Proofs.HinderingImageTests

namespace Ethica.Proofs.III.ActiveJoyTests
open I II PartII IdeaEvents SelfAccess PowerVariation HelpfulImage EnjoyingPower ActiveJoy

section Gain
open HelpfulImageTests StrengthOfDesireTests

/-- The registered act in the first account is 3. The response
experiment uses 1 for the subject called 4 there. Exercise 5 can
already run without guide 4. Exercise 6 needs the guide. -/
def meter : Panel 4 d account panel where
  names x := x + 3
  subject := rfl
  read y := if y = 6 then 3 else 6
  guide _ := 4
  ground := ground
  need := need

theorem before : meter.tracks ConnectedMindTests.account true ConnectedMindTests.base 3 := by
  intro y check
  constructor
  · intro yes
    rcases check with rfl|rfl <;> simp [meter,d,stage,account,acts] at yes
  intro known
  exact (EnjoyingPower.none EnjoyingPowerTests.First.datesMatch
    ConnectedMindTests.connected.2.2.2.2.1 _ known).elim

theorem after : meter.tracks ConnectedMindTests.account true
    (ConnectedMindTests.display.atLevel 1) 2 := by
  rintro _ (rfl|rfl)
  · constructor
    · intro yes
      simp [meter,d,account,acts] at yes
    intro known
    obtain ⟨req,rule,used,_⟩ := known _ rfl
    change req = ConnectedMindTests.inputs 6 at rule
    rw [rule] at used
    exact (by simp [ConnectedMindTests.inputs,ConnectedMindTests.source,meter,o] at used)
  exact ⟨fun _ => recognized ConnectedMindTests.display ConnectedMindTests.reg
      ConnectedMindTests.hit,
    fun _ => ⟨Or.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩⟩

private theorem controlled (u v : Nat) (left : u = 2 ∨ u = 3) (right : v = 2 ∨ v = 3) :
    control (day u) (day v) account panel 4 := by
  rintro _ _ (rfl|rfl) yes
  · refine ⟨(),?_,?_⟩
    all_goals
      intro z _ ex
      rcases left with rfl|rfl <;> rcases right with rfl|rfl <;>
        simp [account,ideas,acts,day,d,atTime,stage] at ex ⊢
      all_goals grind [live]
  rcases right with rfl|rfl
  · exact HinderingImageTests.matched u _ 6 rfl yes
  simp [frame,day,atTime,d,stage,live] at yes

/-- The two partners actually exchange the same value, so that
an affirmative output determines its sole contributor even across
histories in which other abilities differ. -/
theorem recover : readable circuit 2 6 := by
  intro z j uses v yes
  have answerAt (w) (u : Nat) (k : Bool) :
      OriginOfAction.value circuit.t circuit.m u k w = answer w u k :=
    ((((op.law w u (answer w u)).mp rfl).2 k).symm)
  have who : z = 14 := uses.2.1
  have key : j = true := uses.2.2
  subst z j
  rw [answerAt,answerAt]
  change OriginOfAction.value circuit.t circuit.m 11 true v = True at yes
  rw [answerAt v 11 true] at yes
  change answer v 11 true = True at yes
  simp [answer,SupportForImagesTests.group] at yes
  simp [answer,SupportForImagesTests.group,d,stage,yes.1,yes.2]

/-- An actual instance of both active affects. The mind acquires
16 while retaining 15. A conscious affirmative exercise now
travels along a route previously carrying a negative answer. -/
theorem paired :
    (∀ k, ConnectedMindTests.display.knowsAgain
      (fun w => input ConnectedMindTests.account w 4 3) k true) ∧
    II.Form.aware ConnectedMindTests.display true 39 ∧
    meter.thinks 3 15 ∧ meter.thinks 2 15 ∧ joint circuit 3 2 6 ∧ freshInput circuit 3 2 6 := by
  have lift (z) (ev : ConnectedMindTests.d.event 0 4 z) :
      Path Witness.frame.cause 15 (ConnectedMindTests.ideas.idea z) := by
    have eq : z = 3 := ev.2
    subst z
    exact .edge (ConnectedMindTests.account.produces 12 (ConnectedMindTests.inputs 12)
      rfl 15 ⟨by decide,.inl rfl⟩)
  have next (z) (_ : ConnectedMindTests.d.event 0 4 z) :
      ReflectiveOrder.CompleteAt (ConnectedMindTests.d.during 0) z :=
    fun _ same _ => .inr (Eq.symm same)
  have cover (z) (ev : ConnectedMindTests.d.event 0 4 z) :
      ∃ y, panel y ∧ meter.read y = z ∧ meter.ready 2 y ∧ ¬ meter.bypass 3 y :=
    ⟨6,.inr rfl,ev.2.symm,EnjoyingPowerTests.ready 2 6 (.inr rfl),
      EnjoyingPowerTests.onlyGuide 3 (.inr rfl) 6 (.inr rfl)⟩
  have exactRead (y) (test : panel y) (ev : ConnectedMindTests.d.event 0 4 (meter.read y)) :
      readable circuit 2 y := by
    rcases test with rfl|rfl
    · exact (show (6:Nat) ≠ 3 by decide) ev.2 |>.elim
    exact recover
  obtain ⟨again,_,y,hit,first,_,joined⟩ :=
    III.pairedActivity (o := ConnectedMindTests.observer) (d := ConnectedMindTests.d) (n := 0)
      (x := 4) ConnectedMindTests.display Witness.ground ConnectedMindTests.products
      ConnectedMindTests.evidence ConnectedMindTests.reg ConnectedMindTests.post
      ConnectedMindTests.base ConnectedMindTests.loss ConnectedMindTests.access
      EnjoyingPowerTests.First.datesMatch lift next ConnectedMindTests.hit meter circuit
      (StrengthOfDesireTests.good 3 (by decide)) (StrengthOfDesireTests.good 2 (by decide))
      before after ⟨1,cap3⟩ (fun _ _ _ => rfl) cover
      (controlled 3 2 (.inr rfl) (.inl rfl)) (controlled 2 3 (.inl rfl) (.inr rfl)) exactRead
  have eq : y = 6 := by
    have yes : meter.read y = 3 := hit.2
    simpa [meter] using yes
  subst y
  have kept (n) (on : meter.acts n 5) : meter.thinks n 15 :=
    (correspondence ground need (power n) _).mpr ⟨5,on,rfl⟩
  exact ⟨again,first,kept 3 ((at3 _).mpr rfl),kept 2 ((at2 _).mpr (.inl rfl)),joined⟩

open EnjoyingPowerTests in
/-- One history. Body 1 performed exercise 6 at the encounter.
Idle and successful recall are two comparison trials. Thought 15
survives and 16 is added. The command and the reflected act concern
that same exercise, despite the change in its other contributor. -/
theorem bothActive :
    (∀ k, circuit.view.knowsAgain (fun w => input account w 1 6) k (d.date 1)) ∧
    Form.aware circuit.view (d.date 1) 26 ∧
    thinking (day 3) account panel 15 ∧ thinking (day 2) account panel 15 ∧
    joint circuit 3 2 6 ∧ freshInput circuit 3 2 6 := by
  let m := EnjoyingPowerTests.mid
  obtain ⟨again,_,seen,_,joined,fresh,_⟩ := III.p58 circuit (by rfl)
    (.inr rfl) SameBody.six (good 3 (by decide)) (good 2 (by decide))
    ⟨1,cap3⟩ SameBody.onlySix (SameBody.up 3 (.inr rfl))
    (SameBody.others 3) m SameBody.prior.2
    (SameBody.before 3 (.inr rfl)) SameBody.after recover
  have kept (n) (on : bodily (day n) account panel 5) : thinking (day n) account panel 15 :=
    (correspondence ground need (power n) _).mpr ⟨5,on,rfl⟩
  exact ⟨again,seen.mpr SameBody.complete,kept 3 ((at3 _).mpr rfl),
    kept 2 ((at2 _).mpr (.inl rfl)),joined,fresh⟩

end Gain

section Limit
open OriginOfActionTests DurationKnowledgeTests ConstitutiveAnswerTests

/-- A settled affirmative answer can coexist with an unsettled
causal account. Both mechanisms agree pointwise on every answer.
Only one makes the response an action in the sense used here. -/
theorem sameOutput :
    OriginOfAction.value story (rule true) 9 false observer.now = True ∧
    OriginOfAction.clear observer story (rule true) 9 false ∧
    (∀ x k v, OriginOfAction.value story (rule false) x k v =
      OriginOfAction.value story (rule true) x k v) ∧
    OriginOfAction.action observer story (rule false) 9 false ∧
    ¬ OriginOfAction.action observer story (rule true) 9 false := by
  obtain ⟨same,_,known,_,⟨v,matchView,missing⟩,_⟩ := masking
  refine ⟨?_,known,same,divided.1,fun yes => missing (yes v matchView)⟩
  rw [OriginOfActionTests.actual]
  apply eq_true
  exact ⟨⟨by decide,rfl⟩,rfl,.inl rfl⟩

end Limit
end Ethica.Proofs.III.ActiveJoyTests
