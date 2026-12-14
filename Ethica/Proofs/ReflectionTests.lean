import Ethica.Proofs.ImaginationTests
import Ethica.Proofs.Reflection

namespace Ethica.Proofs.III.StrivingTests

open I.Witness V

theorem activePair :
    let joy := contemplativeJoy experience play state blank
    let desire := prompted experience play state 2
    activeAffect blank reflected experience.here joy ∧
    activeAffect blank reflected experience.here desire ∧
    (∃ t, ¬ joy t ∧ ¬ desire t) ∧
    Passive confused ∧ II.CanDoubt confused experience.here := by
  obtain ⟨absent, joyful, _, desiring⟩ :=
    reflectiveAction experience play state laws alive corresponds localEvidence canRemove
      (a := 2) rfl
  exact ⟨joyful, desiring, absent, bothConditions.2.2.2.1, bothConditions.2.2.2.2.2.2⟩

theorem sharperView :
    growth blank reflected experience.here ∧
    moreLearned blank reflected (id : TestCase → TestCase) experience.here ∧
    ¬ growth reflected reflected experience.here ∧ II.SelfKnowledge experience := by
  have aware := bothConditions.2.2.2.2.1
  have self : II.SelfKnowledge experience := fun t same =>
    (alive t).mpr ((continuesProfile play laws _ _ _).mp (aware t same)).1
  refine ⟨activePair.1.1.1.1, sharper (fun _ _ _ => rfl)
    (fun _ _ eq => congrArg reflected eq) ⟨(true,true),rfl,?_⟩, ?_, self⟩
  · exact (by decide : (true,false) ≠ (true,true))
  · rintro ⟨_, q, prior, lost⟩
    exact lost prior

theorem blockedPlan :
    growth (blank : Bool → Unit) id true ∧
    ¬ growth (@Prod.snd Bool Bool) Prod.fst (true,true) := by
  have origin : Motivated play observer.mind alone :=
    ⟨_, (strivingProfile play laws observer.mind _).mpr rfl, .attempt none⟩
  have loss := lostDistinction play laws observer.mind (u := alone) origin (fun _ => id)
    id blank true (fun _ t => t = true)
    (fun _ _ _ _ same => Eq.symm same) (fun yes => Bool.false_ne_true (yes false rfl))
  refine ⟨loss.2.mpr (fun _ _ => rfl), fun exchange => ?_⟩
  have knowSecond : knows (@Prod.snd Bool Bool) (true,true) (fun p => p.2 = true) :=
    fun _ same => Eq.symm same
  exact Bool.false_ne_true (exchange.1 _ knowSecond (true,false) rfl)

/-- Forgetting a bit can be known perfectly. An adequate judgment
that the loss occurred need not recover the bit itself. -/
theorem awareOfLoss :
    let loss := growth (blank : Bool → Unit) id
    judged blank true loss ∧ ¬ activeAffect id blank true loss := by
  intro loss
  have always (s : Bool) : loss s := by
    refine ⟨preserves (fun _ _ _ => rfl) _, fun t => s = t,
      fun _ same => same, fun prior => ?_⟩
    have eq : s = !s := prior (!s) rfl
    cases s <;> cases eq
  refine ⟨(judgedIff _ _ _).mpr ⟨always _, fun s t _ => propext
    ⟨fun _ => always t,fun _ => always s⟩⟩, fun active => ?_⟩
  rcases activeJudgment id blank true loss .pain (fun _ => id) active with eq | eq <;> cases eq

end Ethica.Proofs.III.StrivingTests
