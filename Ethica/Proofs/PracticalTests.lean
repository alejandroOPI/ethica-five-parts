import Ethica.Proofs.Practical
import Ethica.Proofs.UnderstandingTests
import Ethica.Proofs.ReciprocityTests

namespace Ethica.Proofs.V.PracticalTests

open PartIII PartIV Affect I.Witness IV.ReasonTests IV.OppositionTests III.StrivingTests

theorem practice (known : Bool) :
    (IV.exercises (informedOf known left) (fun w => w.2 = true) ↔ known = true) ∧
    IV.exercises (informedOf known left) (practical first) ∧
    ¬ IV.exercises (informedOf known right) (practical first) ∧
    lesson.means.aims true lesson.expects
      (fun w => IV.exercises (informedOf known (lesson.receives w)) (practical first)) ∧
    preferred known (IV.feasibleReply 1) (fun r => worth ((negative 2).add r)) (positive 1) ∧
    ¬ preferred known (fun b => b = true ∨ b = false) (fun b => IV.proceeds 2 1 b b) false := by
  have result := p41 ground presentation known
  have act := (practicalExercise known left first).mpr ((IV.exerciseIff _ _).mpr tradeoff.1)
  have chosen := (result.generosity (negative 2) (by decide : 0 < 2)
    Nat.zero_lt_one (plan true 1 0)).2
  exact ⟨extraQuestion left (true,false) known,act,
    fun yes => tradeoff.2.1 ((IV.exerciseIff _ _).mp ((practicalExercise _ _ _).mp yes)),
    result.piety lesson complementary first act,(chosen _).mpr rfl,
    fun bad => Bool.false_ne_true ((result.fidelity 2 1 (by decide) _).mp bad)⟩

theorem preservation (known : Bool) (x : Nat) :
    let j : II.Judgment Bool Bool Bool := ⟨id,id,id,fun s => ⟨s,rfl,rfl⟩⟩
    III.Active (extended known j) ∧ living.internal x (play.response (play.essence x) none) := by
  intro j
  have own : IV.ownPower play x (play.essence x) := by
    rw [(IV.priorityOfEffort play laws x).1]
    exact (III.strivingProfile play laws x _).mpr rfl
  exact ((p41 ground presentation known).actions play laws x _ own none j).mpr
    (fun _ _ eq => eq)

/-- The unused label defeats identity of candidates in III.7.
It leaves practical power, its indefinite exercise without a
separable goal, and the rationality test of V.41 intact. -/
theorem unnamedPower (known : Bool) (x : Nat) :
    let j : II.Judgment Bool Bool Bool := ⟨id,id,id,fun s => ⟨s,rfl,rfl⟩⟩
    ¬ III.Distinguishes tagged ∧ (x,true) ≠ tagged.essence x ∧
    IV.ownPower tagged x (x,true) ∧
    (∃ s, III.Continues tagged x (x,true) s ∧ ¬ living.alive (x+1) s) ∧
    III.Active (extended known j) ∧ living.internal x (tagged.response (x,true) none) := by
  intro j
  have own : IV.ownPower tagged x (x,true) := by
    rw [(IV.priorityOfEffort tagged laws x).1]
    exact (indistinguishable.2.2 x).2.1
  have other : ¬ living.alive (x+1) x := Nat.ne_of_lt (Nat.lt_succ_self x)
  exact ⟨indistinguishable.2.1,(indistinguishable.2.2 x).2.2,own,
    (IV.instrumentalSurvival tagged laws x).2.2 (living.alive (x+1)) ⟨x,rfl,other⟩ _ own,
    ((p41 ground presentation known).actions tagged laws x _ own none j).mpr (fun _ _ eq => eq)⟩

/-- If only the less useful option reveals the extra fact,
the other option can cease to dominate it. -/
theorem exclusive :
    IV.adds (informedOf false silent) (informedOf false left) ∧
    ¬ IV.adds (informedOf true silent) (informedOf false left) ∧
    ¬ IV.adds (informedOf false left) (informedOf true silent) := by
  refine ⟨(sameGain _ _ _).mpr learns,?_,?_⟩
  · intro better
    have yes := (extraQuestion silent (true,false) true).mpr rfl
    have also := (IV.exerciseIff _ _).mpr (better.1 _ ((IV.exerciseIff _ _).mp yes))
    exact Bool.false_ne_true ((extraQuestion left (true,false) false).mp also)
  · intro better
    have yes := (practicalExercise false left first).mpr ((IV.exerciseIff _ _).mpr tradeoff.1)
    have also := (IV.exerciseIff _ _).mpr (better.1 _ ((IV.exerciseIff _ _).mp yes))
    have prior := (IV.exerciseIff _ _).mp ((practicalExercise true silent first).mp also)
    exact Bool.false_ne_true (Eq.mpr ((IV.executable _ _).mp prior (false,false) (true,false) rfl) rfl)

end Ethica.Proofs.V.PracticalTests
