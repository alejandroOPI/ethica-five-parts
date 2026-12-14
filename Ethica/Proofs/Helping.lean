import Ethica.Proofs.Restraint
import Ethica.Proofs.Agency

namespace Ethica.Proofs.IV

open III Recruitment

variable {X F : Type}

/-- Under the valuation of IV.18 the first n gains have an advantage
over the first n losses. Does one further loss suffice to erase it? -/
def advantage (c : Scene X) (n : Nat) := work c true n - work c false n

theorem firstExtra (c : Scene X) (n : Nat) (someGain : 0 < n) :
    work c true n < work c false (n+1) ↔
      advantage c n < c.a.mental (c.a.events c.a.neutral - (n+1)) := by
  have more := pairedWork c n someGain
  rw [advantage,work]
  simp only [Bool.false_eq_true,ite_false]
  omega

/-- With room for at least one greater loss, the first such loss
decides whether every greater loss has more force than this gain. -/
theorem allLarger (c : Scene X) (n : Nat) (someGain : 0 < n)
    (room : n < c.a.events c.a.neutral) :
    (∀ m, n < m → m ≤ c.a.events c.a.neutral → work c true n < work c false m) ↔
      advantage c n < c.a.mental (c.a.events c.a.neutral - (n+1)) := by
  rw [← firstExtra c n someGain]
  refine ⟨fun all => all (n+1) (Nat.lt_succ_self _) room,fun first m more feasible => ?_⟩
  apply Nat.lt_of_lt_of_le first
  clear feasible
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (show n+1 ≤ m+1 from more) with eq | lt
    · rw [eq]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (by rw [work]; exact Nat.le_add_right _ _)

/-- At equal distances, love strictly wins if it can be acted on.
At the next step, restraint alone wins exactly when the added
weight exceeds the advantage IV.18 gives to joy. -/
theorem helping (q : Dilemma X F) (love : q.attitude true) (path : q.act.imagined true)
    (benefit : q.alters true) (restore : q.danger.restores) (fear : q.deter)
    (next : q.cost = q.motiveSize true + 1) :
    let n := q.motiveSize true
    q.prevails true (work q.c true n) (work q.c false n) true ∧
    ¬ q.prevails true (work q.c true n) (work q.c false n) false ∧
    (¬ q.prevails true (work q.c true n) (work q.c false q.cost) true ↔
      advantage q.c n < q.c.a.mental (q.c.a.events q.c.a.neutral - (n+1))) := by
  intro n
  have increase : q.c.gain := (q.impulse true love (by simp)).2
  have gain : 0 < n := Nat.sub_pos_of_lt ((scaleComparison q.c.a.bodyScale _ _).mp increase)
  have act := (q.attempt true love (by simp) path).2.2.mpr benefit
  have test := q.rivalry true act restore
  have more := pairedWork q.c n gain
  refine ⟨(test _ _).1.mpr (fun _ => Nat.le_of_lt more),
    fun h => Nat.not_le_of_lt more (((test _ _).2.mp h).2),?_⟩
  rw [next,(test _ _).1,← firstExtra q.c n gain]
  exact ⟨fun no => Nat.lt_of_not_ge fun le => no fun _ => le,
    fun better h => Nat.not_le_of_lt better (h fear)⟩

end Ethica.Proofs.IV
