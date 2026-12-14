import Ethica.Proofs.PraisedEstimate
import Ethica.Proofs.MisplacedEsteem

namespace Ethica.Proofs.IV
open II SelfError PraisedEstimate

namespace ExtremeRevision

variable {S B : Type} {j : Judgment S B Nat} {s : S} {top : Nat}

/-- Every level of this particular capacity remains possible. -/
def ignorant (j : Judgment S B Nat) (s : S) (top : Nat) :=
  ∀ k, k ≤ top → possible j s k

theorem unsettled (blind : ignorant j s top) {q : Nat → Prop}
    (varies : ∃ k, k ≤ top ∧ q k ≠ q (j.reality s)) :
    ¬ Profiles.Settled j.signal (fun t => q (j.reality t)) s := by
  obtain ⟨k,le,diff⟩ := varies
  obtain ⟨t,same,eq⟩ := blind k le
  exact fun known => diff ((congrArg q eq.symm).trans (known t same.symm).symm)


/-- In fact ignorance is exactly the failure to settle any informative
question on the scale. Ask about the single missing value for the converse. -/
theorem criterion : ignorant j s top ↔ ∀ q : Nat → Prop,
    (∃ k, k ≤ top ∧ q k ≠ q (j.reality s)) →
    ¬ Profiles.Settled j.signal (fun t => q (j.reality t)) s := by
  refine ⟨fun h _ => unsettled h, ?_⟩
  intro h k le
  apply Classical.byContradiction
  intro no
  have lacks : ∀ t, j.signal s = j.signal t → j.reality t ≠ k :=
    fun t same eq => no ⟨t,same.symm,eq⟩
  exact h (· = k) ⟨k,le,fun eq => lacks s rfl (eq.mp rfl)⟩
    (fun t same => propext (iff_of_false (lacks s rfl) (lacks t same)))

/-- A single jump could cross a missing level. The policy in IV.49
tests each next estimate, so the bound on the final value is exact. -/
theorem reaches (allowed : Nat → Prop) (cap fuel prior : Nat)
    (start : prior ≤ cap) :
    advance allowed cap fuel prior = cap ↔
    cap ≤ prior + fuel ∧ ∀ k, prior < k → k ≤ cap → allowed k := by
  induction fuel generalizing prior with
  | zero =>
    rw [advance]
    exact ⟨fun eq => ⟨by omega,fun k low high => by omega⟩,fun h => by omega⟩
  | succ fuel ih =>
    rw [advance]
    split
    · rename_i step
      rw [ih (prior+1) step.1]
      constructor
      · intro h
        refine ⟨by omega,fun k low high => ?_⟩
        by_cases eq : k = prior+1
        · exact eq.symm ▸ step.2
        exact h.2 k (by omega) high
      exact fun h => ⟨by omega,fun k low => h.2 k (by omega)⟩
    rename_i stop
    refine ⟨fun eq => ⟨by omega,fun k low high => by omega⟩,fun h => ?_⟩
    apply Classical.byContradiction
    intro ne
    exact stop ⟨by omega,h.2 _ (by omega) (by omega)⟩

/-- Read the number of exercises from the lower endpoint for pride,
and the number of missing exercises from the upper endpoint for dejection. -/
def level (top : Nat) (pride : Bool) (n : Nat) := if pride then n else top - n

noncomputable def steps (j : Judgment S B Nat) (s : S) (top fuel : Nat) (pride : Bool) :=
  advance (fun n => possible j s (level top pride n)) top fuel 0

theorem upward (zero : j.reality s = 0) (accurate : Accurate j s) (fuel : Nat) :
    steps j s top fuel true = estimate (revise j top fuel) s := by
  change advance (possible j s) top fuel 0 =
    advance (possible j s) top fuel (estimate j s)
  rw [show estimate j s = 0 from accurate.trans zero]

end ExtremeRevision
open ExtremeRevision

/-- IV.55 on one bounded ability. Use the same support test in both
directions. The account concerns the extent of the error, leaving the
emotional origin of the movement to a separate argument. -/
theorem extremeRevision {S B : Type} (j : Judgment S B Nat) (s : S)
    (top fuel : Nat) (pride : Bool) (start : j.reality s = level top pride 0) :
    steps j s top fuel pride = top ↔
      top ≤ fuel ∧ ∀ q : Nat → Prop,
        (∃ k, k ≤ top ∧ q k ≠ q (j.reality s)) →
        ¬ Profiles.Settled j.signal (fun t => q (j.reality t)) s := by
  rw [← criterion,steps,reaches _ _ _ _ (Nat.zero_le _),Nat.zero_add]
  apply and_congr_right
  intro _
  constructor
  · intro h k le
    have every : ∀ n, n ≤ top → possible j s (level top pride n) := by
      intro n hi
      cases n with
      | zero => rw [← start]; exact (facts j s).1
      | succ n => exact h _ (by omega) hi
    cases pride
    · have eq : level top false (top - k) = k := by simp [level]; omega
      exact eq ▸ every (top - k) (by omega)
    exact every k le
  exact fun all k _ le => all _ (by cases pride <;> simp [level,le])

end Ethica.Proofs.IV
