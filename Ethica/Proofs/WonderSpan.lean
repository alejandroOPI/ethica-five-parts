import Ethica.Proofs.Wonder

namespace Ethica.Proofs.III.WonderSpan

open I II Coactivation BodilyDispositions Imagery RecalledAffect AttentionSpan Wonder

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {a : Archive X K}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {p q : Nat → X} {k n : Nat}

private theorem first {P : Nat → Prop} (some : ∃ j, P j) :
    ∃ j, P j ∧ ∀ u, u < j → ¬ P u := by
  obtain ⟨j,yes⟩ := some
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases prior : ∃ u, u < j ∧ P u
    · obtain ⟨u,lt,hit⟩ := prior
      exact ih u lt hit
    exact ⟨j,yes,fun u lt hit => prior ⟨u,lt,hit⟩⟩

variable (old fresh : Look d r a marks excludes)

/-- The grip can plateau, or even increase between two
observations. A positive level cannot persist as a lower bound. -/
def fades := ∀ j, 0 < old.hold j → ∃ t, j < t ∧ old.hold t < old.hold j

theorem releases (weak : fades old) (j : Nat) : ∃ t, j ≤ t ∧ old.hold t = 0 := by
  generalize eq : old.hold j = m
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    by_cases pos : 0 < old.hold j
    · obtain ⟨t,lt,less⟩ := weak j pos
      obtain ⟨u,le,done⟩ := ih _ (lt_of_lt_of_eq less eq) t rfl
      exact ⟨u,by omega,done⟩
    exact ⟨j,Nat.le_refl _,by omega⟩

/-- Whether the first look fills the observation window. -/
theorem full (run : old.run p) :
    dwell p (k+1) = k+1 ↔ ∀ j, j < k → ¬ ∃ y, old.wins j y := by
  refine ⟨fun all j lt win => ?_,old.remains run⟩
  obtain ⟨t,⟨small,move⟩,earlier⟩ := first (P := fun u => u < k ∧ ∃ y, old.wins u y)
    ⟨j,lt,win⟩
  have quiet : ∀ u, u < t → ¬ ∃ y, old.wins u y :=
    fun u le yes => earlier u le ⟨by omega,yes⟩
  have cut := old.duration run quiet move (show t+1 ≤ k+1 by omega)
  omega

private theorem monotone (le : k ≤ n) : dwell p k ≤ dwell p n := by
  have cap (j : Nat) : dwell p j ≤ j := by
    induction j with
    | zero => simp [dwell]
    | succ j ih => rw [dwell]; split <;> omega
  induction le with
  | refl => exact Nat.le_refl _
  | step le ih =>
    rw [dwell]
    split
    · exact Nat.le_trans ih (Nat.le_succ_of_le (cap _))
    exact ih

/-- An arbitrary window after a first release. A single
familiar cue on the new object may still defeat strictness. -/
theorem compare (run : old.run p) (other : fresh.run q)
    (quiet : ∀ j, j < k → ¬ ∃ y, old.wins j y)
    (cut : ∃ y, old.wins k y) (time : k+1 < n) :
    dwell p n < dwell q n ↔ ∀ j, j ≤ k → ¬ ∃ y, fresh.wins j y := by
  rw [old.duration run quiet cut (Nat.le_of_lt time)]
  constructor
  · intro longer j le win
    obtain ⟨t,⟨small,move⟩,earlier⟩ := first (P := fun u => u ≤ k ∧ ∃ y, fresh.wins u y)
      ⟨j,le,win⟩
    have none : ∀ u, u < t → ¬ ∃ y, fresh.wins u y :=
      fun u lt yes => earlier u lt ⟨by omega,yes⟩
    rw [fresh.duration other none move (by omega)] at longer
    omega
  intro no
  have all := fresh.remains other (k := k+1) (fun j lt => no j (by omega))
  have bound := monotone (p := q) (show k+1+1 ≤ n by omega)
  omega

/-- No immediate priority. Each familiar look has a finite
threshold shared by all its runs. It need not be uniform over
different observers or follow from the archive alone. -/
theorem eventual (h : Ground f) (reg : d.Registered r o.subject)
    (known : old.familiar) (weak : fades old)
    (salient : ∀ y, old.suggests y → 0 < old.pull y)
    (novel : ∀ z, fresh.focus z → fresh.singular z) :
    ∃ k, (∃ y, old.wins k y) ∧ ∀ p q, old.run p → fresh.run q → ∀ n,
      dwell p n = min n (k+1) ∧ dwell q n = n ∧
        (dwell p n < dwell q n ↔ k+1 < n) := by
  obtain ⟨z,y,pair⟩ : ∃ z y, old.paired z y := by
    rcases known with ⟨y,met⟩|all
    · exact ⟨_,y,met⟩
    obtain ⟨z,chosen⟩ := old.attend
    exact ⟨z,all z chosen⟩
  have seen := old.recalled h reg pair
  obtain ⟨t,_,flat⟩ := releases old weak 0
  have move : old.wins t y := ⟨seen,flat.symm ▸ salient _ seen⟩
  obtain ⟨k,hit,quiet⟩ := first (P := fun j => ∃ y, old.wins j y) ⟨t,y,move⟩
  refine ⟨k,hit,fun p q run other n => ?_⟩
  have last : dwell q n = n := by
    cases n with
    | zero => rfl
    | succ n => exact fresh.remains other (fun _ _ ⟨y,yes,_⟩ => fresh.absorbed novel ⟨y,yes⟩)
  have len : dwell p n = min n (k+1) := by
    by_cases later : k+1 ≤ n
    · rw [Nat.min_eq_right later]
      exact old.duration run quiet hit later
    rw [Nat.min_eq_left (by omega)]
    cases n with
    | zero => rfl
    | succ n => exact old.remains run (fun j lt => quiet j (by omega))
  exact ⟨len,last,by omega⟩

end Ethica.Proofs.III.WonderSpan
