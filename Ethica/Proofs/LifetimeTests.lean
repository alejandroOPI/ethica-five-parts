import Ethica.Proofs.Continuity
import Ethica.Proofs.IndefiniteTests

namespace Ethica.Proofs.V.LifetimeTests

open I.Witness III.StrivingTests
open III.IndefiniteTests (program duration born)

def clock := III.IndefiniteTests.life false

def life (w : Nat) := storyOf (w+1) (Nat.succ_pos _)

/-- The body in the finite biography and the subject of the clock
experiment have the same dated presence at every tick. -/
theorem synchronized (w n : Nat) :
    clock.present 1 w n ↔ (life w).embodied n := by
  rw [life,bodyDates]
  exact ⟨fun yes => Nat.lt_succ_of_le (yes rfl (Or.inl rfl)),
    fun yes _ _ => Nat.le_of_lt_succ yes⟩

/-- Keep the subject, mind and response law fixed across biographies.
Each requested horizon is covered, with an actual memory at the next
tick. Beyond that there is a last day. Formal content persists even
when a candidate has two names and no memory is left. -/
theorem anyHorizon (k : Nat) :
    ∃ w, program 1 0 = program 1 w ∧
      (∀ t, t ≤ k+1 → clock.present 1 w t ∧ (life w).embodied t) ∧
      (life w).remembers (k+1) 1 ∧
      Timeless order observer.mind ∧
      (∀ n, constituent tagged observer n ↔ tagged.response n = formalContent tagged observer) ∧
      constituent tagged observer (1,true) ∧ (1,true) ≠ tagged.essence observer.body ∧
      ∀ t, w < t → ¬ (life w).embodied t ∧ ∀ y, ¬ (life w).remembers t y := by
  obtain ⟨w,fixed,all⟩ := III.beyond _ _ _ (duration false) (born false 0) (k+1)
  rw [Nat.zero_add] at all
  have later := (bodyDates (w+1) (k+1) (Nat.succ_pos _)).mp
    ((synchronized _ _).mp (all _ (Nat.le_refl _)))
  obtain ⟨⟨_,_,_,timeless,_⟩,criterion,_,stop⟩ :=
    p23 tagged laws observer (life w)
  refine ⟨w,fixed,fun t le => ⟨all t le,(synchronized _ _).mp (all t le)⟩,
    (recognized _ _ _ later (Nat.succ_pos _)).1,timeless,
    criterion,(criterion _).mpr rfl,doubleLabel.2.2,?_⟩
  intro t late
  have dead : ¬ (life w).embodied t :=
    mt (bodyDates (w+1) t (Nat.succ_pos _)).mp (Nat.not_lt_of_ge late)
  exact ⟨dead,(stop t dead).2.2.2⟩

theorem noPermanentMemory : ¬ ∃ w, ∀ k, ∃ y, (life w).remembers (k+1) y := by
  rintro ⟨w,all⟩
  obtain ⟨y,remember⟩ := all w
  have gone : ¬ (life w).embodied (w+1) :=
    mt (bodyDates (w+1) (w+1) (Nat.succ_pos _)).mp (Nat.lt_irrefl _)
  exact ((life w).silence ground.cognition gone y).2 remember

end Ethica.Proofs.V.LifetimeTests
