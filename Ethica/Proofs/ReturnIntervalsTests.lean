import Ethica.Proofs.ReturnIntervals
import Ethica.Proofs.ReturnedJoyTests

namespace Ethica.Proofs.III.ReturnIntervalsTests
open ReturnIntervals ReturnedJoyTests PromotingActionTests RequitedLoveTests

private abbrev rating := ReturnedJoyTests.scale

/-- Ranking individual steps misses the comparison between
two small gains together and one larger gain. -/
def staircase (bonus : Bool) (k : Nat) :=
  if k ≤ 1 then k else if k = 2 then 3 else if bonus then 4*k - 5 else 3*k - 3

theorem steps :
    (∀ b a c, a < c → staircase b a < staircase b c) ∧
    (∀ a c, staircase false (a+1) - staircase false a <
      staircase false (c+1) - staircase false c ↔
      staircase true (a+1) - staircase true a < staircase true (c+1) - staircase true c) ∧
    ¬ apart (staircase false) (staircase true) 3 := by
  refine ⟨?_,?_,fun h => ?_⟩
  · intro b a c ac
    cases b <;> simp only [staircase] <;> (repeat' split) <;> omega
  · intro a c
    simp only [staircase]
    (repeat' split) <;> omega
  · exact (by decide : ¬ (staircase false 2 - staircase false 0 <
      staircase false 3 - staircase false 2 ↔ staircase true 2 - staircase true 0 <
      staircase true 3 - staircase true 2))
      (h 0 2 2 3 (by decide) (by decide) (by decide) (by decide) (.inl (by decide)))

/-- The fixed pair of scales in the reports agrees through
level two. Crossing the third level admits the actual reversal. -/
theorem cutoff (n : Nat) : apart (rating false) (rating true) n ↔ n ≤ 2 := by
  constructor
  · intro all
    by_cases small : n ≤ 2
    · exact small
    have bad := all 2 3 0 2 (by decide) (by decide) (by omega) (by omega) (.inr (by decide))
    exact (by decide : ¬ (rating false 3 - rating false 2 < rating false 2 - rating false 0 ↔
      rating true 3 - rating true 2 < rating true 2 - rating true 0)) bad |>.elim
  intro small a b c d ab cd bn dn _
  simp [rating,ReturnedJoyTests.scale,show ¬2 < a by omega,show ¬2 < b by omega,show ¬2 < c by omega,
    show ¬2 < d by omega]

theorem differentStarts :
    let s := report 1 2
    let t := report 0 2
    s.start ≠ t.start ∧ s.pleased plan 4 ∧ t.pleased plan 4 ∧
    s.heard.depicted.joy < t.heard.depicted.joy ∧ s.glory plan 4 < t.glory plan 4 := by
  intro s t
  have active := (PromotingActionTests.settings true).2.1
  have one := (s.shared plan 4 active rfl (tag true 4) rfl (happy _ _ (by decide))).2
  have two := (t.shared plan 4 active rfl (tag true 4) rfl (happy _ _ (by decide))).2
  have compare := transfer s t plan 2 4 one two
    (by unfold s; rw [origin,endAt]; decide) (by unfold t; rw [origin,endAt]; decide)
    (by unfold s; rw [endAt]; decide) (by unfold t; rw [endAt]; decide) rfl rfl ((cutoff 2).mpr (by decide))
  have smaller : s.heard.depicted.joy < t.heard.depicted.joy := by
    rw [s.amounts.1,t.amounts.1]
    unfold s t
    rw [origin,origin,endAt,endAt]
    change rating false 2 - rating false 1 < rating false 2 - rating false 0
    decide
  exact ⟨by unfold s t; rw [origin,origin]; decide,one,two,smaller,compare.mp smaller⟩

end Ethica.Proofs.III.ReturnIntervalsTests
