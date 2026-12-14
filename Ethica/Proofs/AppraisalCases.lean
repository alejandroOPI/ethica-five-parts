import Ethica.Proofs.AppraisalRange
import Ethica.Proofs.FlatteryTests

namespace Ethica.Proofs.IV.AppraisalCases

open PartIV Ranking SelfError

/-- Two pairs get different reports. The first pair estimates one
when the true value is zero or one. The second estimates zero when
the true value is zero or three. -/
def group : II.Judgment (Bool × Bool) Bool Nat where
  signal := Prod.fst
  reality t := if t.1 then (if t.2 then 3 else 0) else t.2.toNat
  interpret b := if b then 0 else 1
  supported s := ⟨(s.1,!s.1),rfl,by cases s with | mk b c => cases b <;> rfl⟩

/-- Even granting the appropriate cause, the largest overestimate
leaves a genuine threshold settled. A larger underestimate occurs. -/
theorem cohort {love : Prop} (cause : love) :
    let s := (false,false)
    (capped 3).pride (group.reality s) (estimate group s) love ∧
    greatest s (over group) ∧
    ¬ greatest s (fun t => error (estimate group t) (group.reality t)) ∧
    (capped 3).test (2 ≤ ·) ∧ ¬ unresolved group s (2 ≤ ·) := by
  intro s
  refine ⟨⟨cause,by change 0 ≤ 1 ∧ ¬ 1 ≤ 0; decide⟩,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩
    cases a <;> cases b <;> decide
  · intro biggest
    rcases (observed group s).mp biggest with h|h
    · exact (by decide : ¬ 3 ≤ 1) (h.2 (true,true))
    · exact (by decide : ¬ 1 ≤ 0) (h.2 s)
  · refine ⟨?_,⟨2,by decide⟩,0,by decide⟩
    intro a b le
    change min a 3 ≤ min b 3 at le
    omega
  · rintro ⟨⟨a,b⟩,eq,diff⟩
    change false = a at eq
    subst a
    apply diff
    cases b <;> decide

/-- Holding the subject at two, the highest opinion is nearer
the truth than the lowest opinion. -/
theorem asymmetry :
    ¬ (∀ n, n ≤ 3 → error n 2 ≤ error 3 2) ∧
    (∀ n, n ≤ 3 → error n 2 ≤ error 0 2) := by
  have bounds := sameSubject 2 3 (by decide)
  rw [bounds.1,bounds.2]
  decide

/-- Connect the choice rule in IV.57 to the extreme case of IV.55.
A subject at the bottom chooses the very top exactly when the report
leaves it open. Favor supplies the causal reading used here. -/
theorem top {S O X : Type} {j : II.Judgment S O Nat} {s : S} {v : III.Outlook X}
    (favor : Flattery.Favor j s v) {cap : Nat} (positive : 0 < cap)
    (bound : ∀ t, j.reality t ≤ cap) (bottom : j.reality s = 0) :
    (capped cap).extreme (j.reality s) (estimate j s) (Nonempty (Flattery.Favor j s v)) False ↔
      possible j s cap := by
  obtain ⟨t,eq,hit⟩ := (facts j s).2
  have within : estimate j s ≤ cap := hit ▸ bound t
  rw [atLimit (bound s) within,bottom]
  have endPoint : error (estimate j s) 0 = estimate j s := by simp [error]
  rw [endPoint]
  constructor
  · exact fun h => ⟨t,eq,hit.trans h.2⟩
  · rintro ⟨u,same,high⟩
    have best := favor.best u same.symm
    rw [← favor.chosen,high] at best
    have topLe : cap ≤ estimate j s :=
      Nat.le_of_not_gt (fun lt => Nat.not_lt_of_ge best (favor.rises _ _ lt))
    exact ⟨Or.inl ⟨⟨favor⟩,Nat.lt_of_lt_of_le positive topLe⟩,Nat.le_antisymm within topLe⟩

open FlatteryTests

/-- Hold both the opinion and its cause fixed. The judgment
in the visitor example is extreme on one scale only. -/
theorem scope :
    let j := assessment true
    let love := Nonempty (Flattery.Favor j false (outlook 2))
    (capped 1).extreme (j.reality false) (estimate j false) love False ∧
    ¬ (capped 2).extreme (j.reality false) (estimate j false) love False ∧
    (∀ q, (capped 1).test q → unresolved j false q) := by
  intro j love
  have bound (n : Nat) (pos : 0 < n) (b) : j.reality b ≤ n := by
    cases b
    · exact Nat.zero_le _
    · exact pos
  have high := (top (favor 2) (Nat.zero_lt_one) (bound 1 Nat.zero_lt_one) rfl).mpr
    ⟨true,rfl,rfl⟩
  refine ⟨high,?_,(p55 _ _ _ high).2.2.1⟩
  intro wide
  obtain ⟨b,_,two⟩ := (top (favor 2) (by decide : 0 < 2) (bound 2 (by decide)) rfl).mp wide
  exact (by decide : ¬ 2 ≤ 1) (two ▸ bound 1 Nat.zero_lt_one b)

end Ethica.Proofs.IV.AppraisalCases
