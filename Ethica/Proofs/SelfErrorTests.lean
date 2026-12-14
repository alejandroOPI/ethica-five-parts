import Ethica.Proofs.SelfError
import Ethica.Proofs.PrivationTests

namespace Ethica.Proofs.IV.SelfErrorTests

open PartIV SelfError II.Tests

/-- The evidence distinguishes the middle level from both extremes.
At either extreme the estimate can err in either direction depending
on which of the two compatible endpoints the subject selects. -/
def middle (t : Fin 3) := decide (t.val = 1)

def sparse (high : Bool) : II.Judgment (Fin 3) Bool Nat where
  signal := middle
  reality := Fin.val
  interpret bit := if bit then 1 else if high then 2 else 0
  supported s := by
    by_cases h : middle s = true
    · exact ⟨1,h,by rw [h]; rfl⟩
    · have atEnd := Bool.eq_false_iff.mpr h
      cases high
      · exact ⟨0,atEnd,by rw [atEnd]; rfl⟩
      · exact ⟨2,atEnd,by rw [atEnd]; rfl⟩

def actual (high : Bool) : Fin 3 := if high then 0 else 2

theorem twoEnds (high : Bool) :
    error (estimate (sparse high) (actual high)) ((sparse high).reality (actual high)) = 2 := by
  cases high <;> rfl

/-- Every cut in the scale is unsettled, yet the subject knows
that the answer is not one. All three levels occur. -/
theorem gap (high : Bool) :
    let j := sparse high
    let s := actual high
    thresholds j s 2 ∧ ¬ possible j s 1 ∧ ¬ ignorant j s := by
  intro j s
  have limit (t) : j.reality t ≤ 2 := Nat.le_of_lt_succ t.isLt
  obtain ⟨_,cuts,_⟩ := extreme j s 2 (by decide) limit (twoEnds high)
  have absent : ¬ possible j s 1 := by
    rintro ⟨t,eq,one⟩
    have atEnd : j.signal s = false := by cases high <;> rfl
    change t.val = 1 at one
    exact Bool.false_ne_true (atEnd.symm.trans (eq.symm.trans (decide_eq_true one)))
  exact ⟨cuts,absent,fun all => absent ((allLevels j s).mp all 1)⟩

def record (t : Fin 3) (_ : Unit) := if middle t then 1 else 2

/-- Realize the erroneous answers in the model of positive ideas
of II.35, even with every stock of ideas admitted. -/
theorem prompted (high : Bool) (k : Nat) (positive : 0 < k) (le : k ≤ 2) :
    let j := sparse high
    let s := actual high
    let b := II.PrivationTests.book record
    let q := fun t => k ≤ estimate j s ↔ k ≤ j.reality t
    b.correct s () ∧ b.mistaken (fun _ => True) (· = 9) () q s ∧
      openQuestion j s (k ≤ ·) := by
  intro j s b q
  have fits : PartII.Determines j.signal b.about := by
    intro u v same
    change middle u = middle v at same
    funext w
    change record u w = record v w
    simp only [record,same]
  have shown : b.idea s () = 9 := by cases high <;> rfl
  have limit (t) : j.reality t ≤ 2 := Nat.le_of_lt_succ t.isLt
  have bad := (extreme j s 2 (by decide) limit (twoEnds high)).1 k positive le
  obtain ⟨ok,iff,loss⟩ := privation j s b (soundWorld _) (II.PrivationTests.faithfulBook _)
    (fun _ => True) (· = 9) () shown fits (k ≤ ·)
  exact ⟨ok (),iff.mpr bad,(loss (iff.mpr bad)).1⟩

/-- Removing the information about the middle level is a genuine
loss, yet a lucky guess now gets every answer right. -/
def blind : II.Judgment (Fin 3) Unit Nat := ⟨fun _ => (),Fin.val,fun _ => 0,fun _ => ⟨0,rfl,rfl⟩⟩

theorem lucky :
    ignorant blind 0 ∧ II.Accurate blind 0 ∧
    (∀ s t, (sparse true).signal s = (sparse true).signal t → blind.signal s = blind.signal t) ∧
    possible blind 0 1 ∧ ¬ possible (sparse true) 0 1 :=
  ⟨(allLevels blind 0).mpr (fun t => ⟨t,rfl,rfl⟩),rfl,
    fun _ _ _ => rfl,⟨1,rfl,rfl⟩,(gap true).2.1⟩

end Ethica.Proofs.IV.SelfErrorTests
