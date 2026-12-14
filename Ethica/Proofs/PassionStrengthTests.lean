import Ethica.Proofs.PassionStrength
import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.IV.PassionStrengthTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open PassionStrength

namespace One
open ActiveLimitTests

/-- Body 1 continues to offer its contribution to exercise 6 in
every setting, even where a second contribution fails. -/
theorem unchanged (n m : Nat) : mine d account panel n = mine d account panel m := by
  have on (k) : account.exerts (d.date k) observer.subject 6 :=
    ⟨⟨rfl,by simp [observer,HelpfulImageTests.o]⟩,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩)))⟩
  funext e
  apply propext
  exact and_congr_right fun eq => by
    change e = 6 at eq
    rw [eq]
    exact iff_of_true (on n) (on m)

theorem lost : force circuit 0 1 false 6 := ⟨rfl,ActiveLimitTests.contrast.2.2.1⟩

/-- The very restorative call whose inputs escape the subject
can also be varied by withdrawing outside support alone. -/
theorem passiveRenewal :
    OriginOfAction.passion (d.during 1) history rule 11 true ∧
    difference circuit 0 1 0 false 6 ∧
    ∃ s t, s 0 = t 0 ∧ contrastAt circuit 0 false s t :=
  ⟨ActiveLimitTests.contrast.2.2.2.1,renewed circuit (good 0) (good 1) (unchanged 0 1) lost⟩

theorem quiet (e : Nat) : ¬ force circuit 0 0 false e := by
  rw [readings circuit (good 0) (good 0)]
  exact fun hit => hit.2 hit.1

/-- These are alternative sequences of trials, not successive
days in the original numbering. In both the first trial loses
the exercise. In the second sequence the partner then resumes. -/
def stays (_ : Nat) := 1
def ends : Nat → Nat
  | 0 => 1
  | _ => 0

theorem persistence :
    OriginOfAction.passion (d.during 1) history rule 11 true ∧
    Capacity (force circuit 0 1 false) 1 ∧ Capacity (force circuit 0 0 false) 0 ∧
    (∀ h, persists circuit 0 stays false h) ∧ ¬ persists circuit 0 ends false 1 ∧
    (∃ k e, difference circuit 0 (stays k) (ends k) false e ∨
      difference circuit 0 (ends k) (stays k) false e) := by
  have long (h) : persists circuit 0 stays false h := fun _ _ => ⟨6,lost⟩
  have short : ¬ persists circuit 0 ends false 1 := by
    intro all
    obtain ⟨e,yes⟩ := all 1 (Nat.le_refl _)
    exact quiet e yes
  refine ⟨ActiveLimitTests.contrast.2.2.2.1,CapacityTests.single 6 lost (fun _ yes => yes.1),
    CapacityTests.empty quiet,long,short,?_⟩
  apply ((IV.p5 circuit (b := false) (good 0) (s := stays) (fun k => good (stays k))).2.2
    ends (fun k => good (ends k)) (fun _ => unchanged _ _)).2
  intro eq
  exact short ((congrFun (congrArg (fun a => a.2.2) eq) 1).mp (long 1))

/-- A different status under III.1 need not change any numerical
feature. The precise observer knows which input failed. -/
theorem sameForce :
    OriginOfAction.passion (d.during 1) history rule 11 true ∧
    ActiveJoy.active Detail.precise 1 6 ∧
    ∀ b s, course circuit 0 b s = course Detail.precise 0 b s := by
  refine ⟨ActiveLimitTests.contrast.2.2.2.1,?_,?_⟩
  · exact Detail.paired.2.2.2.2.2.2.1
  intro b s
  have eq : (fun k => force circuit 0 (s k) b) =
      (fun k => force Detail.precise 0 (s k) b) := by
    funext k
    rw [readings circuit (good 0) (good _),readings Detail.precise (Detail.ok 0) (Detail.ok _)]
    rfl
  exact congrArg (fun a : Nat → Nat → Prop =>
    (fun k => Fits (a k),fun k => moreWays (a k) (a (k+1)),
      fun h => ∀ k, k ≤ h → ∃ e, a k e)) eq

end One

namespace Two
open StrengthOfDesireTests HelpfulImageTests

/-- From a common origin with neither exercise, the two settings
restore one or both. The contribution of the body is identical. -/
theorem matched : mine d account panel 3 = mine d account panel 2 := by
  funext e
  apply propext
  apply and_congr_right
  rintro (rfl|rfl) <;> simp [account,d,stage,o,acts,live]

theorem level (n : Nat) (h : 2 ≤ n) :
    force circuit 4 n true = body d account panel n := by
  rw [readings circuit (StrengthOfDesireTests.good 4 (by decide))
    (StrengthOfDesireTests.good n h)]
  exact funext fun e => propext (and_iff_left (at4 e))

def rises : Nat → Nat
  | 0 => 3
  | _ => 2

/-- One more returning call, one more thought, the same duration.
The two useful controls may even coincide. -/
theorem flatDuration :
    grows circuit 4 rises true 0 ∧ ¬ grows circuit 4 (fun _ => 3) true 0 ∧
    (∀ h, persists circuit 4 rises true h ∧ persists circuit 4 (fun _ => 3) true h) ∧
    Capacity (circuit.wants (means true) 4 3 true) 1 ∧
    Capacity (circuit.wants (means true) 4 2 true) 1 ∧
    difference circuit 4 2 3 true 6 := by
  have small : force circuit 4 3 true 5 := by rw [level 3 (by decide),at3]
  have large : force circuit 4 2 true 5 := by rw [level 2 (by decide),at2]; exact .inl rfl
  refine ⟨?_,fun ⟨_,yes,no⟩ => no yes,fun _ => ⟨?_,fun _ _ => ⟨5,small⟩⟩,
    smallKeep true,both true true,?_⟩
  · change moreWays (force circuit 4 3 true) (force circuit 4 2 true)
    rw [level 3 (by decide),level 2 (by decide)]
    exact ⟨2,cap2.1,fun yes => (by decide : ¬ 2 ≤ 1) (cap3.2 2 yes)⟩
  · intro k _
    cases k
    · exact ⟨5,small⟩
    exact ⟨5,large⟩
  · apply locate circuit (StrengthOfDesireTests.good 4 (by decide))
      (StrengthOfDesireTests.good 2 (by decide)) (StrengthOfDesireTests.good 3 (by decide)) matched.symm
    · rw [level 2 (by decide),at2]; exact .inr rfl
    rw [level 3 (by decide),at3]; decide

end Two

end Ethica.Proofs.IV.PassionStrengthTests
