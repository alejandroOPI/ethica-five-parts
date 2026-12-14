import Ethica.Proofs.Extremes
import Ethica.Proofs.SelfError

namespace Ethica.Proofs.IV.Ranking

open PartIV SelfError

/-- Identify all names above the top rank. In the applications both
the actual and endorsed values are already within the scale. -/
def capped (cap : Nat) : Ranking Nat where
  le u v := min u cap ≤ min v cap
  refl _ := Nat.le_refl _
  trans := Nat.le_trans
  total _ _ := Nat.le_total _ _

theorem limits {a b cap : Nat} (left : a ≤ cap) (right : b ≤ cap) :
    (capped cap).widest a b ↔ a = 0 ∧ b = cap := by
  rw [ends]
  constructor
  · intro h
    have low : min a cap ≤ min 0 cap := (h 0).1
    have high : min cap cap ≤ min b cap := (h cap).2
    omega
  · rintro ⟨rfl,rfl⟩ z
    simp [capped]
    omega

theorem atLimit {a b cap : Nat} {love sadness : Prop} (left : a ≤ cap) (right : b ≤ cap) :
    (capped cap).extreme a b love sadness ↔
      ((love ∧ a < b) ∨ (sadness ∧ b < a)) ∧ error b a = cap := by
  have up : (capped cap).below a b ↔ a < b := by simp only [below,capped]; omega
  have down : (capped cap).below b a ↔ b < a := by simp only [below,capped]; omega
  rw [extreme,pride,dejection,limits left right,limits right left,up,down]
  unfold error
  rcases Classical.em love with h|h <;> rcases Classical.em sadness with g|g <;>
    simp only [h,g,true_and,false_and,false_or,or_false] <;> omega

variable {S O : Type} (j : II.Judgment S O Nat) (s : S)

/-- If every nonconstant question matters, extreme pride or
dejection needs a further condition on the subject's evidence. -/
theorem fullIgnorance (cap : Nat) (bound : ∀ t, j.reality t ≤ cap)
    {love sadness : Prop} (excess : (capped cap).extreme (j.reality s) (estimate j s) love sadness) :
    (∀ q, (capped cap).test q → unresolved j s q) ∧
    (ignorant j s ↔ noGaps j s) := by
  have within : estimate j s ≤ cap := by
    obtain ⟨t,_,eq⟩ := (facts j s).2
    exact eq ▸ bound t
  obtain ⟨why,maximum⟩ := (atLimit (bound s) within).mp excess
  have positive : 0 < cap := by have := bound s; rcases why with h|h <;> omega
  exact ⟨(p55 _ _ _ excess).2.2.1,(SelfError.extreme j s cap positive bound maximum).2.2⟩

def over := estimate j s - j.reality s
def under := j.reality s - estimate j s
def greatest (amount : S → Nat) := ∀ t, amount t ≤ amount s

/-- Compare only the appraisals actually found in a group.
Even the largest overestimate can be exceeded by a deficit. -/
theorem observed :
    greatest s (fun t => error (estimate j t) (j.reality t)) ↔
      (greatest s (over j) ∧ ∀ t, under j t ≤ over j s) ∨
      (greatest s (under j) ∧ ∀ t, over j t ≤ under j s) := by
  simp only [greatest,error,over,under]
  constructor
  · intro all
    rcases Nat.le_total (j.reality s) (estimate j s) with high | low
    · exact Or.inl ⟨fun t => by have := all t; omega, fun t => by have := all t; omega⟩
    · exact Or.inr ⟨fun t => by have := all t; omega, fun t => by have := all t; omega⟩
  · rintro (⟨same,opposite⟩|⟨same,opposite⟩) t <;>
      have := same t <;> have := opposite t <;> omega

/-- Hold the just estimate fixed while changing the opinion.
The two directional extremes both maximize absolute deviation
precisely at the midpoint. -/
theorem sameSubject (due cap : Nat) (bound : due ≤ cap) :
    ((∀ n, n ≤ cap → error n due ≤ error cap due) ↔ 2 * due ≤ cap) ∧
    ((∀ n, n ≤ cap → error n due ≤ error 0 due) ↔ cap ≤ 2 * due) := by
  unfold error
  constructor
  · exact ⟨fun all => by have := all 0 (Nat.zero_le _); omega, fun _ _ _ => by omega⟩
  · exact ⟨fun all => by have := all cap (Nat.le_refl _); omega, fun _ _ _ => by omega⟩

end Ethica.Proofs.IV.Ranking
