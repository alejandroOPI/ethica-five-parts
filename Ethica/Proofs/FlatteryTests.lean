import Ethica.Proofs.Flattery
import Ethica.Proofs.StrengthTests

namespace Ethica.Proofs.IV.FlatteryTests

open III StrengthTests Flattery

noncomputable section

/-- At the actual state the power in question is absent. The same
evidence is consistent with having it. -/
def assessment (high : Bool) : II.Judgment Bool Unit Nat :=
  ⟨fun _ => (), Bool.toNat, fun _ => high.toNat, fun _ => ⟨high,rfl,rfl⟩⟩

def image : Scene Nat := { trial 0 with
  object := (1 : Nat)
  causes := ⟨(trial 0).causes.1,(trial 0).causes.1⟩
  veto b n x := b = false ∧ n = 1 ∧ x = (1 : Nat)
  openNow _ h := Nat.zero_ne_one h.2.1
  next _ := ⟨And.left,fun eq => ⟨eq,rfl,rfl⟩⟩ }

def outlook (k : Nat) : Outlook Nat := ⟨image,[1,k]⟩

def favor (k : Nat) : Favor (assessment true) false (outlook k) where
  depicts := rfl
  contemplate := id
  chosen := rfl
  rises := by
    intro n m lt
    change n + 4 < m + 4
    omega
  tolerable := Nat.le_refl _
  best := by
    intro t _
    change t.toNat + 4 ≤ 1 + 4
    cases t <;> decide

theorem room (high : Bool) : canOverrate (assessment high) false :=
  ⟨true,rfl,Nat.zero_lt_one⟩

/-- Uncertainty alone does not force the favorable selection. -/
theorem restraint :
    canOverrate (assessment false) false ∧
    II.Accurate (assessment false) false ∧
    ¬ Nonempty (Favor (assessment false) false (outlook 2)) :=
  ⟨room _,rfl,fun ⟨f⟩ => Nat.lt_irrefl 0 (f.inflated.mpr (room _))⟩

theorem limit (k : Nat) : (outlook k).c.noReplacement :=
  image.sameActivity image.a.neutral

def audience (k : Nat) : Audience (outlook k) := ⟨1,2,0⟩

/-- Hold the external speaker fixed and vary the testimony. The
listener can regain the former condition by excluding the speaker. -/
def warm := trial 1

def cold : Scene Nat := { trial 1 with
  option b := if b then 0 else 1
  different := Nat.zero_ne_one }

theorem confirms : (audience 2).Visit 1 1 warm :=
  ⟨HEq.rfl, (by decide : (3 : Nat) ≠ 1), countOccasions image 1 [1,2],
    fun _ => countOccasions image 2 [1,2]⟩

theorem disputes : (audience 2).Visit 1 0 cold :=
  ⟨HEq.rfl, (by decide : (3 : Nat) ≠ 1), countOccasions image 1 [1,2],
    fun _ => countOccasions image 0 [1,2]⟩

theorem visitors :
    Passive (assessment true) ∧ image.affirms ∧
    (warm.attitude (warm.option true)).love warm.object () ∧
    (cold.attitude (cold.option true)).hate cold.object () ∧
    warm.affirms ∧ cold.denies := by
  obtain ⟨_,passive,keep,contrast,stay,leave⟩ := IV.p57 _ _ (favor 2) (room _)
    (limit 2) (audience 2) warm cold 1 (Nat.le_refl _) confirms disputes
  have more : crosses [1,2] 1 2 := ⟨2,by simp,by decide,by decide⟩
  have less : crosses [1,2] 0 1 := ⟨1,by simp,by decide,by decide⟩
  have both := contrast.mpr ⟨more,less⟩
  exact ⟨passive,keep,both.1,both.2,stay more,leave less (Or.inl rfl)⟩

/-- Raising the support required for the second rehearsal from two
to three keeps the entire self-assessment intact. Praise still backs
it more than before, yet opens no new way to keep the image. -/
def flat : Scene Nat := { trial 1 with
  option b := if b then 1 else 0
  different := Nat.zero_ne_one.symm }

theorem insufficient :
    (audience 3).before < (audience 3).confirms ∧
    (audience 3).Visit 1 1 flat ∧ image.affirms ∧
    ¬ (flat.attitude (flat.option true)).love flat.object () ∧
    (cold.attitude (cold.option true)).hate cold.object () := by
  have praise : (audience 3).Visit 1 1 flat :=
    ⟨HEq.rfl,(by decide : (3 : Nat) ≠ 1),countOccasions image 1 [1,3],
      fun _ => countOccasions image 2 [1,3]⟩
  have frank : (audience 3).Visit 1 0 cold :=
    ⟨HEq.rfl,(by decide : (3 : Nat) ≠ 1),countOccasions image 1 [1,3],
      fun _ => countOccasions image 0 [1,3]⟩
  obtain ⟨_,_,_,keep,up⟩ := (favor 3).preserve (room _) (limit 3)
  have noCross : ¬ crosses [1,3] 1 2 := by
    rintro ⟨k,member,lt,le⟩
    simp at member
    omega
  exact ⟨(by decide : 1 < 2),praise,keep,
    fun love => noCross ((praise.effect keep up).2.2.1.mp love),
    (frank.effect keep up).2.2.2.mpr ⟨1,by simp [outlook],Nat.zero_lt_one,Nat.le_refl 1⟩⟩

/-- One may still perceive the speaker but take the accompanying
idea to present no external cause of the change. -/
def uncredited (c : Scene Nat) : V.Context Unit c.a.Entity c.a.Entity :=
  { c.attitude (c.option true) with presents := fun _ _ => False }

theorem noCredit :
    warm.affirms ∧ cold.denies ∧
    (uncredited warm).joy () ∧ (uncredited cold).sadness () ∧
    ¬ (uncredited warm).love warm.object () ∧ ¬ (uncredited cold).hate cold.object () := by
  obtain ⟨_,_,love,hate,stay,leave⟩ := visitors
  exact ⟨stay,leave,love.1,hate.1,fun ⟨_,_,_,impossible⟩ => impossible,fun ⟨_,_,_,impossible⟩ => impossible⟩

end
end Ethica.Proofs.IV.FlatteryTests
