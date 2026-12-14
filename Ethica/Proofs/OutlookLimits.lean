import Ethica.Proofs.OutlookTests
import Ethica.Proofs.FiniteOutlook

namespace Ethica.Proofs.III.OutlookTests

open I I.Witness V CapacityTests EndeavourTests

noncomputable section

/-- Each state gives the same body a finite family of modifications.
There is no single bound on the size of these families. -/
def observerAt (n : Nat) : II.Mind presentation := { observer with
  event x e := (x = 1 ∧ ∃ i : Fin n, e = i.val+2) ∨ (x ≠ 1 ∧ e = 1)
  sees y := ∃ i : Fin n, y = presentation.idea (i.val+2)
  localize := by
    rintro e (⟨_,i,rfl⟩|⟨bad,_⟩) _
    · exact ⟨i,rfl⟩
    · exact (bad rfl).elim
  occurrence := fun _ _ _ => Or.inr rfl
  discriminate := by
    intro x ne
    refine ⟨1,Or.inr ⟨ne,rfl⟩,?_⟩
    rintro ⟨i,eq⟩
    have hit := congrArg presentation.object eq
    rw [presentation.faithful,presentation.faithful] at hit
    omega }

def expanding : Measures Nat := { scales with
  Entity := Nat
  ideas := presentation
  observer := observerAt
  reports := by
    rintro n _ ⟨i,rfl⟩
    rw [presentation.faithful]
    exact ⟨Or.inl ⟨rfl,i,rfl⟩,rfl⟩
  events := id
  thoughts := id
  countBody := by
    intro n
    apply (listCapacity _ _).mp
    refine ⟨fun i => i.val+2,fun {_ _} h => Fin.ext (Nat.add_right_cancel h),fun x => ?_⟩
    change ((1 = 1 ∧ ∃ i : Fin n, x = i.val+2) ∨ (1 ≠ 1 ∧ x = 1)) ↔ _
    simp [eq_comm]
  countMind := by
    intro n
    apply (listCapacity _ _).mp
    refine ⟨fun i => presentation.idea (i.val+2),?_,fun x => ?_⟩
    · intro i j eq
      have hit := congrArg presentation.object eq
      rw [presentation.faithful,presentation.faithful] at hit
      exact Fin.ext (Nat.add_right_cancel hit)
    · exact exists_congr fun _ => eq_comm }

open Classical in
def select (signal : Nat → Prop) :=
  if yes : ∃ i, signal = (· = i) then yes.choose else 0

def unlimited : Disposition Nat where
  State := Nat
  a := expanding
  state := select
  fixed _ _ := rfl

theorem realizes (n : Nat) : unlimited.number (· = n) = n := by
  change select (· = n) = n
  have yes : ∃ i, (fun k : Nat => k = n) = (· = i) := ⟨n,rfl⟩
  rw [select,dite_eq_left yes]
  exact Eq.symm (show n = yes.choose from congrFun yes.choose_spec n ▸ (rfl : n = n))

theorem noLimit : ¬ ∃ m, ∀ s, unlimited.number s ≤ m := by
  rintro ⟨m,bound⟩
  have le := bound (· = m+1)
  rw [realizes] at le
  omega

theorem finer :
    (¬ ∃ power : (Nat → Prop) → Nat, ∀ s t,
      power t < power s ↔ unlimited.number s < unlimited.number t) ∧
    ∃ power : (Nat → Prop) → Rat, (∀ s, 0 < power s) ∧
      ∀ s t, power t < power s ↔ unlimited.number s < unlimited.number t := by
  obtain ⟨f,positive,order⟩ := Outlook.finerScale unlimited
  exact ⟨mt (Outlook.reverseBound unlimited).mp noLimit,f,positive,fun s t =>
    (order s t).trans (Outlook.direction unlimited s t)⟩

theorem everySample :
    (∀ sample : List (Nat → Prop), ∃ tests,
      (∀ s ∈ sample, (friend tests).signsAt unlimited s true ∧ (foe tests).signsAt unlimited s false) ∧
      ∀ s t, t ∈ sample → unlimited.number s < unlimited.number t →
        (friend tests).expands (unlimited.number s) (unlimited.number t) ∧
        (foe tests).expands (unlimited.number t) (unlimited.number s)) ∧
    (¬ ∃ tests, (friend tests).follows unlimited true) ∧
    (¬ ∃ tests, (foe tests).follows unlimited false) := by
  refine ⟨fun sample => ?_,mt (Outlook.boundedLove good (loves []) (good.sameActivity _) _).mp noLimit,
    mt (Outlook.boundedHate bad (hates []) (Or.inl rfl) _).mp noLimit⟩
  obtain ⟨qs,each,all⟩ := Outlook.finiteReports good unlimited sample
  refine ⟨qs,fun s mem => ⟨((friend qs).sympathy _ _ (loves _) (good.sameActivity _)).mpr
    (each s mem),((foe qs).opposition _ _ (hates _) (Or.inl rfl)).mpr (each s mem)⟩,?_⟩
  intro s t mem up
  have fresh := (unlimited.newTest _ _ _).mp (all s t mem up)
  exact ⟨((outlookLove _ (loves qs) (good.sameActivity _) unlimited).2.2.1 s t).mpr fresh,
    ((outlookHate _ (hates qs) (Or.inl rfl) unlimited).2.2.1 s t).mpr fresh⟩

end
end Ethica.Proofs.III.OutlookTests
