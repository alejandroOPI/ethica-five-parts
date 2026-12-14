import Ethica.Proofs.Impediment
import Ethica.Proofs.ImaginationTests
import Ethica.Proofs.VariationBodyTests

namespace Ethica.Proofs.III.ImpedimentTests

open Impediment AffirmPower StrivingTests CapacityTests V

/-- Initially movement 2 alone is open. Having lost it, the subject
either has no movement or has acquired movement 3 in its place. -/
def trial : Measures (Option Bool) := { scales with
  observer := fun
    | none => observer
    | some false => II.Tests.silent
    | some true => VariationBodyTests.extra
  reports := by
    rintro (_|(_|_))
    · exact scales.reports true
    · exact scales.reports false
    · exact VariationBodyTests.withExtra.reports false
  events := fun t => if t = some false then 0 else 1
  thoughts := fun t => if t = some false then 0 else 1
  countBody := by
    rintro (_|(_|_))
    · exact scales.countBody true
    · exact scales.countBody false
    · exact VariationBodyTests.withExtra.countBody false
  countMind := by
    rintro (_|(_|_))
    · exact scales.countMind true
    · exact scales.countMind false
    · exact VariationBodyTests.withExtra.countMind false }

def needs (v : Claim) (z : Nat) := v = (observer.mind,none) ∧ z = 2

theorem origin : Motivated play observer.mind alone :=
  ⟨_,(strivingProfile play laws observer.mind _).mpr rfl,.attempt none⟩

theorem ready : ∀ v, mentions v alone → repertoire play (play.essence observer.mind) v →
    enabled trial needs none v :=
  fun _ used _ => ⟨(2 : Nat),⟨Eq.symm used,rfl⟩,rfl⟩

def failed (t : Option Bool) := ¬ alone.holds (enabled trial needs t)
def decrease (t : Option Bool) := trial.mind t < trial.mind none

theorem fails (replacement : Bool) : failed (some replacement) := by
  rintro ⟨z,⟨_,eq⟩,here⟩
  change Nat at z
  subst z
  cases replacement
  · exact here.1 rfl
  · exact here.elim (fun h => (by decide : (2 : Nat) ≠ 3) h.2) (fun h => h.1 rfl)

theorem accurate (b : Bool) : knows Option.isSome (some b) failed := by
  rintro (_|c) same
  · cases same
  · exact fails c

theorem bareLoss : decrease (some false) := by
  have only : ∀ z, actions trial (some false) z → actions trial none z :=
    fun _ h => (h.1 rfl).elim
  exact (restraint trial none (some false) needs play observer.mind laws
    (u := alone) origin (fun _ => id) ready (fails false)).2.2 only

/-- The report of inability is accurate both times. It cannot settle
the change in total power, even when that change is a strict loss. -/
theorem compensation :
    (∀ t, HEq (trial.observer t).mind observer.mind) ∧
    (∀ b, knows Option.isSome (some b) failed ∧ ¬ knows Option.isSome (some b) decrease) ∧
    decrease (some false) ∧ trial.mind (some true) = trial.mind none ∧
    lost trial none (some true) (2 : Nat) ∧ lost trial (some true) none (3 : Nat) := by
  have tie : trial.mind (some true) = trial.mind none := rfl
  refine ⟨?_, fun b => ⟨accurate b,fun test => (Nat.ne_of_lt (test (some true) rfl)) tie⟩,
    bareLoss,tie,⟨rfl,fun here => fails true ⟨(2 : Nat),⟨rfl,rfl⟩,here⟩⟩,
    Or.inl ⟨rfl,rfl⟩,?_⟩
  · rintro (_|(_|_)) <;> exact HEq.rfl
  · exact (by decide : (3 : Nat) ≠ 2)

/-- A further observation can exclude the compensating movement. -/
theorem distinguished :
    knows id (some false) failed ∧ knows id (some false) decrease ∧
    ¬ knows id (some true) decrease := by
  have report : knows id (some false) failed := by rintro _ rfl; exact fails false
  have proof := recognized trial none (some false) needs play observer.mind laws
    (u := alone) origin (fun _ => id) ready id report
  refine ⟨report,proof.2 ?_,fun yes => Nat.lt_irrefl _ (yes (some true) rfl)⟩
  rintro _ rfl _ h
  exact (h.1 rfl).elim

end Ethica.Proofs.III.ImpedimentTests
