import Ethica.Proofs.StubbornPassion
import Ethica.Proofs.PersistentPassionTests
import Ethica.Proofs.PassionStrengthTests

namespace Ethica.Proofs.IV.StubbornPassionTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.KindsOfAffect PersistentPassion PassionStrength StubbornPassion

namespace Rehearsal
open PersistentPassionTests.Rehearsal HelpfulImageTests
open StrengthOfDesireTests (circuit at2 at3 cap3)

def on (a t : Nat) := decide (t ≤ a)

theorem finitePanel : ∀ e, panel e → e ∈ [5,6] := by
  rintro _ (rfl|rfl) <;> simp

theorem pooled (h) : (series on).pools h := by
  intro a b
  refine ⟨h,fun t le e hit => ?_⟩
  have yes : panel e := by
    rcases hit with yes|yes
    · exact ((congrFun ((series on).result a t) e).mpr yes).1
    exact ((congrFun ((series on).result b t) e).mpr yes).1
  have atTwo : (series on).date h t = 2 := ite_eq_left (decide_eq_true le)
  rw [← Series.result,atTwo,compared 2 (by decide)]
  exact (at2 _).mpr yes

theorem each (h) : (series on).dominates rest h :=
  (IV.p6 _ _ apart (fun a t _ => number on a t) (pooled h)).mpr
    (separate on h (fun t _ => ⟨t,decide_eq_true (Nat.le_refl _)⟩))

theorem fails : ¬ ∃ a, Fits (fixed (series on) a) 2 := by
  rintro ⟨a,pick,all,inj⟩
  apply Nat.not_succ_le_self 1
  refine cap3.2 2 ⟨pick,fun j => ?_,inj⟩
  have eq : (series on).date a (a+1) = 3 := ite_eq_right (by simp [on])
  have hit := all j (a+1)
  rwa [eq,compared 3 (by decide)] at hit

/-- Even with only two possible responses, one outside source and
one continuing rival, every finite horizon can be won without
a single schedule winning indefinitely. -/
theorem unbounded :
    (∀ h, (series on).dominates rest h) ∧
    (∀ a, (series on).source a = 2) ∧
    (¬ ∃ a, Fits (fixed (series on) a) 2) ∧
    ¬ ∃ xs, roster (series on) xs := by
  refine ⟨each,fun _ => rfl,fails,?_⟩
  rintro ⟨xs,cover⟩
  exact fails ((foreverIff _ cover finitePanel pooled).mpr (fun h =>
    separate on h (fun t _ => ⟨t,decide_eq_true (Nat.le_refl _)⟩)))

end Rehearsal

namespace Loss
open PersistentPassionTests.Passive ActiveLimitTests PassionStrengthTests.One

theorem permanent :
    ∃ a, Fits (fixed encounter a) 1 := by
  have cover : roster encounter [()] := by
    rintro ⟨⟩
    exact ⟨(),by simp,fun _ => ⟨rfl,fun _ _ => Iff.rfl⟩⟩
  have pool (h) : encounter.pools h := by
    rintro ⟨⟩ ⟨⟩
    exact ⟨(),fun _ _ _ yes => yes.elim id id⟩
  apply (foreverIff encounter cover (tests := [6]) (by rintro _ (rfl : _ = 6); simp) pool).mpr
  intro h
  refine ⟨fun _ => 6,fun _ t _ => ⟨(),?_⟩,fun {_ _} _ => by omega⟩
  rw [← Series.result]
  exact lost

theorem passiveLoss :
    ∃ a, ∀ t, moreWays (body d account PersistentPassionTests.Passive.rival (encounter.date a t))
      (fun e => thoughts d account panel 0 (encounter.date a t) false e ∧
        OriginOfAction.passion (d.during (encounter.date a t)) history rule 11 (circuit.wire e) ∧
        PassionStrength.joint d account 0 (encounter.date a t) e) := by
  apply StubbornPassion.passive (s := encounter) (rest := PersistentPassionTests.Passive.rival)
    (fun _ _ => unchanged 0 1) (by rintro _ _ _ (rfl : _ = 6); exact ways 1) _ permanent
  intro a t
  apply CapacityTests.empty
  rintro _ ⟨(rfl : _ = 7),_,input⟩
  have bad : HelpfulImageTests.live (true,.idle) 7 := occurs input
  cases bad

end Loss
end Ethica.Proofs.IV.StubbornPassionTests
