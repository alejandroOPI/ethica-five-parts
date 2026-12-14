import Ethica.Proofs.AgencyTests
import Ethica.Proofs.VariationTests
import Ethica.Proofs.ConflictTests

namespace Ethica.Proofs.IV.OppositionTests

open PartIII Affect PartIV III.StrivingTests III.EndeavourTests

theorem complete : exhaustive living :=
  fun _ _ _ _ source _ lost same => lost (source.trans same)

open II.Tests in
theorem lossOfPower : diminishes living 2 1 ∧ ¬ contest.internalTo 2 1 ∧
    ¬ Compatible contest 2 1 := by
  have prior : III.Capacity (working living 1 1) 1 :=
    III.CapacityTests.single 1 ⟨rfl,rfl⟩ (fun _ h => h.1)
  have later : III.Capacity (working living 1 2) 0 :=
    III.CapacityTests.empty (fun _ h => (by decide : 2 ≠ 1) (h.2.trans h.1))
  exact adverseChange living (c := bad) experience (AgencyTests.apparent true)
    rfl (fun _ _ _ => rfl) AgencyTests.bothDirections.2 complete laws.lift
    (s := 1) (a := (2,none)) rfl prior later

/-- A whole persists while disabling one of its own parts. -/
def divisible : World Bool where
  internalTo k x := k = x ∨ x = true
  canDestroy y x := y = true ∧ x = false
  expressesPower _ := True
  resists _ _ := False

def system : III.Life divisible Bool Bool where
  alive x s := x = true ∨ s = true
  internal x a := a = x ∨ x = true
  step s a := if a then false else s
  preserves := by
    rintro (_ | _) s a alive inside
    · rcases inside with rfl | impossible
      · exact alive
      · cases impossible
    · exact Or.inl rfl
  source y a := a = y
  inclusion _ _ _ inside source := source.symm ▸ inside
  destruction := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨true,true,Or.inr rfl,rfl,by decide⟩

theorem survivesLoss : exhaustive system ∧ divisible.internalTo true true ∧
    diminishes system true true ∧ ¬ DestructionLifts divisible := by
  refine ⟨?_,Or.inl rfl,⟨true,true,false,rfl,⟨Or.inr rfl,Or.inr rfl⟩,fun h => ?_⟩,
    fun lift => ?_⟩
  · intro y k s a src alive lost
    change a = y at src
    subst a
    cases y
    · exact (lost alive).elim
    · cases k
      · exact ⟨rfl,rfl⟩
      · exact (lost (Or.inl rfl)).elim
  · exact (by decide : ¬ (false = true ∨ false = true)) h.2
  · exact (by decide : true ≠ false) (lift true false true (Or.inr rfl) ⟨rfl,rfl⟩).2

def sharedWorld : World Nat where
  internalTo y x := y = 0 ∨ y = x
  canDestroy _ _ := False
  expressesPower _ := True
  resists _ _ := False

def sharedLife : III.Life sharedWorld Bool Claim where
  alive _ s := s = true
  internal x a := a.1 = 0 ∨ a.1 = x
  source y a := a.1 = y
  step s _ := s
  preserves _ _ _ h _ := h
  inclusion _ _ _ inside source := by rw [source]; exact inside
  destruction _ _ h := h.elim

open I.Witness in
theorem joint : ¬ diminishes sharedLife 0 1 ∧ ¬ diminishes sharedLife 0 2 ∧
    ∃ a, sharedLife.source 0 a ∧ III.Safeguard sharedLife 1 a ∧
      III.Safeguard sharedLife 2 a ∧ ∀ s, sharedLife.step s a = s := by
  let d : III.Dynamics sharedLife order Nat :=
    ⟨play.essence,play.response,play.perform,play.nature,
      fun w x rule acted c => Or.inr (play.internal w x rule acted c)⟩
  have b : III.Embodiment sharedLife order production :=
    ⟨ground,laws.real,laws.effective,fun _ _ _ _ _ _ => trivial,
      fun _ _ _ _ h => h.elim,fun _ _ _ h _ => h.elim⟩
  obtain ⟨first,second,a,src,left,right⟩ := sharedSafeguard sharedLife d b
    (fun _ _ _ _ _ live dead => (dead live).elim) (x := 1) (z := 2) (y := 0)
    (Or.inl rfl) (Or.inl rfl) (fun _ h => h.elim id id)
  exact ⟨first,second,a,src,left,right,fun _ => rfl⟩

def guess (b : Bool) : II.Judgment Bool Unit Bool :=
  ⟨fun _ => (),id,fun _ => b,fun _ => ⟨b,rfl,rfl⟩⟩

def clear : II.Judgment Bool Bool Bool := ⟨id,id,id,fun s => ⟨s,rfl,rfl⟩⟩

theorem coincidence : Concord (guess false) (guess false) ∧
    ¬ NecessaryConcord (guess false) (guess false) ∧
    ¬ Concord (guess false) clear ∧ NecessaryConcord clear clear := by
  have passive : III.Passive (guess false) := ⟨false,true,rfl,Bool.false_ne_true⟩
  have active : III.Active clear := ⟨id,fun _ => rfl⟩
  exact ⟨fun _ => rfl,(passiveJudgments _ _ passive).1,(passiveJudgments _ _ passive).2 rfl active,
    (commonTask _ _ rfl).1.mpr ⟨active,active⟩⟩

open III.VariationTests in
theorem changing : III.Passive (internalReport effects .pain) ∧
    ∀ x, III.variation sum (fun o t => III.Form.pain.realize (effects.intensity o t)) states x := by
  have h := numericalVariation effects .pain states ⟨0,1,fun eq => Nat.zero_ne_one (congrFun eq ())⟩ cause rfl rfl
  exact ⟨h.1,h.2.2.1⟩

end Ethica.Proofs.IV.OppositionTests
