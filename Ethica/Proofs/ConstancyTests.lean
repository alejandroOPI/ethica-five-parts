import Ethica.Proofs.Constancy
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.III.ConstancyTests

open PartIII Affect EndeavourTests ImitationTests
variable {Y : Type}

noncomputable def report (x : Y) (b : Bool) (skipIdea : Prop) : Opinion Y where
  image := sample b
  reason := {
    Thought := Unit
    occurs _ := True
    names _ y := y = x
    omitted _ := skipIdea }

theorem pictured (x : Y) (b : Bool) (skipIdea : Prop) : (report x b skipIdea).pictured x b := by
  refine ⟨?_,(),trivial,rfl⟩
  change approves b (sample b).observed
  rw [sampleObserved]
  cases b <;> exact Nat.zero_lt_one

theorem retained (x : Y) (b : Bool) : ¬ (report x b False).reason.lost x :=
  fun lost => lost () trivial rfl

def initial (b : Bool) : Backing Bool := fun i s => i = false ∧ s = b

theorem bothSigns (b : Bool) :
    let o := report () b False
    Backing.firmer (initial b) (Backing.add (initial b) true (o.feels ())) b ∧
    Backing.divided (Backing.add (initial (!b)) true (o.feels ())) := by
  intro o
  exact ⟨(renewedBacking o () b (pictured _ _ _) (initial b) true).1.mpr
    ⟨retained _ _,fun h => Bool.false_ne_true h.1.symm⟩,
    (renewedBacking o () b (pictured _ _ _) (initial (!b)) true).2.1
      ⟨false,⟨rfl,rfl⟩,id⟩ (retained _ _)⟩

theorem repeated :
    let o := report () true False
    o.feels () true ∧ ¬ Backing.firmer (initial true)
      (Backing.add (initial true) false (o.feels ())) true := by
  intro o
  exact ⟨(o.feelsIff _ _).mpr ⟨(pictured _ _ _).1,retained _ _⟩,
    fun more => ((renewedBacking o () true (pictured _ _ _) _ _).1.mp more).2 ⟨rfl,rfl⟩⟩

theorem forgotten :
    let o := report () true True
    seeks o.image.response ∧ o.pictured () true ∧ ¬ o.feels () true ∧
      ¬ Backing.firmer (initial true) (Backing.add (initial true) true (o.feels ())) true := by
  intro o
  have lost : o.reason.lost () := fun _ _ _ => trivial
  refine ⟨?_,pictured _ _ _,fun yes => ((o.feelsIff _ _).mp yes).2 lost,
    fun more => ((renewedBacking o () true (pictured _ _ _) _ _).1.mp more).1 lost⟩
  change seeks (sample true).response
  rw [sampleResponse]
  exact Nat.zero_lt_one

theorem desire :
    let o := report () true False
    let stronger := fun r : Means good =>
      Backing.firmer (initial true) (Backing.add (initial true) true (o.moves () r)) true
    stronger (toolsFor false) ∧ ¬ stronger limited := by
  intro o stronger
  have step := (renewedBacking o () true (pictured _ _ _) (initial true) true).2.2 (c := good)
  exact ⟨(step (toolsFor false) (back.onTargets _) (fun _ => gain)).mpr
    ⟨retained _ _,available false true,fun h => Bool.false_ne_true h.1.symm⟩,
    fun more => missingMeans.2.2.2.1
      (((step limited (back.onTargets _) (fun _ => gain)).mp more).2.1)⟩

open Classical in
/-- Independent supports can improve survival even under a
saturating intensity scale. -/
noncomputable def saturated (s : Backing Bool) :=
  if Backing.survives s true (fun _ => False) then 1 else 0

theorem plateau :
    let old := initial true
    let next := Backing.add old true ((report () true False).feels ())
    Backing.firmer old next true ∧ saturated old = saturated next := by
  intro old next
  have before : Backing.survives old true (fun _ => False) := ⟨false,⟨rfl,rfl⟩,id⟩
  have more := (bothSigns true).1
  have after : Backing.survives next true (fun _ => False) := more.1 _ before
  exact ⟨more,by simp [saturated,before,after]⟩

end Ethica.Proofs.III.ConstancyTests
