import Ethica.Proofs.TransitionKinds
import Ethica.Proofs.VariationBodyTests

namespace Ethica.Proofs.III.TransitionKindsTests

open PartIII Affect Impediment TransitionKinds CapacityTests VariationBodyTests

/-- The four repertoires of movements 2 and 3. Shared calibration
increases by one per idea. There are no further ideas to count. -/
abbrev State := Bool × Bool

def stages : Measures State := { scales with
  observer := fun s => if s.2 then withExtra.observer s.1 else scales.observer s.1
  reports := by
    rintro ⟨b,_|_⟩
    · exact scales.reports b
    · exact withExtra.reports b
  events := fun s => if s.2 then withExtra.events s.1 else scales.events s.1
  thoughts := fun s => if s.2 then withExtra.thoughts s.1 else scales.thoughts s.1
  countBody := by
    rintro ⟨b,_|_⟩
    · exact scales.countBody b
    · exact withExtra.countBody b
  countMind := by
    rintro ⟨b,_|_⟩
    · exact scales.countMind b
    · exact withExtra.countMind b }

theorem moves (s : State) (z : Nat) :
    actions stages s z ↔ (z = 2 ∧ s.1) ∨ (z = 3 ∧ s.2) := by
  rcases s with ⟨b,c⟩
  cases b <;> cases c <;>
    simp [actions,stages,scales,withExtra,extra,GiftTests.double,II.Tests.silent,V.observer]

def first (b : Bool) : State := (false,b)
def openTwo (b : Bool) : State := (true,b)
def addTwo (z : Nat) (p : Prop) := z = 2 ∨ p

theorem limited : localLaw stages first openTwo addTwo := by
  intro b z
  change Nat at z
  simp only [moves,addTwo,first,openTwo]
  simp

/-- Both acquire movement 2 and gain one unit of joy. Even the
identities of the new ideas miss the former difference at movement 3. -/
theorem hidden :
    actions stages (first false) ≠ actions stages (first true) ∧
    (∀ b, TransitionKinds.amount stages (first b) (openTwo b) = positive 1) ∧
    change stages (first false) (openTwo false) =
      change stages (first true) (openTwo true) ∧
    ¬ Matching (fun b => actions stages (first b))
      (fun b => (TransitionKinds.amount stages (first b) (openTwo b),change stages (first b) (openTwo b))) := by
  have different : actions stages (first false) ≠ actions stages (first true) := by
    intro eq
    have same := congrFun eq (3 : Nat)
    simp [moves,first] at same
  have magnitudes (b) : TransitionKinds.amount stages (first b) (openTwo b) = positive 1 := by cases b <;> rfl
  have silent : change stages (first false) (openTwo false) =
      change stages (first true) (openTwo true) := by
    funext z
    change Nat at z
    apply Classical.byContradiction
    intro changed
    obtain ⟨yes,ne⟩ := (pointwise stages first openTwo limited false true z).mp changed
    have eq : z = 2 := by simpa [sensitive,addTwo] using yes
    subst z
    exact ne (by simp [moves,first])
  exact ⟨different,magnitudes,silent,fun same => different ((same false true).mp
    (Prod.ext ((magnitudes _).trans (magnitudes _).symm) silent))⟩

def curved : Measures State := { stages with
  mental n := n + (n-1)
  mindScale := by intros; omega }

/-- Repeat exactly the hidden experiment under a mental scale
whose first two increments differ. The named changes still agree. -/
theorem calibration :
    change curved (first false) (openTwo false) =
      change curved (first true) (openTwo true) ∧
    TransitionKinds.amount curved (first false) (openTwo false) = positive 1 ∧
    TransitionKinds.amount curved (first true) (openTwo true) = positive 2 ∧
    Matching (fun b => curved.events (first b))
      (fun b => TransitionKinds.amount curved (first b) (openTwo b)) := by
  refine ⟨hidden.2.2.1,rfl,rfl,(singleGain curved first openTwo ?_).2.mpr ?_⟩
  · rintro (_|_) <;> rfl
  · rintro (_|_) (_|_) <;> decide

def singleton (b : Bool) : State := (b,!b)
def fill (_ : Bool) : State := (true,true)
def emptyAll (_ : Bool) : State := (false,false)

/-- The common stimulus opens every possible movement. Both
individuals gain one, but the new idea in one is precisely the one
already present in the other. Reversing the stimulus gives the
same collision for sadness. -/
theorem named :
    actions stages (singleton false) ≠ actions stages (singleton true) ∧
    (∀ b, TransitionKinds.amount stages (singleton b) (fill b) = positive 1 ∧
      TransitionKinds.amount stages (singleton b) (emptyAll b) = negative 1) ∧
    Matching (fun b => actions stages (singleton b))
      (fun b => change stages (singleton b) (fill b)) ∧
    Matching (fun b => actions stages (singleton b))
      (fun b => change stages (singleton b) (emptyAll b)) := by
  have gain : localLaw stages singleton fill (fun z _ => z = (2 : Nat) ∨ z = (3 : Nat)) := by
    intro b z
    change Nat at z
    simp [moves,fill]
    exact Iff.rfl
  have loss : localLaw stages singleton emptyAll (fun _ _ => False) := by
    intro b z
    change Nat at z
    simp [moves,emptyAll]
  refine ⟨?_,?_,(exactDifference stages singleton fill gain ?_).1,
    (exactDifference stages singleton emptyAll loss ?_).1⟩
  · intro eq
    have same := congrFun eq (2 : Nat)
    simp [moves,singleton] at same
  · rintro (_|_) <;> exact ⟨rfl,rfl⟩
  · intro z _
    exact Classical.em _
  · exact fun _ _ => Or.inr id

/-- Equal totals at each endpoint can hide a complete exchange
of movements. Even the unsigned list of touched ideas misses
which one was acquired and which one was lost. -/
theorem exchange :
    let flip := fun b => change stages (singleton b) (singleton (!b))
    (∀ b, TransitionKinds.amount stages (singleton b) (singleton (!b)) = positive 0) ∧
    (∀ z, ((flip true z).1 ∨ (flip true z).2) ↔ ((flip false z).1 ∨ (flip false z).2)) ∧
    flip true ≠ flip false := by
  intro flip
  refine ⟨?_,?_,?_⟩
  · rintro (_|_) <;> rfl
  · intro z
    simp only [flip,movement,Bool.not_true,Bool.not_false]
    exact or_comm.trans (or_congr and_comm and_comm)
  · intro eq
    have two := congrArg Prod.fst (congrFun eq (2 : Nat))
    have arrives : (flip false (2 : Nat)).1 := ⟨(by decide : (9 : Nat) ≠ 12),rfl⟩
    exact (Eq.mpr two arrives).1 rfl

end Ethica.Proofs.III.TransitionKindsTests
