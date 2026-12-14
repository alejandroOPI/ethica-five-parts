import Ethica.Proofs.Impediment
import Ethica.Proofs.AffectKinds

namespace Ethica.Proofs.III.TransitionKinds

open PartIII Affect Impediment
variable {C B : Type} (a : Measures C)

/-- For one fixed stimulus, index the recipient's current constitution
by its available movements. Compare two readings of an affection.
The first retains only the magnitudes of joy and sadness. -/
def amount (x y : C) : Affect :=
  ⟨a.mind y - a.mind x, a.mind x - a.mind y⟩

/-- The second records which ideas of movement have arrived or
departed, without including either starting state or a recipient name. -/
def change (x y : C) (z : a.Entity) : Prop × Prop :=
  let old := (a.observer x).sees (a.ideas.idea z)
  let now := (a.observer y).sees (a.ideas.idea z)
  (¬ old ∧ now, old ∧ ¬ now)

theorem report (x : C) (z : a.Entity) :
    (a.observer x).sees (a.ideas.idea z) ↔ actions a x z := by
  refine ⟨fun seen => ?_,fun event => (II.perceptionReport _ a.ground z ?_).1⟩
  · simpa only [a.ideas.faithful,actions] using (a.reports x _ seen).1
  · rw [(II.bodyReport _ a.ground).1]
    exact event

theorem movement (x y : C) (z : a.Entity) :
    change a x y z = (¬ actions a x z ∧ actions a y z, actions a x z ∧ ¬ actions a y z) := by
  simp only [change,report]

/-- The sign agrees with the relative numbers of arrivals and
departures through III.11. Their names are invisible to that test. -/
theorem direction (x y : C) :
    ∃ gone new, Capacity (fun z => (change a x y z).2) gone ∧
      Capacity (fun z => (change a x y z).1) new ∧
      (seeks (amount a x y) ↔ gone < new) ∧ (avoids (amount a x y) ↔ new < gone) := by
  obtain ⟨gone,new,before,after,_,fall,_,rise⟩ := balance a x y
  simp only [movement]
  refine ⟨gone,new,before,?_,?_,?_⟩
  · unfold lost at after
    simpa only [and_comm] using after
  · simp only [amount,seeks]; omega
  · simp only [amount,avoids]; omega

/-- Equal responses on the magnitude reading mean equal signed
changes, with arbitrary strictly increasing calibration. -/
theorem amountIff (x y u v : C) :
    amount a x y = amount a u v ↔ a.mind y + a.mind u = a.mind v + a.mind x := by
  simp only [amount,Affect.mk.injEq]
  omega

variable (start finish : B → C)

/-- If the stimulus leaves all recipients with equally many
possibilities, the magnitude distinguishes exactly the starting
counts, even when the initial or final movements themselves differ. -/
theorem level (fixed : ∀ i j, a.events (finish i) = a.events (finish j)) :
    Matching (fun i => a.events (start i)) (fun i => amount a (start i) (finish i)) := by
  have count (x y : C) : a.mind x = a.mind y ↔ a.events x = a.events y := by
    rw [← (parallelScales a x y).2.2,Measures.body,Measures.body]
    have left := scaleComparison a.bodyScale (a.events x) (a.events y)
    have right := scaleComparison a.bodyScale (a.events y) (a.events x)
    omega
  intro i j
  rw [amountIff,(count _ _).mpr (fixed i j),Nat.add_left_cancel_iff,eq_comm,count]

/-- The other extreme holds the gain in movement count fixed.
Strict increase of the mental scale makes each such change joyful.
Distinguishing the prior levels by this joy depends on how the
successive increments of that scale vary. -/
theorem singleGain (one : ∀ i, a.events (finish i) = a.events (start i) + 1) :
    let step := fun n => a.mental (n+1) - a.mental n
    (∀ i, seeks (amount a (start i) (finish i)) ∧
      amount a (start i) (finish i) = positive (step (a.events (start i)))) ∧
    (Matching (fun i => a.events (start i)) (fun i => amount a (start i) (finish i)) ↔
      ∀ i j, step (a.events (start i)) = step (a.events (start j)) →
        a.events (start i) = a.events (start j)) := by
  intro step
  have count (x) := equalCapacity a.ground (a.observer x) (a.reports x)
    (a.countBody x) (a.countMind x)
  have gain (i) : seeks (amount a (start i) (finish i)) ∧
      amount a (start i) (finish i) = positive (step (a.events (start i))) := by
    have lt := (parallelScales a (start i) (finish i)).1.mp
      ((scaleComparison a.bodyScale _ _).mpr (by rw [one]; omega))
    simp only [seeks,amount,positive,Affect.mk.injEq,step]
    unfold Measures.mind at *
    rw [← count,← count,one] at lt ⊢
    omega
  refine ⟨gain,⟨fun same i j eq => (same i j).mp ?_,fun recover i j => ?_⟩⟩
  · dsimp only
    rw [(gain i).2,(gain j).2,eq]
  · dsimp only
    rw [(gain i).2,(gain j).2]
    exact ⟨fun eq => recover i j (congrArg Affect.joy eq),fun eq => by rw [eq]⟩

/-- The stimulus acts on each movement according to whether that
movement is currently available. It can leave the movement alone,
open it, close it or reverse its availability. -/
def localLaw (rule : a.Entity → Prop → Prop) :=
  ∀ i z, actions a (finish i) z ↔ rule z (actions a (start i) z)

def sensitive (r : Prop → Prop) := r False ∨ ¬ r True

private theorem distinguish (r : Prop → Prop) (p q : Prop) :
    ((¬ p ∧ r p, p ∧ ¬ r p) = (¬ q ∧ r q, q ∧ ¬ r q)) ↔
      (sensitive r → (p ↔ q)) := by
  by_cases left : p <;> by_cases right : q <;> simp [left,right,sensitive]

variable {rule : a.Entity → Prop → Prop}

/-- The exact locus of differences in the signed changes of ideas.
This does not require a separate observation of unchanged movements. -/
theorem pointwise (law : localLaw a start finish rule) (i j : B) (z : a.Entity) :
    change a (start i) (finish i) z ≠ change a (start j) (finish j) z ↔
      sensitive (rule z) ∧ actions a (start i) z ≠ actions a (start j) z := by
  rw [movement,movement,law,law,Ne,distinguish]
  exact ⟨fun h => ⟨Classical.byContradiction fun no => h (fun yes => (no yes).elim),
    fun eq => h (fun _ => iff_of_eq eq)⟩,fun ⟨yes,ne⟩ eq => ne (propext (eq yes))⟩

/-- A fixed intervention may miss whole axes of variation. It
classifies constitutions just when those it reaches separate them. -/
theorem matchingIff (law : localLaw a start finish rule) :
    Matching (fun i => actions a (start i)) (fun i => change a (start i) (finish i)) ↔
      ∀ i j, actions a (start i) ≠ actions a (start j) →
        ∃ z, sensitive (rule z) ∧ actions a (start i) z ≠ actions a (start j) z := by
  constructor
  · intro matchAll i j differ
    apply Classical.byContradiction
    intro no
    apply differ
    apply (matchAll i j).mp
    exact funext fun z => Classical.byContradiction fun ne =>
      no ⟨z,(pointwise a start finish law i j z).mp ne⟩
  · intro separates i j
    constructor
    · intro eq
      apply Classical.byContradiction
      intro ne
      obtain ⟨z,active,diff⟩ := separates i j ne
      exact (pointwise a start finish law i j z).mpr ⟨active,diff⟩ (congrFun eq z)
    · intro eq
      exact funext fun z => Classical.byContradiction fun ne =>
        ((pointwise a start finish law i j z).mp ne).2 (congrFun eq z)

/-- A stronger reading of "tantum ... quantum". Exactly the same
movements distinguish the two responses as distinguish the two
constitutions. It suffices for all variable movements to be sensitive. -/
theorem exactDifference (law : localLaw a start finish rule)
    (covers : ∀ z, (∃ i j, actions a (start i) z ≠ actions a (start j) z) → sensitive (rule z)) :
    Matching (fun i => actions a (start i)) (fun i => change a (start i) (finish i)) ∧
    ∀ i j z, change a (start i) (finish i) z ≠ change a (start j) (finish j) z ↔
      actions a (start i) z ≠ actions a (start j) z := by
  refine ⟨(matchingIff a start finish law).mpr ?_,fun i j z => ?_⟩
  · intro i j diff
    apply Classical.byContradiction
    intro none
    exact diff (funext fun z => Classical.byContradiction fun ne =>
      none ⟨z,covers z ⟨i,j,ne⟩,ne⟩)
  · rw [pointwise a start finish law]
    exact ⟨And.right,fun ne => ⟨covers z ⟨i,j,ne⟩,ne⟩⟩

end Ethica.Proofs.III.TransitionKinds
