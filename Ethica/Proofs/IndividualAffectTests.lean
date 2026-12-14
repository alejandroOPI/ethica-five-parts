import Ethica.Proofs.IndividualAffect
import Ethica.Proofs.StrengthOfDesireTests
import Ethica.Proofs.DifferentResponsesTests

namespace Ethica.Proofs.III.IndividualAffectTests

open I II PartII IndividualAffect Encounters

namespace Aligned

open HelpfulImageTests StrengthOfDesire StrengthOfDesire.Circuit
open StrengthOfDesireTests (circuit good at2 at3 at4 mental2 mental3 mental4 grow43 grow32)

/-- Two copies of the exercise model. Test roles can be exchanged
between copies, but the correspondence never changes between the
start and finish of a given comparison. -/
def run (s n : Nat) (hs : 2 ≤ s) (hn : 2 ≤ n) (swap : Bool) : Person Bool where
  X := Nat
  Attribute := Nat
  World := World
  View := World
  frame := frame
  ideas := ideas
  observer := o
  d := d
  r := account
  panel := panel
  c := circuit
  start := s
  finish := n
  prior := good s hs
  later := good n hn
  key k := if k = swap then 5 else 6
  checked _ := by split <;> simp [panel]

abbrev runMind (p : Person Bool) := mind p.d p.r p.panel

def rise := run 4 3 (by decide) (by decide)
def later := run 3 2 (by decide) (by decide)
def fall := run 2 3 (by decide) (by decide)

theorem blank (swap) (k) : ¬ (rise swap).initial k :=
  fun yes => at4 _ (((rise swap).actual (rise swap).prior k).mp yes)

theorem middle (swap k) : (rise swap).nature k ↔ k = swap := by
  rw [Person.nature,Person.actual _ (rise swap).later]
  change body d account panel 3 (if k = swap then 5 else 6) ↔ _
  rw [at3]
  split <;> simp_all

theorem full (swap k) : (later swap).nature k := by
  apply ((later swap).actual (later swap).later k).mpr
  apply (at2 _).mpr
  change panel (if k = swap then 5 else 6)
  split <;> simp [panel]

theorem rises (swap k) : (rise swap).feeling true k ↔ k = swap := by
  rw [Person.affected]
  simp [middle,blank]

theorem further (swap k) : (later swap).feeling true k ↔ k ≠ swap := by
  rw [Person.affected]
  have h : (later swap).initial k ↔ k = swap := middle swap k
  simp [h,full]

/-- Same count of thoughts before and after in each copy,
but gains on opposite tests. Every weighted distance is preserved. -/
theorem equalNumbers (weight : Bool → Nat) :
    (∀ b, Capacity ((runMind (rise b)) (rise b).start) 0 ∧
      Capacity ((runMind (rise b)) (rise b).finish) 1) ∧
    (rise false).feeling true ≠ (rise true).feeling true ∧
    (rise false).desire ≠ (rise true).desire ∧
    (∀ tests, distance weight ((rise false).feeling true) ((rise true).feeling true) tests =
      distance weight (rise false).nature (rise true).nature tests) := by
  have different : (rise false).feeling true ≠ (rise true).feeling true := by
    intro h
    have e := congrFun h false
    simp [rises] at e
  have same : (rise false).initial = (rise true).initial := by
    funext k
    simp [blank]
  have iff := (rise false).common (rise true) (up := true) grow43 grow43 same
  refine ⟨fun _ => ⟨mental4,mental3⟩,different,?_,
    (III.p57 (rise false) (rise true) (up := true) grow43 grow43 weight).2.2.mpr same⟩
  rw [Person.conscious,Person.conscious]
  exact mt iff.mpr different

/-- A changed starting response can hide a difference at the end.
Both gain the same thought by role. Only one ends with two. -/
theorem hidden :
    (rise false).feeling true = (later true).feeling true ∧
    (rise false).call true = (later true).call true ∧
    (rise false).nature ≠ (later true).nature ∧
    ¬ ∀ tests, distance (fun _ => 0) ((rise false).feeling true) ((later true).feeling true) tests =
      distance (fun _ => 0) (rise false).nature (later true).nature tests := by
  have eq : (rise false).feeling true = (later true).feeling true := by
    funext k
    cases k <;> simp [rises,further]
  have diff : (rise false).initial ≠ (later true).initial :=
    fun h => blank false true ((congrFun h true).symm ▸ ((middle true true).mpr rfl))
  refine ⟨eq,by rw [Person.changed,Person.changed,eq],?_,
    mt (III.p57 (rise false) (later true) (up := true)
      grow43 grow32 (fun _ => 0)).2.2.mp diff⟩
  intro h
  exact (by decide : true ≠ false) ((middle false true).mp ((congrFun h true).symm ▸ full true true))

/-- Conversely, different changes can end alike. -/
theorem convergence :
    (later false).desire = (later true).desire ∧
    (later false).feeling true ≠ (later true).feeling true := by
  constructor
  · rw [Person.conscious,Person.conscious]
    funext k
    simp [full]
  intro eq
  have h := congrFun eq true
  simp [further] at h

theorem losses (weight : Bool → Nat) :
    (∀ b, Capacity ((runMind (fall b)) (fall b).start) 2 ∧
      Capacity ((runMind (fall b)) (fall b).finish) 1) ∧
    (fall false).feeling false ≠ (fall true).feeling false ∧
    (∀ tests, distance weight ((fall false).feeling false) ((fall true).feeling false) tests =
      distance weight (fall false).nature (fall true).nature tests) := by
  have same : (fall false).initial = (fall true).initial :=
    funext fun k => propext (iff_of_true (full false k) (full true k))
  refine ⟨fun _ => ⟨mental2,mental3⟩,?_,
    (III.p57 (fall false) (fall true) (up := false) grow32 grow32 weight).2.2.mpr same⟩
  intro eq
  have h := ((fall false).common (fall true) (up := false) grow32 grow32 same).mp eq
  have diff : (rise false).nature false = (rise true).nature false := congrFun h false
  simp [middle] at diff

end Aligned

namespace Recipients

open DifferentResponses DifferentResponsesTests DispositionTests

/-- A separate same-world test of numerical identity. Different
bodies participate in distinct affections of the common source.
Their conditioning inputs differ but the positive responses agree
on both components, even at the same date. -/
theorem separate :
    ImageTrials.observer.subject ≠ listener.subject ∧ first.date 0 = second.date 0 ∧
    IncludesNature frame 6 3 ∧ IncludesNature frame 4 2 ∧
    standing first account 10 0 6 ∧ ¬ standing second account 10 0 4 ∧
    change (book false) (standing first account 10 0 6) (shownHere first 0 6 1) = ⟨1,0⟩ ∧
    change (book false) (standing second account 10 0 4) (shownHere second 0 4 1) = ⟨1,0⟩ := by
  obtain ⟨own,_,left⟩ := DifferentResponses.present ground one
    (firstHit 0 6 ((ImageTrials.eventIff _ _).mpr rfl))
  obtain ⟨other,_,right⟩ := DifferentResponses.present ground two (secondHit 0 4 rfl)
  exact ⟨by decide,rfl,own,other,prepared.1,prepared.2,masked _ _ left,masked _ _ right⟩

end Recipients
end Ethica.Proofs.III.IndividualAffectTests
