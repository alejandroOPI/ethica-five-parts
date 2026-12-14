import Ethica.Proofs.Visitors
import Ethica.Proofs.PraisedEstimateTests
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.IV.VisitorsTests

open I II III III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HatredExchange III.SharedTransition III.ResistedBelief III.FeltIncapacity
open III.HelpfulImageTests III.StrengthOfDesireTests
open III.FavouredBeliefTests (claim)
open SelfError Visitors

noncomputable section

abbrev j := PraisedEstimateTests.later true 0
abbrev ch : Channel Nat :=
  ⟨mind d account panel 2,mind d account panel 0,16,(FavouredBeliefTests.favour true).1⟩

private theorem high : estimate j 0 = 1 := PraisedEstimateTests.intermediate.1
private theorem due : j.reality 0 < 1 := by change 0 < 1; decide
private theorem room : ∃ v, j.signal 0 = j.signal v ∧ 1 ≤ j.reality v :=
  ⟨1,rfl,show 1 ≤ (1 : Nat) from Nat.le_refl _⟩

private theorem pick : adopts j 0 (ch.response [1]) := by
  apply (lovedIff _ _ _ _).mpr
  intro k test
  have eq : k = 1 := by simpa using test
  subst k
  exact iff_of_true (Nat.le_of_eq high.symm) room

/-- Start with the supported overestimate produced in IV.49.
The exercise favoured under III.26S is the gain on the very
occasion in which the subject credits an earlier deed. -/
theorem opinion :
    PraisedEstimateTests.credited ∧ estimate j 0 = 1 ∧ j.reality 0 = 0 ∧
    (claim true).feels ∧ (claim true).aim := by
  refine ⟨(PraisedEstimateTests.verdict true 0).1,high,rfl,
    preserve j 0 ch [1] pick (by simp) due room (claim true) ground reg ?_ ?_⟩
  · exact iff_of_false ch.active.2 (mt (ch.exerciseIff _ _).mp (Nat.not_le_of_lt due))
  exact iff_of_true ch.active.1 ((ch.exerciseIff _ _).mpr (Nat.le_of_eq high.symm))

def prior (k : Nat) := k = 5
def threshold (e : Nat) := if e = 5 then 1 else 2

private theorem atVisit (n : Nat) (le : 2 ≤ n) : Visitors.visit d n 2 :=
  ⟨by decide,4,⟨rfl,.inr (.inl rfl),patternAt n le⟩,by simp [frame,edge]⟩

private theorem one : Capacity prior 1 := CapacityTests.single 5 rfl (fun _ => id)

private theorem two : Capacity (fun k => prior k ∨ k = 6) 2 := by
  have eq : (fun k => prior k ∨ k = 6) = body d account panel 2 :=
    funext fun k => propext (at2 k).symm
  rw [eq]
  exact cap2

private theorem zero : Capacity (fun k => prior k ∧ k ≠ 5) 0 :=
  CapacityTests.empty (fun _ bad => bad.2 bad.1)

private theorem initial : Visitors.reads circuit threshold prior 3 := by
  intro e key
  rw [onIff _ (good 3 (by decide)) key,at3,fitsIffCount one]
  rcases key with rfl|rfl <;> decide

private theorem added : Visitors.reads circuit threshold (fun k => prior k ∨ k = 6) 2 := by
  intro e key
  rw [onIff _ (good 2 (by decide)) key,at2,fitsIffCount two]
  exact iff_of_true key (by rcases key with rfl|rfl <;> decide)

private theorem removed : Visitors.reads circuit threshold (fun k => prior k ∧ k ≠ 5) 4 := by
  intro e key
  rw [onIff _ (good 4 (by decide)) key,fitsIffCount zero]
  exact iff_of_false (at4 _) (by rcases key with rfl|rfl <;> decide)

private theorem dissent (visitor : Nat) : backing prior visitor (estimate j 0) (j.reality 0) =
    (fun k => prior k ∧ k ≠ visitor) := by
  funext k
  rw [backing,high,ite_eq_right (Nat.not_le_of_lt due)]

/-- Hold the person pictured in the encounter fixed. Contrast
independent approval with the withdrawal of an earlier endorsement. -/
theorem responses :
    (state d account panel 3 2).love 2 () ∧ (state d account panel 3 4).hate 2 () ∧
    circuit.calls 3 2 true 6 ∧ circuit.calls 3 4 false 5 := by
  obtain ⟨_,_,_,_,love,hate,_,_⟩ := visitors j 0 ch [1] pick (by simp) due room
    prior 6 5 2 (by rw [high]; decide) (good 3 (by decide)) (good 2 (by decide))
    (good 4 (by decide)) (atVisit _ (by decide)) (atVisit _ (by decide)) threshold
    initial (by rw [high]; exact added) (by rw [dissent]; exact removed) ⟨1,cap3⟩ ⟨0,cap4⟩
  have up : circuit.calls 3 2 true 6 :=
    ((crossing (good 3 (by decide)) (good 2 (by decide)) initial added
      (fun _ => Or.inl) ⟨1,cap3⟩).2.1 6 (.inr rfl)).mpr
      ⟨mt (fitsIffCount one _).mp (by decide),two.1⟩
  have down : circuit.calls 3 4 false 5 :=
    ((crossing (good 4 (by decide)) (good 3 (by decide)) removed initial
      (fun _ => And.left) ⟨0,cap4⟩).2.2 5 (.inl rfl)).mpr
      ⟨mt (fitsIffCount zero _).mp (by decide),one.1⟩
  exact ⟨love.mpr ⟨6,.inr rfl,up⟩,hate.mpr ⟨5,.inl rfl,down⟩,up,down⟩

/-- Existing source 5 repeats praise. Source 6 corrects the
estimate but had never been counted. Neither input changes. -/
theorem repeated :
    j.reality 0 < estimate j 0 ∧ (claim true).aim ∧
    Visitors.reads circuit threshold (backing prior 5 (estimate j 0) 2) 3 ∧
    Visitors.reads circuit threshold (backing prior 6 (estimate j 0) (j.reality 0)) 3 ∧
    ¬ (state d account panel 3 3).love 2 () ∧ ¬ (state d account panel 3 3).hate 2 () := by
  have seen : backing prior 5 (estimate j 0) 2 = prior :=
    Visitors.echo prior 5 _ 2 (by rw [high]; decide) rfl
  have ignored : backing prior 6 (estimate j 0) (j.reality 0) = prior := by
    rw [dissent]
    exact funext fun k => propext ⟨And.left,fun key => ⟨key,by change k = 5 at key; omega⟩⟩
  obtain ⟨more,_,_,_,_,_,warm,cold⟩ := visitors j 0 ch [1] pick (by simp) due room
    prior 5 6 2 (by rw [high]; decide) (good 3 (by decide)) (good 3 (by decide))
    (good 3 (by decide)) (atVisit _ (by decide)) (atVisit _ (by decide)) threshold
    initial (seen.symm ▸ initial) (ignored.symm ▸ initial) ⟨1,cap3⟩ ⟨1,cap3⟩
  rw [dissent] at ignored
  have same : (fun k => prior k ∨ k = 5) = prior :=
    funext fun k => or_self (prior k)
  rw [same] at warm
  rw [ignored] at cold
  have impossible : ¬ newly panel threshold prior prior := fun ⟨_,_,off,on⟩ => off on
  exact ⟨more,opinion.2.2.2.2,seen.symm ▸ initial,by rw [dissent,ignored]; exact initial,
    mt warm.mp impossible,mt cold.mp impossible⟩

/-- The repair works through 7. Does that control also end the
visit? Keep the hatred and change only this part of the forecast. -/
def remains (canEnd : Bool) (op : Nat) (on : Bool) :=
  ¬ (canEnd = true ∧ op = 7 ∧ on = true)

theorem avoidance (canEnd : Bool) :
    (state d account panel 3 4).hate 2 () ∧ circuit.wants (means false) 3 4 false 7 ∧
    (Visitors.avoids circuit (means false) 3 4 (remains canEnd) ↔ canEnd = true) := by
  have use := useful false 5
  refine ⟨responses.2.1,
    (circuit.wantsIff (means false) (good 3 (by decide)) (good 4 (by decide)) _).mpr
      ⟨5,⟨(at3 5).mpr rfl,at4 5⟩,use,rfl⟩,?_⟩
  rw [avoidsIff (means false) (good 4 (by decide)) (good 3 (by decide)) removed initial]
  constructor
  · rintro ⟨_,_,_,_,_,_,gone⟩
    exact Classical.byContradiction fun no => gone (fun yes => no yes.1)
  rintro rfl
  exact ⟨5,.inl rfl,mt (fitsIffCount zero _).mp (by decide),one.1,use,
    fun yes => Bool.false_ne_true yes.2.2,fun no => no ⟨rfl,rfl,rfl⟩⟩

theorem rank :
    Accurate j 1 ∧ estimate (PraisedEstimateTests.judgment true) 1 < estimate j 1 ∧
    ¬ ClearAt (PraisedEstimateTests.judgment true) 1 ∧
    ch.reverseResponse [1] (2 - 1) < ch.reverseResponse [1] (1 - 1) ∧
    ¬ ch.reverseResponse [1] (1 - 1) < ch.reverseResponse [1] (0 - 1) := by
  have yes : estimate j 1 = 1 := high
  have above : estimate (PraisedEstimateTests.judgment true) 1 < estimate j 1 := by
    rw [yes]; exact Nat.zero_lt_one
  have test := relative j (PraisedEstimateTests.judgment true) 1 (Nat.le_refl _) above
  have eq : estimate j 1 = j.reality 1 := yes
  have low := test.resolve_left (fun high => Nat.lt_irrefl _ (eq ▸ high.1))
  exact ⟨eq,above,low.2,(companions ch [1] 1 2 1).mpr
    ⟨1,by simp,by decide,by decide,by decide⟩,Nat.lt_irrefl _⟩

end
end Ethica.Proofs.IV.VisitorsTests
