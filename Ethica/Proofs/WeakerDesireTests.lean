import Ethica.Proofs.WeakerDesire
import Ethica.Proofs.TruthAndForceTests
import Ethica.Proofs.ActiveJoyTests

namespace Ethica.Proofs.IV.WeakerDesireTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.ActiveJoy
open III.PowerVariation III.HelpfulImage III.HelpfulImageTests III.StrengthOfDesireTests
open TruthAndForceTests (first mid last)
open WeakerDesire PassionStrength ConsciousValue CounteringAffect

theorem sixOnly (e) (yes : force circuit 3 2 true e) : e = 6 := by
  rw [readings circuit first mid] at yes
  exact ((at2 e).mp yes.1).resolve_left (mt (at3 e).mpr yes.2)

/-- Losing 5 calls for control 7, which can be seen in every
such trial. Even the two date codes need not be the same. -/
theorem pressure (shared : Bool) : deploys circuit (means shared) 2 5 := by
  intro v trial call
  have off := ((circuit.callsIff mid trial (.inl rfl)).mp call).2
  have gone : stage v = .fatigue := Classical.byContradiction fun no =>
    off ((actionIff v 5).mpr ⟨.inl rfl,rfl,no⟩)
  have eq : (means shared).move (circuit.wire 5) = 7 := by cases shared <;> rfl
  rw [eq]
  exact ⟨rfl,.inr (.inr (.inl rfl)),gone⟩

theorem single (shared : Bool) : Capacity (circuit.wants (means shared) 3 2 true) 1 := by
  rw [WeakerDesire.reverse circuit (means shared) first mid]
  exact smallRepair shared

theorem scenario (shared : Bool) :
    reflected circuit 4 3 2 6 ∧ ActiveJoy.joint circuit 3 2 6 ∧ freshInput circuit 3 2 6 ∧
    circuit.wants (means shared) 3 2 true (move shared true) ∧
    circuit.wants (means shared) 2 4 false (move shared true) ∧
    circuit.wants (means shared) 2 4 false 7 ∧ d.event 4 1 7 ∧
    checked circuit 3 2 4 true ∧ extinguished circuit (means shared) 3 2 4 ∧
    certain circuit 4 3 ∧ (circuit.fresh (means shared) 2 3 4 false ↔ shared = false) := by
  have eq : (means shared).move (circuit.wire 5) = 7 := by cases shared <;> rfl
  have costly : ∀ e, force circuit 3 2 true e →
      crowds account 1 ((means shared).move (circuit.wire 5)) e := by
    rw [eq]
    exact fun e hit => CounteringAffectTests.pressure e hit.1
  obtain ⟨⟨e,recognize,works,input,keep,repair⟩,⟨wish,event⟩,stop,endWish,verdict,_,more⟩ :=
    p15 circuit (means shared) first mid last ConsciousValueTests.evidence
      ConsciousValueTests.controlled (by rintro _ (rfl|rfl) <;> rfl)
      (fun e _ v _ => (HelpfulImageTests.dated (ideas.idea e) v).mpr)
      ConsciousValueTests.knows (fun e yes => (sixOnly e yes).symm ▸ ActiveJoyTests.recover)
      (fun _ _ => useful shared _) grow32 grow42 ((at3 5).mpr rfl)
      (by simp [account,d,stage,acts,o]) (useful shared _) (pressure shared)
      costly cap4 (single shared) (both shared false)
  have id : e = 6 := by
    obtain ⟨z,check,same⟩ := works.2.1.1.1
    change z+10 = e+10 at same
    exact sixOnly _ ⟨Nat.add_right_cancel same ▸ check,works.2.2.1⟩
  subst e
  rw [eq] at event wish
  exact ⟨recognize,works,input,keep,repair,wish,event,stop,endWish,verdict,
    more.symm.trans (by cases shared <;> decide)⟩

/-- With controls separated, the lost gain and the earlier
exercise now call for two different restorative operations. -/
theorem strict :
    certain circuit 3 2 ∧ extinguished circuit (means false) 3 2 4 ∧
    Capacity (circuit.wants (means false) 3 2 true) 1 ∧
    Capacity (circuit.wants (means false) 2 4 false) 2 ∧
    circuit.wants (means false) 2 4 false 7 ∧ circuit.wants (means false) 2 4 false 8 := by
  obtain ⟨_,_,_,_,eight,seven,_,_,off,_⟩ := scenario false
  exact ⟨ConsciousValueTests.knows,off,single false,both false false,seven,eight⟩

/-- With a shared control, stronger feeling, total checking and
the same number of distinct wanted means all hold together. -/
theorem tie :
    moreWays (force circuit 3 2 true) (force circuit 2 4 false) ∧
    extinguished circuit (means true) 3 2 4 ∧
    Capacity (circuit.wants (means true) 3 2 true) 1 ∧
    Capacity (circuit.wants (means true) 2 4 false) 1 ∧
    ¬ circuit.fresh (means true) 2 3 4 false := by
  obtain ⟨_,_,_,_,_,_,_,_,off,_,more⟩ := scenario true
  exact ⟨CounteringAffectTests.beyond.2.2.2.2.2.2.2.1,off,single true,both true false,
    mt more.mp (by decide)⟩

def rank : PowerOrder Nat := ⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩

theorem finite (shared : Bool) :
    (∃ chain, Ascent rank (0 < ·) 1 chain) ∧
    ¬ ∀ limit, ∃ u v b, Fits (circuit.wants (means shared) u v b) (limit+1) :=
  ceiling circuit (means shared) rank (0 < ·)
    (fun y _ => ⟨y+1,Nat.zero_lt_succ _,Nat.lt_succ_self _⟩) (by decide)
    (show Capacity panel 2 from GiftTests.twoItems (by decide : (5:Nat) ≠ 6))

/-- The plan's wish is to repair 5, but the realized operation
is physically incompatible even with that target. All final
answers are active under the exact view of this observer. -/
theorem limits :
    circuit.wants (means false) 2 4 false 7 ∧
    (∀ w, IdeaEvents.input account w 1 7 → ¬ IdeaEvents.input account w 1 5) ∧
    (∀ e, ActiveJoy.active circuit 4 e) :=
  ⟨strict.2.2.2.2.1,(CounteringAffect.excludes
    (CounteringAffectTests.pressure 5 (.inl rfl))).1,
    fun e => ActiveJoy.exactView circuit 4 e (fun _ eq => eq)⟩

end Ethica.Proofs.IV.WeakerDesireTests
