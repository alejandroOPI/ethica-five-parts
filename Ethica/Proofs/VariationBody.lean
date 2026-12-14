import Ethica.Proofs.Variation
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III

open PartIII Affect

variable {X I : Type} {object : X} {rule : Prop → Prop}

/-- One object can change the availability of a particular movement.
The same rule governs all trials. Its argument says whether that
movement is already available. The other movements are left alone.
The body's repertoire, its mental scale and its sensitivity to the
object's mark may vary from trial to trial. -/
structure BodyTrial {X : Type} (object : X) (rule : Prop → Prop) where
  d : Display
  fixed : HEq d.other object
  cue : d.Cue
  marked : d.shown cue
  movement : d.own.a.Entity
  localRule : ∀ s z,
    d.own.available s z ↔
      (s cue ∧ z = movement ∧ rule (d.own.available (fun _ => False) z)) ∨
      (¬ (s cue ∧ z = movement) ∧ d.own.available (fun _ => False) z)

namespace BodyTrial

variable (r : BodyTrial object rule)

def ready := r.d.own.available (fun _ => False) r.movement
def openMark := ¬ r.d.inhibited r.cue

/-- The physical axiom supplies both sources. II.16 puts the
object's mark in the affection. II.17 presents the object. -/
theorem reception : r.d.received r.cue ↔ r.openMark := by
  have joint := II.p16 r.d.own.a.ground.cognition r.d.physical r.d.contact
  exact ⟨fun h => h.2.2,fun h => ⟨r.d.presentation.1,
    joint.2.1.2 _ r.marked,h⟩⟩

private theorem moreAt {E : Type} {old new : E → Prop} {n m : Nat} {x : E}
    (prior : Capacity old n) (later : Capacity new m)
    (rest : ∀ z, z ≠ x → (new z ↔ old z)) :
    n < m ↔ ¬ old x ∧ new x := by
  constructor
  · intro lt
    have missing : ¬ ∀ z, new z → old z := fun all =>
      Nat.not_le_of_gt lt (compareEvents later prior ⟨id,all,fun _ _ _ _ h => h⟩)
    constructor
    · intro was
      exact missing fun z h => by
        by_cases eq : z = x
        · subst z; exact was
        · exact (rest _ eq).mp h
    · exact Classical.byContradiction fun no => missing fun z h =>
        (rest _ (fun eq => no (eq ▸ h))).mp h
  · rintro ⟨no,yes⟩
    exact (freshMovement prior later (fun z h =>
      (rest _ (fun eq => no (eq ▸ h))).mpr h)).mpr ⟨_,yes,no⟩

/-- A physical opening or closing is detected by the finite
capacity comparison of III.11, on either subject's own scale. -/
theorem signs :
    (seeks r.d.response ↔ r.openMark ∧ ¬ r.ready ∧ rule False) ∧
    (avoids r.d.response ↔ r.openMark ∧ r.ready ∧ ¬ rule True) := by
  let old := r.d.own.available (fun _ => False)
  let new := r.d.own.available r.d.received
  have prior : Capacity old (r.d.own.number (fun _ => False)) := r.d.own.a.countBody _
  have later : Capacity new (r.d.own.number r.d.received) := r.d.own.a.countBody _
  have rest (z) (ne : z ≠ r.movement) : new z ↔ old z := by
    simpa only [ne,and_false,false_and,not_false_eq_true,true_and,false_or] using r.localRule r.d.received z
  have one : new r.movement ↔
      (r.openMark ∧ rule r.ready) ∨ (¬ r.openMark ∧ r.ready) := by
    rw [show new r.movement ↔ _ from r.localRule _ _,r.reception]
    by_cases yes : r.openMark <;> simp [yes,ready]
  have direction := r.d.own.direction r.d.received
  rw [Display.response,direction.1,direction.2.1,moreAt prior later rest,
    moreAt later prior (x := r.movement) (fun z ne => (rest z ne).symm),one]
  change (¬ r.ready ∧ _ ↔ _) ∧ (_ ∧ r.ready ↔ _)
  by_cases seen : r.openMark <;> by_cases was : r.ready <;> simp [seen,was]

/-- Vary the person with the time fixed, or the time with the
person fixed. No availability of all pairs of dispositions is used. -/
theorem oppositeIff (trials : I → BodyTrial object rule) :
    (∃ i j, i ≠ j ∧ seeks (trials i).d.response ∧ avoids (trials j).d.response) ↔
      rule False ∧ ¬ rule True ∧
      (∃ i, (trials i).openMark ∧ ¬ (trials i).ready) ∧
      (∃ j, (trials j).openMark ∧ (trials j).ready) := by
  constructor
  · rintro ⟨i,j,_,rise,fall⟩
    obtain ⟨yes,no,opens⟩ := ((trials i).signs).1.mp rise
    obtain ⟨seen,was,closes⟩ := ((trials j).signs).2.mp fall
    exact ⟨opens,closes,⟨i,yes,no⟩,j,seen,was⟩
  · rintro ⟨opens,closes,⟨i,yes,no⟩,j,seen,was⟩
    exact ⟨i,j,fun eq => no (eq.symm ▸ was),((trials i).signs).1.mpr ⟨yes,no,opens⟩,
      ((trials j).signs).2.mpr ⟨seen,was,closes⟩⟩

end BodyTrial
end Ethica.Proofs.III
