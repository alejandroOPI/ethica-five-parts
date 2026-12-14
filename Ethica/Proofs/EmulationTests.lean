import Ethica.Proofs.Emulation
import Ethica.Proofs.FellowFeelingTests
import Ethica.Proofs.IncidentalDesireTests

namespace Ethica.Proofs.III.EmulationTests

open I II PartIII Affect Emulation FellowFeelingTests AccidentalAffectTests IncidentalDesireTests

noncomputable section

/-- Two roles use separate presentations of the pattern from
III.15. Trial 5 models the pictured appetite and trial 2 the
observer's. Trial 0 drops the cue. These are comparisons within
one experimental model, not two independently constructed minds. -/
def study (input : Bool → Prop) (trial : Nat) (key : Bool → Bool) : Study Bool Bool where
  subject := build true
  move := (2 : Nat)
  input := input
  key := key
  trial cut := match cut with
    | none => trial
    | some b => if key b then trial else 0

abbrev theirs := study (picture 5) 5 id
abbrev mine (key) := study (read 5) 2 key

private theorem marksAgree (k) (test : (build true).tests k) :
    read 5 k ↔ picture 5 k := (imaged true).2.2.2.2.2.1 k test

private theorem original : picture 5 false ∧ ¬ picture 5 true := by
  refine ⟨.self _,?_⟩
  intro bad
  have stop : ¬ ready true (picture 5) := fun yes => yes.2 bad
  have blank : ¬ ready true (fun _ => False) := fun yes => yes.1
  have gain := (imaged true).2.2.2.2.2.2.1
  simp only [build,player,Disposition.change,ite_eq_right stop,ite_eq_right blank] at gain
  exact Nat.lt_irrefl _ gain

private theorem calibrated {input : Bool → Prop} (on : input false) (off : ¬ input true)
    (trial : Nat) (yes : pattern trial) (key : Bool → Bool) :
    tracks (study input trial key) (wants true) := by
  apply monitor _ ground (op true) reg IncidentalDesireTests.laws via tracking display
    (AccidentalAffectTests.dated _)
  · intro cut
    rw [(study input trial key).subject.realizes]
    let s := study input trial key
    have first : Emulation.signs s cut false ↔ pattern (s.trial cut) := by
      cases cut with
      | none => simp [Emulation.signs,s,study,on,yes]
      | some b =>
        cases h : key b <;> simp [Emulation.signs,s,study,on,h,yes]
        simp [pattern,linked]
    have active : account.exerts (d.date (s.trial cut)) 15 16 ↔ pattern (s.trial cut) :=
      ⟨fun a => a.1,fun h => ⟨h,.inr rfl⟩⟩
    constructor
    · intro a
      refine ⟨pos true,neg true,⟨rfl,rfl,rfl⟩,?_,?_⟩
      · rintro _ ⟨_,rfl⟩
        exact first.mpr (active.mp a)
      intro k eq h
      change k = true at eq
      subst k
      exact off h.1
    rintro ⟨p,q,law,take,_⟩
    have eq : p = pos true := law.2.1
    exact active.mpr (first.mp (take false (eq.symm ▸ (show pos true false from ⟨rfl,rfl⟩))))
  intro cut works
  refine ⟨event _,?_⟩
  intro v same _
  have eq : d.date ((study input trial key).trial cut) = v := (display.same _ _ _).mp same
  subst v
  exact ⟨⟨.inl rfl,rfl,works.1⟩,works⟩

private theorem represented : tracks theirs (wants true) :=
  calibrated original.1 original.2 5 (.inr (.inr rfl)) id

private theorem viewer (key) : tracks (mine key) (wants true) :=
  calibrated ((marksAgree false ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩).mpr original.1)
    (mt (marksAgree true ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inr rfl⟩).mp original.2) 2 (.inr (.inl rfl)) key

private theorem target : Emulation.directed theirs (wants true) false := by
  have yes : wants true 5 := by
    apply (represented none).mpr
    apply (build true).realizes _ _ |>.mpr
    refine ⟨pos true,neg true,⟨rfl,rfl,rfl⟩,?_,?_⟩
    · rintro _ ⟨_,rfl⟩
      exact ⟨original.1,by simp⟩
    intro k eq hit
    change k = true at eq
    subst k
    exact original.2 hit.1
  refine ⟨yes,?_⟩
  rintro (_|_)
  · exact iff_of_true episode.2.1 rfl
  exact iff_of_false (fun no => no yes) (Ne.symm Bool.false_ne_true)

private theorem relay (key) :
    copies theirs (mine key) ∧ copies (mine key) theirs ∧
    ∀ a, (mine key).subject.tests a →
      ((mine key).input a ↔ theirs.input a) := by
  have same (p q) (rule : (build true).rule (2 : Nat) p q) :=
    (show ∃ pos neg, (build true).rule (2 : Nat) pos neg ∧
      (∀ a, pos a → p a) ∧ (∀ a, neg a → q a) from ⟨p,q,rule,fun _ => id,fun _ => id⟩)
  exact ⟨same,same,marksAgree⟩

theorem shared :
    Emulation.directed theirs (wants true) false ∧
    Emulation.directed (mine id) (wants true) false ∧ ¬ wants true 0 := by
  obtain ⟨forward,back,signals⟩ := relay id
  exact ⟨target,III.emulation forward back signals represented (viewer id) target rfl⟩

/-- Keep the full image, rules and both affirmative answers
fixed. Interchange the two object names for the observer. -/
theorem exchanged :
    wants true 5 ∧ wants true 2 ∧ Emulation.directed theirs (wants true) false ∧
    Emulation.directed (mine Bool.not) (wants true) true ∧
    ¬ Emulation.directed (mine Bool.not) (wants true) false := by
  obtain ⟨forward,back,signals⟩ := relay Bool.not
  obtain ⟨yes,_,iff⟩ := translated forward back signals represented (viewer _) target Bool.not
    (fun _ => rfl)
  exact ⟨target.1,yes,target,(iff true).mpr (by decide),
    fun bad => (Ne.symm Bool.false_ne_true) (((iff false).mp bad true).mp rfl)⟩

/-- The recovered power and the unaltered marks leave a
silent solution when the desire test fails to monitor its input. -/
theorem silence :
    Emulation.directed theirs (wants true) false ∧
    (∀ k, (build true).tests k → (read 5 k ↔ picture 5 k)) ∧
    ¬ Emulation.directed (mine id) (wants false) false ∧
    ¬ tracks (mine id) (wants false) := by
  have no : ¬ Emulation.directed (mine id) (wants false) false :=
    fun aim => silent.2.2 aim.1
  obtain ⟨forward,back,signals⟩ := relay id
  exact ⟨target,marksAgree,no,fun ok =>
    no (III.emulation forward back signals represented ok target rfl).1⟩

end
end Ethica.Proofs.III.EmulationTests
