import Ethica.Proofs.SelfAppraisal
import Ethica.Proofs.FellowFeelingTests

namespace Ethica.Proofs.III.SelfAppraisalTests

open I II PartII PartIII Affect Imagery ImaginedAffection BodilyDispositions
open FellowFeeling SelfAppraisal
open DispositionTests (frame ground ideas inputs account Trial)
open ImageTrials (observer d hit eventIff)
open ImageTests (quiet clear)
open FellowFeelingTests (build marks openAll role picture read ready player)

noncomputable section

/-- First 9, then 6. The change of order preserves each
registration. The remembered movement and current impression
are different events, on different dates. -/
def index (n : Nat) := if n = 0 then 1 else 0
def trials : Trials observer Nat where
  date n := d.date (index n)
  actual n := d.actual (index n)
  fidelity n := d.fidelity (index n)
  event n := d.event (index n)

private theorem reg : trials.Registered account 3 :=
  ⟨fun n => ImageTrials.laws (index n),
    ⟨1,6,(eventIff 0 6).mpr rfl,d.represented ground ImageTrials.reg 0 6 ((eventIff 0 6).mpr rfl)⟩,
    fun no => (no rfl).elim⟩

private def code : Option Trial → Nat
  | none => 0
  | some (false,false) => 1
  | some (false,true) => 2
  | some (true,false) => 3
  | some (true,true) => 4

def view : Form.Display observer where
  write w := (· = code w)
  read := by
    let decode : Nat → Option Trial := fun
      | 1 => some (false,false)
      | 2 => some (false,true)
      | 3 => some (true,false)
      | 4 => some (true,true)
      | _ => none
    have undo (s) : decode (code s) = s := by
      rcases s with _|⟨(_|_),(_|_)⟩ <;> rfl
    intro s t eq
    have yes : code s = code t := (congrFun eq (code s)).mp rfl
    exact (undo s).symm.trans ((congrArg decode yes).trans (undo t))

def back (v : Option Trial) := v.map fun t => (!t.1,!t.2)
abbrev mine := owns account view back (trials.date 1) 9

private theorem like (p : Constitution Bool) : p.alike p := by
  have send : p.simulates p := ⟨id,fun _ _ eq => eq,fun _ _ _ law =>
    ⟨_,_,law,fun _ => id,fun _ => id⟩⟩
  exact ⟨send,send⟩

private theorem other : contact trials.event account trials.date 1 1 2 4 := by
  obtain ⟨_,ev,_,req,law,own,_,acts⟩ := DispositionTests.incoming (ImageTrials.setting 0)
  exact ⟨ev,by decide,req,law,own,by
    change req = inputs 4 at law
    rw [law]
    exact .inl ⟨by decide,by decide,.inr rfl⟩,acts⟩

private theorem closed {v y : Nat} (away : v < 4 ∨ 9 < v) (key : 4 ≤ y) (le : y ≤ 5) :
    ¬ Involves frame v y := by
  intro path
  cases path with
  | self => omega
  | @via _ z _ req tail =>
    have zero : z = 0 := by simp [frame,inputs] at req; omega
    subst z
    have root : Substance frame 0 := by
      refine ⟨.inl rfl,?_⟩
      intro a on
      simp [frame,inputs] at on
      exact on
    have := involvesSelf _ root tail
    omega

private theorem safe (b) : separate trials 1 (build b) (marks 5) 4 := by
  intro k _ z ev _
  have eq : z = 6 := (eventIff 0 z).mp ev
  subst z
  have bounds : marks 5 k = 4 ∨ marks 5 k = 5 := by cases k <;> simp [marks]
  refine ⟨by omega,?_⟩
  intro v req away
  simp [frame,inputs] at req
  exact closed (by omega) (by omega) (by omega)

private theorem signs (k : Bool) : picture 5 k ↔ k = false := by
  cases k
  · exact ⟨fun _ => rfl,fun _ => .self _⟩
  refine ⟨fun path => ?_,fun bad => nomatch bad⟩
  change Involves frame 4 5 at path
  cases path with
  | via req tail =>
    simp [frame,inputs] at req
    exact (closed (by omega) (by decide) (by decide) tail).elim

/-- The observer treats 9 as sufficient for the sign of 4.
In the variant with a backup, 5 alone would also suffice. -/
def story (backup : Bool) : Story Nat Bool := fun k need =>
  k = false ∧ (need = (· = 9) ∨ backup = true ∧ need = (· = 5))
def scene (x : Nat) := x = 9 ∨ x = 5
abbrev control (backup) := predicts (story backup) (omitAct scene 9)
abbrev felt (b) := (build b).body.change (read 5)
abbrev pictured (b) := (build b).body.change (picture 5)

private theorem fit (backup k) : predicts (story backup) scene k ↔ picture 5 k := by
  rw [signs]
  exact ⟨fun ⟨_,law,_⟩ => law.1,
    fun key => ⟨_,⟨key,.inl rfl⟩,fun _ eq => .inl eq⟩⟩

private theorem caseOf (b : Bool) :
    mine ∧ (credits seeks mine (felt b) (build b) (control false) ↔ seeks (pictured b)) ∧
      (credits avoids mine (felt b) (build b) (control false) ↔ avoids (pictured b)) ∧
      (trials.during 0).sees (ideas.idea 9) := by
  have deed : trials.event 0 3 9 := (eventIff 1 9).mpr rfl
  obtain ⟨own,_,up,down,_,_,seen⟩ :=
    III.p30 (n := 1) (mark := marks 5) (inhibit := openAll) (excludes := quiet)
      ground reg deed (by decide : 0 < 1) other (hit 4 (.inl rfl))
      (.inl ⟨rfl,.inr (.inr (.inl ⟨by decide,by decide,.inl rfl⟩))⟩)
      (Nat.le_refl _) (clear 0 4) (clear 0 1)
      (fun lt => (Nat.lt_irrefl _ lt).elim) (fun lt => (Nat.lt_irrefl _ lt).elim)
      (fun id => if id = 1 then build false else build b) (build b) (like _) (safe b)
      (fun _ _ _ => id) view (DispositionTests.agrees 3 (by decide)) back rfl
      (fun v same => congrArg (fun w => view.atLevel 1 (back w)) ((view.same 1 _ _).mp same))
      (story false) scene (fun k _ => fit false k) (by
        rintro _ _ _ req ⟨_,rfl|⟨bad,_⟩⟩ _
        · exact rfl
        · contradiction)
  exact ⟨own,up,down,seen⟩

/-- III.30S. The observer rejoices and credits the movement.
The other loses a capacity. No causal chain even leaves 9. -/
theorem conceit :
    (trials.during 0).sees (ideas.idea 9) ∧
    credits seeks mine (felt true) (build true) (control false) ∧
    avoids (pictured false) ∧ ¬ Path frame.cause 9 4 ∧
    ¬ knowsLink account view back (trials.date 1) 9 4 := by
  obtain ⟨own,up,_,seen⟩ := caseOf true
  obtain ⟨_,_,_,gain,loss⟩ := FellowFeelingTests.mistaken
  have no : ¬ Path frame.cause 9 4 := by
    have absent (u) : ¬ frame.cause 9 u := by simp [frame,inputs]; omega
    intro chain
    cases chain with
    | edge link | step link _ => exact absent _ link
  exact ⟨seen,up.mpr gain,loss,no,mt (linkIff (n := 1) reg (hit 4 (.inl rfl)) own).mp no⟩

theorem regret :
    credits avoids mine (felt false) (build false) (control false) :=
  (caseOf false).2.2.1.mpr FellowFeelingTests.mistaken.2.2.2.2

/-- The represented sign and the felt joy remain unchanged.
Knowing one's own participation does not make 9 necessary
even in the observer's own account of the response. -/
theorem alternative :
    mine ∧ seeks (felt true) ∧
    (∀ k, predicts (story true) scene k ↔ picture 5 k) ∧
    ¬ credits seeks mine (felt true) (build true) (control true) := by
  have same : control true = picture 5 := by
    funext k
    apply propext
    rw [signs]
    exact ⟨fun ⟨_,law,_⟩ => law.1,
      fun key => ⟨_,⟨key,.inr ⟨rfl,rfl⟩⟩,by rintro _ rfl; exact ⟨.inr rfl,by decide⟩⟩⟩
  refine ⟨conceit.2.1.1,conceit.2.1.2.1,fit true,fun no => no.2.2 ?_⟩
  rw [same]
  exact FellowFeelingTests.mistaken.2.2.2.1

end
end Ethica.Proofs.III.SelfAppraisalTests
