import Ethica.Proofs.PresentCause
import Ethica.Proofs.PassionStrengthTests
import Ethica.Proofs.PreservingLoveTests

namespace Ethica.Proofs.IV.PresentCauseTests

open I II III PartII II.Imagery III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests
open III.PreservingLoveTests (evidence)
open III.HinderingImageTests (against)
open PassionStrength PresentCause

abbrev ok := StrengthOfDesireTests.good

def reports (n m : Nat) (first : 2 ≤ n) (last : 2 ≤ m)
    (yes no : Nat → Nat → Prop)
    (clear : ¬ veto d 1 yes n 2) (contrary : veto d 1 no m 2) :
    Reports circuit 1 2 3 where
  date b := if b then n else m
  excludes b := if b then yes else no
  hit := hit
  later b := by split <;> omega
  marks b := by
    have le : 2 ≤ if b then n else m := by split <;> omega
    have back := image _ le
    intro k key
    obtain ⟨z,ev,_,sig⟩ := back.2.2.2.2.2.2.2.1 k key
    exact ⟨z,ev,sig⟩
  detect _ := small _
  finite _ := analysis _
  trial _ := ok _ (by split <;> omega)
  clear := clear
  contrary := contrary

/-- The trace 4 is itself read as evidence of departure only in
the negative report. It really does rule out 2 in this frame. -/
def trace (n m : Nat) (first : 2 ≤ n) (last : 2 ≤ m) :=
  reports n m first last excludes evidence (by rintro ⟨_,_,bad⟩; exact bad)
    ⟨4,⟨rfl,.inr (.inl rfl),patternAt m last⟩,rfl,rfl⟩

theorem sound : ∀ z x, evidence z x → ∀ w, frame.holds w z → ¬ frame.holds w x :=
  PreservingLoveTests.unimpeded.2.1

theorem keeps {p : Reports circuit 1 2 3} {base : Nat} {up : Bool}
    (same : Circuit.extendsPower d account panel up (p.date false) (p.date true)) :
    retained p base up := by
  intro a check _ old
  rw [PresentCause.answer,supplier (p.trial false) check] at old
  rw [PresentCause.answer,supplier (p.trial true) check]
  cases up
  · exact iff_of_false (fun yes => Bool.false_ne_true (old.mp (same a yes))) Bool.false_ne_true
  exact iff_of_true (same a (old.mpr rfl)) rfl

theorem count2 : Capacity (force circuit 4 2 true) 2 := by
  rw [PassionStrengthTests.Two.level 2 (by decide)]
  exact cap2

theorem count3 : Capacity (force circuit 4 3 true) 1 := by
  rw [PassionStrengthTests.Two.level 3 (by decide)]
  exact cap3

theorem lost3 : Capacity (force circuit 2 3 false) 1 := by
  rw [readings circuit (ok 2 (by decide)) (ok 3 (by decide))]
  refine CapacityTests.single 6 ⟨(at2 6).mpr (.inr rfl),mt (at3 6).mp (by decide)⟩ ?_
  intro e change
  exact ((at2 e).mp change.1).resolve_left (mt (at3 e).mpr change.2)

theorem lost4 : Capacity (force circuit 2 4 false) 2 := by
  have eq : force circuit 2 4 false = body d account panel 2 := by
    rw [readings circuit (ok 2 (by decide)) (ok 4 (by decide))]
    exact funext fun a => propext (and_iff_left (at4 a))
  exact eq.symm ▸ cap2

def bright := trace 2 3 (by decide) (by decide)
def dark := trace 4 3 (by decide) (by decide)

/-- The contribution of 14 to 16 starts with the unopposed
appearance. One gain still remains when the person seems gone. -/
theorem gain :
    (∀ b, (SoughtRelief.feeling d (day 4) account panel (bright.date b)).love 2 ()) ∧
    appears bright true ∧ ¬ appears bright false ∧
    Capacity (force circuit 4 (bright.date false) true) 1 ∧
    Capacity (force circuit 4 (bright.date true) true) 2 ∧ tracks bright 4 true := by
  obtain ⟨credit,yes,no,_,test⟩ := p9 circuit bright (ok 4 (by decide))
    (keeps grow32) count3 count2
  refine ⟨?_,yes,no,count3,count2,test.mp (by decide)⟩
  rintro (_|_)
  · exact ⟨more43,credit false⟩
  exact ⟨more42,credit true⟩

/-- Conversely, loss of the contribution of 11 to 15 is the
additional change when the person seems present. -/
theorem loss :
    (∀ b, (SoughtRelief.feeling d (day 2) account panel (dark.date b)).hate 2 ()) ∧
    appears dark true ∧ ¬ appears dark false ∧
    Capacity (force circuit 2 (dark.date false) false) 1 ∧
    Capacity (force circuit 2 (dark.date true) false) 2 ∧ tracks dark 2 false := by
  obtain ⟨credit,yes,no,_,test⟩ := p9 circuit dark (ok 2 (by decide))
    (keeps grow43) lost3 lost4
  refine ⟨?_,yes,no,lost3,lost4,test.mp (by decide)⟩
  rintro (_|_)
  · exact ⟨more32,credit false⟩
  exact ⟨more42,credit true⟩

def same := trace 2 2 (by decide) (by decide)

/-- Change only the reading of the trace. Even sound evidence
and a genuinely perceived contrary event can leave force intact. -/
theorem tied :
    appears same true ∧ ¬ appears same false ∧
    (∃ z, Actual d account 1 (same.date false) z ∧ evidence z 2) ∧
    (∀ b, Capacity (force circuit 4 (same.date b) true) 2) ∧ ¬ tracks same 4 true := by
  obtain ⟨_,yes,no,seen,test⟩ := p9 circuit same (ok 4 (by decide))
    (fun _ _ _ on => on) count2 count2
  exact ⟨yes,no,seen,by rintro (_|_) <;> exact count2,mt test.mpr (Nat.lt_irrefl _)⟩

/-- Hold the reading fixed. The same contrary event, 7, takes
the last resource needed by both routes to exercise 6. -/
def fatigue := reports 2 4 (by decide) (by decide) against against
  PreservingLoveTests.clear HinderingImageTests.vetoed.2.2.2.2

theorem scarce :
    tracks fatigue 4 true ∧
    ∀ k l, Capacity (force circuit 4 (fatigue.date false) true) k →
      Capacity (force circuit 4 (fatigue.date true) true) l → k < l := by
  have follows := competition fatigue (ok 4 (by decide)) (.inr rfl) (at4 6)
    ((supplier (ok 2 (by decide)) (.inr rfl)).mpr ((at2 6).mpr (.inr rfl)))
    (PreservingLoveTests.shortage 6 (.inr rfl))
  refine ⟨follows,fun _ _ weak strong => ?_⟩
  exact (p9 circuit fatigue (ok 4 (by decide)) (keeps grow42)
    weak strong).2.2.2.2.mpr follows

def reverse := reports 3 4 (by decide) (by decide) against against
  (by rintro ⟨_,ev,rfl,_⟩; exact HinderingImageTests.vetoed.2.1 ev)
  HinderingImageTests.vetoed.2.2.2.2

/-- The very same resource conflict can strengthen sadness
where the cause is taken to be absent. Both losses are real. -/
theorem reversed :
    (∀ b, (SoughtRelief.feeling d (day 2) account panel (reverse.date b)).hate 2 ()) ∧
    appears reverse true ∧ ¬ appears reverse false ∧
    Capacity (force circuit 2 (reverse.date false) false) 2 ∧
    Capacity (force circuit 2 (reverse.date true) false) 1 ∧ ¬ retained reverse 2 false := by
  obtain ⟨yes,no,_⟩ := PresentCause.contrast reverse
  refine ⟨?_,yes,no,lost4,lost3,?_⟩
  · rintro (_|_)
    · exact ⟨more42,credit reverse 2 false⟩
    exact ⟨more32,credit reverse 2 true⟩
  intro keep
  have on (n : Nat) (le : 2 ≤ n) (h : body d account panel n 5) :
      supplies circuit n 5 := (supplier (ok n le) (.inl rfl)).mpr h
  have gone := keep 5 (.inl rfl)
    (iff_of_true (on 2 (by decide) ((at2 5).mpr (.inl rfl))) rfl)
    (iff_of_false (mt (supplier (ok 4 (by decide)) (.inl rfl)).mp (at4 5)) Bool.false_ne_true)
  exact Bool.false_ne_true (gone.mp (on 3 (by decide) ((at3 5).mpr rfl)))

end Ethica.Proofs.IV.PresentCauseTests
