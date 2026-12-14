import Ethica.Proofs.TemporalDistance
import Ethica.Proofs.PresentCauseTests

namespace Ethica.Proofs.IV.TemporalDistanceTests

open I II III PartII II.Imagery III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests
open III.PreservingLoveTests (evidence)
open PassionStrength PresentCause PresentCauseTests TemporalDistance

/-- The mark of departure still rules out "now". For the wider
interval use the IV.9 contrast or, beyond the horizon, departure
in both reports. Trial indices do not date the pictured event. -/
def datedPair (p : Reports circuit 1 2 3) (later : ∀ b, 2 ≤ p.date b)
    (future remote : Bool) : Pair circuit 1 2 3 where
  date := p.date
  offset b := let n : Int := if b then (if remote then 3 else 1) else 300
              if future then n else -n
  horizon := 1
  excludes h b := if h = 0 ∨ remote then evidence else p.excludes b
  hit := p.hit
  later := p.later
  marks := p.marks
  detect := p.detect
  finite := p.finite
  trial := p.trial
  cue := by
    have mark (b) : veto d o.subject evidence (p.date b) 2 :=
      ⟨4,⟨rfl,.inr (.inl rfl),patternAt _ (later b)⟩,rfl,rfl⟩
    intro b h le
    have cases : h = 0 ∨ h = 1 := by omega
    rw [outsideIff]
    rcases cases with rfl|rfl <;> cases remote <;> cases future <;> cases b <;>
      simp [mark,p.clear,p.contrary] <;> decide

def play (future remote : Bool) := datedPair bright (by rintro (_|_) <;> decide) future remote

/-- Exercise 6 needs a picture within one unit, 5 has no such need. -/
def preparation (a : Nat) (req : Nat → Prop) := req = fun h => a = 6 ∧ h = 1

theorem timing (future : Bool) : reads (play future false) preparation 4 true := by
  intro a check _ b
  rw [PresentCause.answer,supplier ((play future false).trial b) check]
  rcases check with rfl|rfl <;> cases b <;> cases future <;>
    simp only [preparation,window] <;>
    simp [distance,play,datedPair,bright,PresentCauseTests.trace,PresentCauseTests.reports,at2,at3]

theorem sharp (future : Bool) :
    (∀ b, ¬ seen (play future false) b 0) ∧
    seen (play future false) true 1 ∧ ¬ seen (play future false) false 1 ∧
    (∀ k l, Capacity (force circuit 4 ((play future false).date false) true) k →
      Capacity (force circuit 4 ((play future false).date true) true) l → k < l) := by
  have near : distance (play future false) true = 1 := by cases future <;> rfl
  have far : distance (play future false) false = 300 := by cases future <;> rfl
  have run {k l : Nat} := p10 (k := k) (l := l) (play future false) preparation (ok 4 (by decide)) (timing future)
    (by omega) (by omega) (by rw [near]; exact Nat.le_refl 1)
  have works : exposed (play future false) preparation 4 true := by
    refine ⟨6,.inr rfl,?_,?_,?_⟩
    · rw [PresentCause.answer,supplier (ok 4 (by decide)) (.inr rfl)]
      exact iff_of_false (at4 6) Bool.false_ne_true
    · rw [near]
      exact ⟨_,rfl,by rintro h ⟨_,rfl⟩; exact ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    rw [far]
    rintro ⟨req,equal,all⟩
    unfold preparation at equal
    subst req
    exact (by decide : ¬ 300 ≤ 1) (all 1 ⟨rfl,rfl⟩).2
  obtain ⟨both,yes,no,_⟩ := run count3 count2
  rw [near] at yes no
  exact ⟨both,yes,no,fun _ _ weak strong =>
    (run weak strong).2.2.2.2.2.mpr works⟩

def steady (remote : Bool) :=
  datedPair PresentCauseTests.same (by rintro (_|_) <;> decide) true remote

/-- A second route for 6 makes temporal discrimination irrelevant. -/
def backup (a : Nat) (req : Nat → Prop) :=
  preparation a req ∨ (a = 6 ∧ req = fun _ => False)

theorem masked :
    seen (steady false) true 1 ∧ ¬ seen (steady false) false 1 ∧
    reads (steady false) backup 4 true ∧
    (∀ b, Capacity (force circuit 4 ((steady false).date b) true) 2) ∧
    ¬ exposed (steady false) backup 4 true := by
  have law : reads (steady false) backup 4 true := by
    intro a check _ b
    have act := (supplier ((steady false).trial b) check).mpr (by cases b <;> exact (at2 a).mpr check)
    refine iff_of_true (iff_of_true act rfl) ?_
    rcases check with rfl|rfl
    · exact ⟨_,.inl rfl,by rintro h ⟨bad,_⟩; contradiction⟩
    exact ⟨_,.inr ⟨rfl,rfl⟩,fun _ bad => bad.elim⟩
  obtain ⟨_,yes,no,_,_,strict⟩ := p10 (steady false) backup (ok 4 (by decide))
    law (by decide) (by decide) (by decide) count2 count2
  exact ⟨yes,no,law,by rintro (_|_) <;> exact count2,mt strict.mpr (Nat.lt_irrefl _)⟩

def contraryPair := datedPair reverse (by rintro (_|_) <;> decide) false false

/-- With the same interval test, adverse interference further away
can increase sadness there. No positive routing can fit these trials. -/
theorem reversed :
    seen contraryPair true 1 ∧ ¬ seen contraryPair false 1 ∧
    Capacity (force circuit 2 (contraryPair.date true) false) 1 ∧
    Capacity (force circuit 2 (contraryPair.date false) false) 2 ∧
    ¬ ∃ routes, reads contraryPair routes 2 false := by
  refine ⟨(window _ _ _).mpr (by decide),mt (window _ _ _).mp (by decide),lost3,lost4,?_⟩
  rintro ⟨routes,law⟩
  have le := (p10 contraryPair routes (ok 2 (by decide))
    law (by decide) (by decide) (by decide) lost4 lost3).2.2.2.2.1
  exact (by decide : ¬ 2 ≤ 1) le

/-- The same trials from the baseline of fatigue. The event ruling
out the nearer interval takes the resource for both potential gains.
This proves strictness without fitting any plans to the two reports. -/
theorem unassisted :
    Capacity (force circuit 4 (contraryPair.date true) true) 1 ∧
    Capacity (force circuit 4 (contraryPair.date false) true) 0 ∧
    ∀ k l, Capacity (force circuit 4 (contraryPair.date false) true) k →
      Capacity (force circuit 4 (contraryPair.date true) true) l → k < l := by
  have zero : Capacity (force circuit 4 4 true) 0 := by
    rw [PassionStrengthTests.Two.level 4 (by decide)]
    exact cap4
  exact ⟨count3,zero,fun _ _ weak strong =>
    scarcity contraryPair (ok 4 (by decide)) (by decide) (by decide)
      (fun z key _ => PreservingLoveTests.shortage z key)
      (.inl rfl) (at4 5) ((at3 5).mpr rfl) weak strong⟩

/-- Three and three hundred units ahead, at a horizon of one.
Equal profiles can also coexist with unequal force if responses
depend on something else. -/
theorem beyond :
    (steady true).offset true = 3 ∧ (steady true).offset false = 300 ∧
    seen (steady true) true = seen (steady true) false ∧
    force circuit 4 ((steady true).date true) true = force circuit 4 ((steady true).date false) true ∧
    seen (play true true) true = seen (play true true) false ∧
    Capacity (force circuit 4 ((play true true).date true) true) 2 ∧
    Capacity (force circuit 4 ((play true true).date false) true) 1 := by
  exact ⟨rfl,rfl,(resolution _).mpr (by decide),
    distant (steady true) (ok 4 (by decide)) (fun _ _ _ _ => Iff.rfl)
      (by decide) (by decide),(resolution _).mpr (by decide),count2,count3⟩

end Ethica.Proofs.IV.TemporalDistanceTests
