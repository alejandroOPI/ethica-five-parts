import Ethica.Proofs.ImaginedNecessity
import Ethica.Proofs.PresentCauseTests

namespace Ethica.Proofs.IV.ImaginedNecessityTests

open I II III II.Imagery III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests
open PassionStrength PresentCause ImaginedNecessity
open PresentCauseTests (ok keeps count2 count3)

/-- In the first description all the admitted circumstances include
the encounter. In the second the visitor may have gone. Neither
description is stipulated to be true of the present date. -/
def allows (b : Bool) (w : World) :=
  w.2 = .encounter ∨ (b = false ∧ w.2 = .idle)

theorem ordered : fixedRule account (allows true) 2 := by
  refine ⟨(true,.encounter),.inl rfl,(· = 0),
    Rule.general 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_,?_⟩
  · rintro _ rfl
    exact ⟨trivial,rfl⟩
  rintro v (yes|⟨bad,_⟩) _ rfl _
  · exact ⟨trivial,yes⟩
  cases bad

theorem uncertain : openCase frame (allows false) 2 :=
  ⟨⟨(true,.encounter),.inl rfl,rfl⟩,(true,.idle),.inr ⟨rfl,rfl⟩,by
    change ¬ Scene.idle = Scene.encounter
    decide⟩

/-- Read trace 4 either as the pattern of the later occasion,
or as a general reminder compatible with both histories. -/
def study (m : Nat) (later : 2 ≤ m) (sharp : Bool) : Study circuit 1 2 3 where
  date b := if b then 2 else m
  allows := allows
  sign z w := z = 4 ∧ (sharp = true → frame.holds w z)
  hit := hit
  later _ := by split <;> omega
  marks b := by
    have back := image (if b then 2 else m) (by split <;> omega)
    intro k key
    obtain ⟨z,ev,_,sig⟩ := back.2.2.2.2.2.2.2.1 k key
    exact ⟨z,ev,sig⟩
  detect _ := small _
  finite _ := analysis _
  trial _ := ok _ (by split <;> omega)

theorem sharp (m) (later : 2 ≤ m) : (study m later true).separates := by
  intro w ok missing
  have away : w.2 = .idle := by
    rcases ok with yes|⟨_,away⟩
    · exact (missing (account.covers w 2 yes)).elim
    exact away
  refine ⟨4,⟨rfl,.inr (.inl rfl),patternAt _ later⟩,⟨rfl,fun _ => .inr (.inl away)⟩,?_⟩
  intro v _ seen y active
  have trace : frame.holds v 4 := seen.2 rfl
  have visit : frame.holds v 2 := active.2
  exact (PresentCauseTests.sound 4 2 ⟨rfl,rfl⟩ v trace visit).elim

def scene := study 3 (by decide) true
def pair := scene.reports ordered uncertain (sharp 3 (by decide))

/-- The supporting exercise can be identified independently
of the two totals. Thought 14 supplies thought 16 under the
unopposed reading but not under the doubtful one. -/
theorem responsive : tracks pair 4 true := by
  have member : panel 6 := .inr rfl
  refine ⟨6,member,iff_of_false (mt (supplier (ok 4 (by decide)) member).mp (at4 6))
    Bool.false_ne_true,?_⟩
  rintro (_|_)
  · have no : ¬ supplies circuit 3 6 :=
      mt (supplier (ok 3 (by decide)) member).mp (mt (at3 6).mp (by decide))
    exact iff_of_false (fun yes => no (yes.mpr rfl)) (PresentCause.contrast pair).2.1
  exact iff_of_true (iff_of_true ((supplier (ok 2 (by decide)) member).mpr
    ((at2 6).mpr (.inr rfl))) rfl) (PresentCause.contrast pair).1

theorem strongerImage :
    necessary frame (allows true) 2 ∧ ¬ necessary frame (allows false) 2 ∧
    ¬ (∀ w, allows false w → ¬ frame.holds w 2) ∧ scene.sees true ∧ ¬ scene.sees false ∧
    (∀ b, credited pair 4 b) ∧
    ∀ k l, Capacity (force circuit 4 (scene.date false) true) k →
      Capacity (force circuit 4 (scene.date true) true) l → k < l := by
  have step {k l : Nat} := IV.p11 (k := k) (l := l) scene ordered uncertain (sharp 3 (by decide))
    (ok 4 (by decide)) (up := true) (keeps grow32)
  obtain ⟨all,some,still,yes,no,both,_⟩ := step count3 count2
  exact ⟨all,some,still,yes,no,both,fun _ _ low high =>
    (step low high).2.2.2.2.2.2.mpr responsive⟩

def blurred := study 2 (by decide) false

/-- The same trace is physically present. Possibility alone
supplies no denial. Both readings retain the whole image. -/
theorem noDenial :
    openCase frame (blurred.allows false) 2 ∧
    (∀ b, blurred.sees b) ∧ ¬ blurred.separates ∧
    ∀ b, Capacity (force circuit 4 (blurred.date b) true) 2 := by
  have seen : blurred.sees false := by
    apply (blurred.survivesIff false).mpr
    rintro z _ ⟨w,_,eq,_⟩
    exact ⟨(true,.encounter),.inl rfl,⟨eq,fun bad => by cases bad⟩,
      account.covers (true,.encounter) 2 rfl⟩
  exact ⟨uncertain,by rintro (_|_); exact seen; exact blurred.affirmation ordered,
    fun dist => (blurred.seenIff false).mp seen (blurred.exclusion uncertain dist),
    by rintro (_|_) <;> exact count2⟩

def still := study 2 (by decide) true

/-- Resolving the negative case now gives a genuine exclusion,
but no change of supply. The failure of strictness is separate. -/
theorem noIncrease :
    still.sees true ∧ ¬ still.sees false ∧
    (∀ b, Capacity (force circuit 4 (still.date b) true) 2) ∧
    ¬ tracks (still.reports ordered uncertain (sharp 2 (by decide))) 4 true := by
  obtain ⟨_,_,_,yes,no,_,strict⟩ := IV.p11 still ordered uncertain
    (sharp 2 (by decide)) (ok 4 (by decide)) (up := true)
    (fun _ _ _ act => act) count2 count2
  exact ⟨yes,no,by rintro (_|_) <;> exact count2,mt strict.mpr (Nat.lt_irrefl _)⟩

end Ethica.Proofs.IV.ImaginedNecessityTests
