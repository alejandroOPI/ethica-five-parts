import Ethica.Proofs.ContingentDesire
import Ethica.Proofs.WeakerDesireTests
import Ethica.Proofs.PossibleReturnTests
import Ethica.Proofs.PresentCauseTests

namespace Ethica.Proofs.IV.ContingentDesireTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.HelpfulImageTests III.StrengthOfDesireTests
open IV.PossibleReturnTests.OneMore
open IV.PresentCauseTests (bright dark count3)
open IV.TruthAndForceTests (first mid last)
open ContingentDesire EasierChecks PassionStrength PossibleReturn

def description (_ : Bool) := frame.has 2

/-- The trial where the cause is pictured as present also carries
a noon image. The current time and the pictured time differ. -/
theorem study : Cases bright times description PossibleReturnTests.OneMore.blank true marks excludes 4 2 6 where
  initial := last
  next := mid
  refines _ _ := rfl
  absent := twoAgainstOne.2.1
  noDate := without
  future := rfl
  forecast := twoAgainstOne.2.2.2.1
  distinct := mt (route (d := d) (n := 3) need (show panel 6 from .inr rfl)).mpr
    (mt (at3 6).mp (by decide))
  rest z test ne := by
    have eq := test.resolve_right ne
    subst z
    rw [← route need (show panel 5 from .inl rfl),← route need (show panel 5 from .inl rfl)]
    exact iff_of_true ((at3 _).mpr rfl) ((at2 _).mpr (.inl rfl))
  matchesNow _ _ := Iff.rfl
  retains := grow43

/-- Repair operation 7 from IV.15 is deployed while the cause
of the loss is imagined as present. -/
def pressure : Rival circuit where
  means := means true
  origin := 2
  contactDate := 1
  source := 2
  mark := 3
  report := dark
  up := false
  start := mid
  wish := by
    obtain ⟨_,_,_,_,_,wish,arrived,_⟩ := WeakerDesireTests.scenario true
    exact ⟨7,wish,arrived⟩

theorem seven (z) : demand pressure z ↔ z = 7 := by
  constructor
  · rintro ⟨⟨a,_,eq,_⟩,_⟩
    exact eq.symm
  rintro rfl
  obtain ⟨_,_,_,_,_,wish,arrived,_⟩ := WeakerDesireTests.scenario true
  exact ⟨wish,arrived⟩

/-- Each hand can perform one operation at a time. Operation 7
and operation 8 need the same hand. Operation 9 uses the other. -/
def hand (x : Nat) := decide (x = 9)
def rivals (x y : Nat) := ¬ ∃ assignment : Bool → Nat,
  assignment (hand x) = x ∧ assignment (hand y) = y

theorem incompatible : rivals 7 8 := by
  rintro ⟨_,a,b⟩
  exact (by decide : (7 : Nat) ≠ 8) (a.symm.trans b)

theorem free : ¬ rivals 7 9 :=
  fun no => no ⟨fun side => if side then 9 else 7,rfl,rfl⟩

def key (shared k : Bool) := if shared then 8 else if k then 9 else 8

def controls (shared : Bool) : circuit.Means where
  move := key shared
  plan :=
    { operations := fun u => u = 8 ∨ u = 9
      key := id
      background := fun _ _ => False
      rule := fun e req => req = (· = key shared (decide (e = 6))) }

theorem useful (shared : Bool) (e : Nat) : circuit.useful (controls shared) e := by
  refine ⟨?_,⟨_,rfl,fun _ mem diff => (diff mem).elim⟩,?_⟩
  · change key shared (decide (e = 6)) = 8 ∨ key shared (decide (e = 6)) = 9
    cases shared <;> unfold key <;> grind
  rintro _ rfl _
  rfl

theorem starts (shared : Bool) (u) :
    circuit.wants (controls shared) 4 3 true u ↔ u = 8 := by
  rw [circuit.wantsIff _ last first]
  constructor
  · rintro ⟨a,change,_,rfl⟩
    have eq := (at3 a).mp change.1
    subst a
    cases shared <;> rfl
  rintro rfl
  exact ⟨5,⟨(at3 5).mpr rfl,at4 5⟩,useful shared _,by cases shared <;> rfl⟩

/-- With independent controls, the very same deployed operation
blocks all contingent requests and leaves a present one available. -/
theorem competition :
    contingent times description true 2 ∧ ConsciousValue.certain circuit 4 3 ∧
    PresentCause.appears dark true ∧
    blocks demand rivals (circuit.wants (controls false) 4 3 true) pressure ∧
    ¬ blocks demand rivals (circuit.wants (controls false) 4 2 true) pressure ∧
    easier (demand (c := circuit)) rivals (circuit.wants (controls false) 4 3 true)
      (circuit.wants (controls false) 4 2 true) := by
  obtain ⟨uncertain,known,_,_,_,_,criterion⟩ :=
    IV.p17 study (controls false) rivals cap4 count3
      ⟨8,(starts false _).mpr rfl⟩
  have all : blocks demand rivals (circuit.wants (controls false) 4 3 true) pressure := by
    intro x yes
    rw [(starts false x).mp yes]
    exact ⟨7,(seven 7).mpr rfl,incompatible⟩
  have still : ∀ z, demand pressure z → ¬ rivals z 9 :=
    fun z hit => ((seven z).mp hit).symm ▸ free
  refine ⟨uncertain,known,(present pressure).1,all,?_,
    criterion.mpr ⟨useful false _,pressure,all,still⟩⟩
  intro blocked
  have nine : circuit.wants (controls false) 4 2 true 9 :=
    (circuit.wantsIff _ last mid _).mpr
      ⟨6,⟨(at2 _).mpr (.inr rfl),at4 _⟩,useful false _,rfl⟩
  obtain ⟨z,hit,no⟩ := blocked 9 nine
  exact still z hit no

/-- Sharing control 8 preserves the difference in feeling.
No menu of the very same rivals can now distinguish the plans. -/
theorem shared :
    moreWays (force circuit 4 3 true) (force circuit 4 2 true) ∧
    ¬ easier (demand (c := circuit)) rivals (circuit.wants (controls true) 4 3 true)
      (circuit.wants (controls true) 4 2 true) := by
  obtain ⟨_,_,_,_,_,more,criterion⟩ :=
    IV.p17 study (controls true) rivals cap4 count3
      ⟨8,(starts true _).mpr rfl⟩
  refine ⟨more,fun strict => ?_⟩
  obtain ⟨_,v,all,spared⟩ := criterion.mp strict
  obtain ⟨z,hit,no⟩ := all 8 ((starts true _).mpr rfl)
  exact spared z hit no

end Ethica.Proofs.IV.ContingentDesireTests
