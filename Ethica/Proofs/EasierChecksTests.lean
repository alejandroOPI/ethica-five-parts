import Ethica.Proofs.EasierChecks
import Ethica.Proofs.PresentCauseTests
import Ethica.Proofs.WeakerDesireTests

namespace Ethica.Proofs.IV.EasierChecksTests

open I II III PartII II.Imagery III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests
open PresentCauseTests (bright ok count2 count3)
open PassionStrength PresentCause ConsciousValue EasierChecks

def dates : TemporalDistance.Pair circuit 1 2 3 where
  date := bright.date
  offset b := if b then 0 else 1
  horizon := 1
  excludes h b := if h = 0 then bright.excludes b else HelpfulImageTests.excludes
  hit := bright.hit
  later := bright.later
  marks := bright.marks
  detect := bright.detect
  finite := bright.finite
  trial := bright.trial
  cue := by
    intro b h limit
    rw [TemporalDistance.outsideIff]
    by_cases zero : h = 0
    · subst h
      cases b
      · exact iff_of_true bright.contrary (by decide)
      exact iff_of_false bright.clear (by decide)
    simp only [ite_eq_right zero]
    refine iff_of_false ?_ ?_
    · rintro ⟨_,_,bad⟩
      exact bad
    cases b <;> simp <;> omega

def plan (left right : Nat) : circuit.Means where
  move := fun b : Bool => if b then right else left
  plan :=
    { operations := fun u => u = left ∨ u = right
      key := id
      background := fun _ _ => False
      rule := fun e req => req = (· = if e = 6 then right else left) }

theorem usable (l r e : Nat) : circuit.useful (plan l r) e := by
  have eq : (plan l r).move (circuit.wire e) = if e = 6 then r else l := by
    change (if decide (e = 6) then r else l) = _
    simp
  unfold Circuit.useful
  rw [eq]
  refine ⟨?_,⟨_,rfl,fun _ mem diff => (diff mem).elim⟩,?_⟩
  · split
    · exact .inr rfl
    exact .inl rfl
  rintro _ rfl _
  rfl

theorem one (l r z : Nat) : circuit.wants (plan l r) 4 3 true z ↔ z = l := by
  rw [circuit.wantsIff _ (ok 4 (by decide)) (ok 3 (by decide))]
  constructor
  · rintro ⟨y,⟨live,_⟩,_,rfl⟩
    obtain rfl := (at3 _).mp live
    rfl
  rintro rfl
  exact ⟨5,⟨(at3 _).mpr rfl,at4 _⟩,usable _ _ _,rfl⟩

theorem two (l r z : Nat) : circuit.wants (plan l r) 4 2 true z ↔ z = l ∨ z = r := by
  rw [circuit.wantsIff _ (ok 4 (by decide)) (ok 2 (by decide))]
  constructor
  · rintro ⟨y,⟨live,_⟩,_,rfl⟩
    rcases (at2 _).mp live with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨5,⟨(at2 _).mpr (.inl rfl),at4 _⟩,usable _ _ _,rfl⟩
  exact ⟨6,⟨(at2 _).mpr (.inr rfl),at4 _⟩,usable _ _ _,rfl⟩

theorem certain3 : certain circuit 4 3 := WeakerDesireTests.scenario false |>.2.2.2.2.2.2.2.2.2.1

def light : Pleasure circuit where
  means := plan 4 7
  base := 4
  now := 3
  result := 3
  before := ok 4 (by decide)
  current := ok 3 (by decide)
  final := ok 3 (by decide)
  good := certain3
  present := ⟨1,2,3,PresentCauseTests.trace 3 3 (by decide) (by decide),rfl⟩
  engaged := ⟨_,(one _ _ _).mpr rfl⟩

def heavy : Pleasure circuit where
  means := plan 4 7
  base := 4
  now := 2
  result := 4
  before := ok 4 (by decide)
  current := ok 2 (by decide)
  final := ok 4 (by decide)
  good := (comparison circuit (ok 4 (by decide)) (ok 2 (by decide))).mpr
    ⟨2,cap2.1,fun hit => (by decide : ¬ 2 ≤ 0) (cap4.2 _ hit)⟩
  present := ⟨1,2,3,bright,rfl⟩
  engaged := ⟨_,(two _ _ _).mpr (.inl rfl)⟩

def menu (b : Bool) := if b then heavy else light

def weak := circuit.wants (plan 3 5) 4 3 true
def strong := circuit.wants (plan 3 5) 4 2 true

theorem carriedOut (b : Bool) (z : Nat) (yes : asks menu b z) :
    d.event (menu b).result 1 z := by
  cases b
  · obtain rfl := (one 4 7 z).mp yes
    exact ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
  rcases (two 4 7 z).mp yes with rfl|rfl
  · exact ⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  exact WeakerDesireTests.scenario false |>.2.2.2.2.2.2.1

theorem separate : opposes circuit 4 3 ∧ ¬ opposes circuit 4 5 ∧ opposes circuit 7 5 := by
  refine ⟨?_,?_,(CounteringAffect.excludes (CounteringAffectTests.pressure 5 (.inl rfl))).1⟩
  · intro w yes no
    have live4 : pattern w.2 := PowerVariation.occurs yes
    have live3 : w.2 = .encounter := PowerVariation.occurs no
    unfold pattern at live4
    grind
  intro stop
  exact stop (d.date 3)
    (ImaginedAffection.actual d ground reg (carriedOut false 4 ((one _ _ _).mpr rfl))).input
    (PowerVariation.member need (.inl rfl) ⟨rfl,by decide⟩)

theorem mild : blocks (asks menu) (opposes circuit) weak false := by
  intro x yes
  obtain rfl := (one _ _ _).mp yes
  exact ⟨4,(one _ _ _).mpr rfl,separate.1⟩

theorem complete : blocks (asks menu) (opposes circuit) strong true := by
  intro x yes
  rcases (two _ _ _).mp yes with rfl|rfl
  · exact ⟨4,(two _ _ _).mpr (.inl rfl),separate.1⟩
  exact ⟨7,(two _ _ _).mpr (.inr rfl),separate.2.2⟩

/-- Gain 5 needs operation 3, gain 6 needs operation 5.
Demand 4 is enough to prevent 3 but can coexist with 5. -/
theorem strict :
    certain circuit 4 3 ∧ certain circuit 4 2 ∧
    Capacity (force circuit 4 3 true) 1 ∧ Capacity (force circuit 4 2 true) 2 ∧
    easier (asks menu) (opposes circuit) weak strong := by
  obtain ⟨present,_,_,_,iff⟩ := p16 dates rfl (by decide) (plan 3 5) menu
    (ok 4 (by decide)) certain3 (fun e _ => usable _ _ e) grow32
    PresentCauseTests.gain.2.2.2.2.2 count3 count2
  refine ⟨certain3,present,count3,count2,iff.mpr ⟨false,mild,6,?_,?_,usable _ _ _,?_⟩⟩
  · change force circuit 4 2 true 6
    rw [readings circuit (ok 4 (by decide)) (ok 2 (by decide))]
    exact ⟨(at2 _).mpr (.inr rfl),at4 _⟩
  · change ¬ force circuit 4 3 true 6
    rw [readings circuit (ok 4 (by decide)) (ok 3 (by decide))]
    exact fun hit => (by decide : ¬ 6 = 5) ((at3 6).mp hit.1)
  intro w yes
  obtain rfl := (one 4 7 w).mp yes
  exact separate.2.1

/-- Both demands made by the heavier rival are exercised. In
particular 7 is the load that defeated the gain in IV.15. -/
theorem defeated :
    certain circuit 4 3 ∧
    WeakerDesire.extinguished circuit (plan 3 5) 4 3 4 ∧
    WeakerDesire.extinguished circuit (plan 3 5) 4 2 4 :=
  bothQuenched menu (plan 3 5) true (z := 7) (ok 4 (by decide)) (ok 3 (by decide))
    (ok 2 (by decide)) grow42 ((two 4 7 7).mpr (.inr rfl)) (carriedOut true)
    (by intro y hit; apply CounteringAffectTests.pressure; exact hit.elim And.left And.left)
    ⟨5,(at3 5).mpr rfl,at4 5⟩ cap4

/-- The demand survives exclusion of the desired operation.
Only the heavier rival quenches either desire in this menu. -/
theorem persists :
    ¬ IdeaEvents.input account (d.date 3) 1 3 ∧ weak 3 ∧
    ¬ quenchesMore menu (plan 3 5) 4 3 2 := by
  have wish : weak 3 := (one _ _ _).mpr rfl
  refine ⟨barred menu false mild (carriedOut false) 3 wish,wish,?_⟩
  rintro ⟨_,(_|_),stop,still⟩
  · exact stop 3 wish wish
  exact still defeated.2.2

/-- Strict growth in forces and in wanted operations, but no
intermediate rival. One and the same rival can stop either. -/
theorem onlyHeavy :
    blocks (asks (fun _ : Unit => heavy)) (opposes circuit) strong () ∧
    blocks (asks (fun _ : Unit => heavy)) (opposes circuit) weak () ∧
    ¬ easier (asks (fun _ : Unit => heavy)) (opposes circuit) weak strong := by
  refine ⟨complete,strict.2.2.2.2.1 true complete,?_⟩
  rintro ⟨_,_,_,no⟩
  exact no complete

theorem shared :
    Capacity (force circuit 4 3 true) 1 ∧ Capacity (force circuit 4 2 true) 2 ∧
    ¬ easier (asks menu) (opposes circuit) (circuit.wants (plan 3 3) 4 3 true)
      (circuit.wants (plan 3 3) 4 2 true) := by
  refine ⟨count3,count2,?_⟩
  rintro ⟨_,e,stop,no⟩
  apply no
  intro z hit
  exact stop z ((one _ _ _).mpr (((two _ _ _).mp hit).elim id id))

end Ethica.Proofs.IV.EasierChecksTests
