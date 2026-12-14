import Ethica.Proofs.SharedTransition
import Ethica.Proofs.PreservingLoveTests
import Ethica.Proofs.PowerVariationTests

namespace Ethica.Proofs.III.SharedTransitionTests

open SharedTransition PreservingLoveTests

/-- Keep the particular new exercise of III.19. The lover's
thought 16 is produced through the idea 14 on trial 2.
The contrary report on trial 4 prevents the exercise. -/
def channel : Channel Nat where
  yes := mind 2
  no := mind 4
  token := 16
  active := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,change,_⟩ := twoReports
    exact change

open II Imagery PowerVariation ImaginedAffection HelpfulImageTests HinderingImageTests

def image (s : Nat) := presents d 1 (signature ideas) against 1 3 s 2

theorem yes : image 2 := twoReports.2.2.1

theorem no : ¬ image 4 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,missing,_⟩ := twoReports
  exact missing

theorem change : new (mind 4) (mind 2) 16 := channel.active

def read (n k : Nat) := if k ≤ n then 2 else 4

theorem graded {Y : Type} {obj : Y → Prop} {n} (tests : List Nat)
    (cap : Capacity obj n) : Graded image 2 4 tests obj (read n) := by
  constructor
  · intro k _
    unfold read
    split <;> simp
  intro k _
  rw [fitsIffCount cap]
  by_cases hit : k ≤ n
  · simp [read,hit,yes]
  simp [read,hit,no]

/-- The pictured body can perform the first n of a sequence
of tasks. The number is witnessed by enumeration. -/
def options (n x : Nat) := x < n

theorem size (n : Nat) : Capacity (options n) n := by
  apply (listCapacity _ _).mp
  exact ⟨Fin.val,fun _ _ eq => Fin.ext eq,
    fun x => ⟨fun yes => ⟨⟨x,yes⟩,rfl⟩,fun ⟨j,eq⟩ => eq ▸ j.isLt⟩⟩

noncomputable def score (tests : List Nat) (n : Nat) :=
  exercised mind 16 tests (read n)

theorem value (tests : List Nat) (n : Nat) :
    score tests n = slots 0 1 n tests :=
  counted yes no change (size n) (graded tests (size n))

theorem comparisons (tests : List Nat) (bound : Nat) :
    Comparisons (score tests) tests bound :=
  compareReports yes no change (fun k _ => size k) (fun k _ => graded tests (size k))

theorem even :
    Tracks (score [1,2,3]) 3 ∧
    score [1,2,3] 1 - score [1,2,3] 0 < score [1,2,3] 3 - score [1,2,3] 1 ∧
    score [1,2,3] 3 - score [1,2,3] 2 < score [1,2,3] 3 - score [1,2,3] 1 := by
  have all : Tracks (score [1,2,3]) 3 := by
    apply (comparisons _ _).2.2.mpr
    refine ⟨1,by decide,?_⟩
    intro n le
    have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> decide
  exact ⟨all,(all 0 1 1 3 (by decide) (by decide) (by decide) (by decide)).mpr (by decide),
    (all 2 3 1 3 (by decide) (by decide) (by decide) (by decide)).mpr (by decide)⟩

def uneven := [1,1,1,2,3]

/-- Test every level, repeating just the first question. Every
gain and loss in this range is detected. As measured by thought
16, gaining one from zero now outweighs gaining two from one. -/
theorem reversal :
    (∀ a b : Nat, a < b → b ≤ 3 → score uneven a < score uneven b) ∧
    1 - 0 < 3 - 1 ∧ score uneven 3 - score uneven 1 < score uneven 1 - score uneven 0 ∧
    ¬ Tracks (score uneven) 3 := by
  have wrong : score uneven 3 - score uneven 1 < score uneven 1 - score uneven 0 := by
    simp only [value]
    decide
  refine ⟨?_,by decide,wrong,?_⟩
  · intro a b lt le
    apply ((comparisons uneven 3).1 a b (by omega) le).mpr
    refine ⟨b,?_,lt,Nat.le_refl _⟩
    simp [uneven]
    omega
  intro all
  exact (by decide : ¬ (3 - 1 < 1 - 0))
    ((all 1 3 0 1 (by decide) (by decide) (by decide) (by decide)).mp wrong)

/-- An untested distinction and a failure of the response itself
are different obstructions. The idle trial preserves the image
and the effort but cannot stand in for the affirmative trial. -/
theorem omissions :
    score [1] 1 = score [1] 2 ∧
    image 3 ∧ work 3 ∧ ¬ mind 3 16 ∧
    exercised mind 16 [1] (fun _ => 3) = score [1] 0 := by
  obtain ⟨_,shown,effort,_,same,_⟩ := PreservingLoveTests.idle
  have missing : ¬ mind 3 16 := by
    obtain ⟨_,_,_,_,_,_,added,_⟩ := twoReports
    rw [← same]
    exact added.2
  refine ⟨by rw [value,value]; decide,shown,effort,missing,?_⟩
  rw [value]
  simp [exercised,amount,missing,slots]


open I AwareEffort PursuingImages SupportForImagesTests

/-- The full chain from the original beneficial contact through
the effort to sustain the image and actual contribution of 14,
to both comparisons measured by exercise of thought 16. -/
theorem integrated :
    loves ∧ work 2 ∧ toward scope history rule send 11 14 (d.date 2) ∧
    decisive account (d.date 2) (d.date 4) 14 16 ∧
    ∀ tests bound, Comparisons (score tests) tests bound := by
  obtain ⟨_,_,stop,_⟩ := RecallReliefTests.fulfilled
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨effort,a,z,_,act,origin,directed,withdrawn,up,_,_,_,all⟩ :=
    III.p21 ground op reg originalLove need (power 0) (power 1)
      (by decide : 1 ≤ 2) common
      ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩ PreservingLoveTests.clear
      useAgain (power _) (by
        intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated _ (by decide)) display (HelpfulImageTests.dated _) SupportForImagesTests.laws
      within joint minimal stop (fun a added => shortage a added.1.1) (by
        intro a added z ev origin
        rw [newOnly a added,carrierOnly 2 (by decide) z ev origin]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)
  have eq := carrierOnly 2 (by decide) z act.event origin
  subst z
  have eq : a = 6 := by
    obtain ⟨b,check,same⟩ := up.1.1
    have id : b = a := by simpa only [ideas.faithful] using congrArg ideas.object same
    subst b
    rcases check with rfl|ok
    · exact (up.2 ((correspondence ground need (power 0) _).mpr
        ⟨5,(actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩,rfl⟩)).elim
    exact ok
  subst a
  exact ⟨originalLove,effort,directed,withdrawn,fun tests bound =>
    all Nat tests bound options read (fun k _ => size k) (fun k _ => graded tests (size k))⟩

/- Use the body of III.11 as the picture. Its powers are measured
on its own trials and those of the lover on a different frame.
The claim about what the lover pictures is the choice of reports. -/
namespace Pictured
open PowerVariationTests

abbrev body (b : Bool) := bodily (PowerVariationTests.day b) (PowerVariationTests.account .both) test
abbrev thoughts (b : Bool) := thinking (PowerVariationTests.day b) (PowerVariationTests.account .both) test

theorem one : Capacity (body false) 1 := by
  apply (listCapacity _ _).mp
  refine ⟨fun _ => 9,fun _ _ _ => Subsingleton.elim _ _,fun x => ?_⟩
  exact (first .both x).trans ⟨fun eq => ⟨0,eq.symm⟩,fun ⟨_,eq⟩ => eq.symm⟩

theorem two : Capacity (body true) 2 := by
  apply (listCapacity _ _).mp
  refine ⟨fun j => if j.val = 0 then 2 else 9,?_,fun x => ?_⟩
  · intro j k eq
    apply Fin.ext
    dsimp only at eq
    split at eq <;> split at eq <;> omega
  refine (second .both x).trans ⟨?_,?_⟩
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  rintro ⟨j,rfl⟩
  dsimp only
  split <;> simp [PowerVariationTests.test]

theorem report (tests : List Nat) :
    score tests 1 < score tests 2 ↔
      ∃ k ∈ tests, ¬ Fits (thoughts false) k ∧ Fits (thoughts true) k :=
  detects yes no change PowerVariationTests.ground (PowerVariationTests.need .both)
    (PowerVariationTests.power false .both rfl) (PowerVariationTests.power true .both rfl)
    one two (graded tests one) (graded tests two)

end Pictured
end Ethica.Proofs.III.SharedTransitionTests
