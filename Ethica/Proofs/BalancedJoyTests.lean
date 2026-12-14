import Ethica.Proofs.BalancedJoy
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.IV.BalancedJoyTests

open I II III III.PowerVariation III.HelpfulImageTests II.BodilyDispositions
open III.StrengthOfDesireTests (cap3 more32)
open PreservingForm WiderCapacity BalancedJoy

def rates (lo hi : Nat) : Rhythm Bool :=
  ⟨fun j => (if j then hi else lo) + 1,fun _ => Nat.zero_lt_succ _⟩

def a := rates 0 1
def b := rates 1 3
def c := rates 1 2

def supply : Offers Nat Bool :=
  ⟨fun e => e = 4 ∨ e = 5 ∨ e = 6,fun e _ => if e = 6 then 2 else 1,fun _ _ _ => True⟩

def question (y : Nat) (w : HelpfulImageTests.World) := frame.holds w y

theorem up : rise a b := ⟨2,1,by decide,by decide,by intro j; cases j <;> decide⟩

private theorem checked {s : Offers Nat Bool} {u v : Rhythm Bool} {n : Nat}
    (scope : ∀ e, s.offered e → e = 3 ∨ e = 4 ∨ e = 7 ∨ panel e)
    (test : ∀ e, e = 3 ∨ e = 4 ∨ e = 7 ∨ panel e →
      (live (true,stage n) e ↔ available s u v e)) : matchesAt s u v (day n) := by
  intro e
  constructor
  · rintro ⟨_,_,key,yes⟩
    exact (test e key).mp yes
  intro yes
  have key := scope e yes.1
  exact ⟨(),rfl,key,(test e key).mpr yes⟩

private theorem sets : matchesAt supply a a (day 3) ∧ matchesAt supply a b (day 2) ∧
    matchesAt supply b b (day 2) ∧ matchesAt supply b a (day 3) := by
  refine ⟨checked ?_ ?_,checked ?_ ?_,checked ?_ ?_,checked ?_ ?_⟩
  all_goals first
    | (rintro e (rfl|rfl|rfl); all_goals unfold panel; omega)
    | (rintro e (rfl|rfl|rfl|rfl|rfl); all_goals
        simp [stage,pattern,live,available,supply,works,balanced,a,b,rates,Bool.forall_bool])

theorem lift :
    moreWays (thinking (day 3) account panel) (thinking (day 2) account panel) ∧
    Ratio a b ∧ (∀ j, a.runs j < b.runs j) ∧ ¬ excess supply a a b ∧
    (∀ u, rise b u → ¬ excess supply a b u) ∧
    increase (day 3) (day 2) 1 question ∧ ¬ increase (day 2) (day 3) 1 question := by
  have joy := (onset supply ground need (power 3) (power 2) sets.1 sets.2.1 up cap3).mpr
    ⟨6,.inr rfl,(sets.2.1 6).mp ⟨(),rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩,
      fun on => Nat.not_succ_le_self 1 (on.2.1 false)⟩
  exact ⟨joy,p42 supply ground need (power 3) (power 2) sets.1 sets.2.1 up joy⟩

theorem inheritedIdeas :
    (day 3).bodily o.subject = (DirectValue.common (day 3) (day 2)).bodily o.subject := by
  apply (formIff supply ground (power 3) (power 2) sets.1 sets.2.1
    (fun j => Nat.le_of_lt ((scaled up).2 j)) ?_).mp (scaled up).1
  rintro side ⟨j,yes⟩ ⟨k,no⟩
  exact ⟨5,j,k,⟨(),rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩,trivial,
    fun eq => no (eq.mp yes)⟩

theorem lowered : increase (day 3) (day 2) 1 question ∧ ¬ increase (day 2) (day 3) 1 question :=
  melancholy supply ground need (power 2) (power 3) sets.2.2.1 sets.2.2.2
    (fun j => Nat.le_of_lt ((scaled up).2 j)) more32

/-- Unlimited further increases are harmless but yield no fresh gain here.
The supply of opportunities was already exhausted. -/
theorem saturated (n : Nat) :
    ∃ u, rise b u ∧ (∀ j, n < u.runs j) ∧ available supply a u = available supply a b := by
  let u : Rhythm Bool := ⟨fun j => b.runs j * (n+2),fun j =>
    Nat.mul_pos (b.moving j) (by omega)⟩
  have more : rise b u := ⟨n+2,1,by decide,by omega,fun j => (Nat.mul_one _).symm⟩
  refine ⟨u,more,?_,?_⟩
  · intro j
    change n < b.runs j * (n+2)
    exact Nat.lt_of_lt_of_le (by omega : n < n+2)
      (Nat.le_mul_of_pos_left _ (b.moving j))
  ext e
  constructor
  · intro hit
    refine ⟨hit.1,?_,fun j k _ => (scaled up).1 j k⟩
    intro j
    cases j <;> simp [supply,b,rates] <;> split <;> decide
  intro hit
  exact Classical.byContradiction fun none => noExcess supply more ⟨e,hit,none⟩

/-- Exercise 4 alone requires the timing relation between the two parts. -/
def alternative : Offers Nat Bool :=
  ⟨fun e => e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6,
    fun e _ => if e = 3 ∨ e = 6 then 2 else 1,fun e _ _ => e = 4⟩

private theorem other :
    matchesAt alternative a a (day 3) ∧ matchesAt alternative a c (day 1) := by
  refine ⟨checked ?_ ?_,checked ?_ ?_⟩
  all_goals first
    | (rintro e (rfl|rfl|rfl|rfl); all_goals unfold panel; omega)
    | (rintro e (rfl|rfl|rfl|rfl|rfl); all_goals
        simp [stage,pattern,live,available,alternative,works,balanced,a,c,rates,Bool.forall_bool])

/-- Each part rises by one. The increase on the tested panel is real,
yet the lost coordination lets two previously distinct histories coincide. -/
theorem sameAddition :
    (∀ j, c.runs j = a.runs j + 1) ∧ ¬ Ratio a c ∧
    moreWays (thinking (day 3) account panel) (thinking (day 1) account panel) ∧
    excess alternative a a c ∧ ¬ increase (day 3) (day 1) o.subject question := by
  have plus : ∀ j, c.runs j = a.runs j + 1 := by intro j; cases j <;> rfl
  have off : ¬ Ratio a c := fun eq => (by decide : a.runs false ≠ a.runs true)
    ((added (by decide) plus).mp eq false true)
  have hit : repertoire (day 3).event o.subject 4 :=
    ⟨(),rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
  refine ⟨plus,off,?_,⟨4,(other.1 4).mp hit,fun ok =>
    off (fun j k => ok.2.2 j k rfl)⟩,fun more => ?_⟩
  · obtain ⟨n,gain,less⟩ := original
    rw [sameBody] at less
    exact ⟨n,(thresholds ground need (power 1) n).mp gain,
      fun full => less ((thresholds ground need (power 3) n).mpr full)⟩
  have same : DirectValue.agree (day 1) question (d.date 3) (d.date 0) := by
    intro y seen
    obtain ⟨e,⟨_,_,rfl|rfl|rfl|rfl|rfl,on⟩,rfl⟩ := ((day 1).imageIff ground (power 1).reg y).mp seen
    all_goals simp_all [question,d,ideas,frame,stage,live,pattern]
  have old := (DirectValue.wholeIff question (d.date 0)).mp more |>.1 _ _ same
  have eq : pattern .idle = pattern .base := old 14
    (((day 3).imageIff ground (power 3).reg 14).mpr ⟨4,hit,rfl⟩)
  exact (by unfold pattern; decide : ¬ pattern .base) (eq.mp (.inr (.inl rfl)))

end Ethica.Proofs.IV.BalancedJoyTests
