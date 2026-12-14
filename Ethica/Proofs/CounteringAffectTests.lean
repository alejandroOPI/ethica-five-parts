import Ethica.Proofs.CounteringAffect
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.IV.CounteringAffectTests

open I II III PartIII PowerVariation StrengthOfDesire StrengthOfDesire.Circuit
open HelpfulImageTests StrengthOfDesireTests HinderingImage KindsOfAffect
open PassionStrength CounteringAffect

def basis : Concepts frame circuit.p.express Nat where
  name := id
  conceive a u := u (.inl a)
  form x u := u (.inl (ideas.aspect x))

theorem passage : Passage basis := by
  refine formerPassage basis ?_ (fun _ _ _ _ _ => rfl) (fun _ _ eq => eq)
  rintro x a _ (rfl : ideas.aspect x = a) _ formed
  exact formed

def roles : ExplanationBy basis where
  via role x := role = .inl (ideas.aspect x)
  coverage _ _ _ _ _ := ⟨_,rfl⟩
  a4 := by rintro _ _ rfl _ formed; exact formed

/-- Affection 7 takes up the available unit. To produce 5 the
body itself needs that unit. To produce 6 either partner needs it.
The subject's contribution to 6 can remain active. -/
def budget (e : Nat) (check : panel e) : Resource account 1 e where
  limit _ := 1
  load z := if z = 7 then 1 else 0
  cost y := if e = 5 ∨ y = 3 ∨ y = 4 then 1 else 0
  joint := by
    intro w z y on work
    by_cases hit : z = 7
    · subst z
      have fatigue : w.2 = Scene.fatigue := on.2
      rcases check with rfl|rfl
      · simp [account,acts,fatigue] at work
      · have low : ¬ (y = 3 ∨ y = 4) := by
          rintro (rfl|rfl) <;> simp [account,acts,live,fatigue] at work
        simp [low]
    rw [ite_eq_right hit]
    split <;> decide

theorem pressure (e : Nat) (check : panel e) : crowds account 1 7 e := by
  refine ⟨budget e check,?_⟩
  intro req law
  rcases check with rfl|rfl
  · exact ⟨1,need 5 (.inl rfl) req law,fun _ => (by decide : (1 : Nat) < 1 + 1)⟩
  change Rule 6 req at law
  cases law with
  | general _ _ _ bad => exact (bad rfl).elim
  | old => exact ⟨3,.inr rfl,fun _ => (by decide : (1 : Nat) < 1 + 1)⟩
  | fresh => exact ⟨4,.inr rfl,fun _ => (by decide : (1 : Nat) < 1 + 1)⟩

private theorem arrival : d.event 4 1 7 := ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩

private theorem single (e : Nat) : force circuit 3 2 true e ↔ e = 6 := by
  rw [readings circuit (good 3 (by decide)) (good 2 (by decide))]
  simp [RecalledAffect.shift,new,at2,at3]
  omega

private theorem rising (e : Nat) : force circuit 4 2 true e ↔ body d account panel 2 e := by
  rw [readings circuit (good 4 (by decide)) (good 2 (by decide))]
  exact and_iff_left (at4 e)

private theorem two : Capacity (force circuit 4 2 true) 2 := by
  rw [show force circuit 4 2 true = body d account panel 2 from funext fun e => propext (rising e)]
  exact cap2

/-- A strict defeat. Exercise 5 was available even before the
gain of 6. Both now fail under the load of 7. -/
theorem beyond :
    (∀ role, roles.via role 7 ↔ role = .inl ideas.extension) ∧
    ¬ d.event 2 1 7 ∧ (d.during 4).sees (ideas.idea 7) ∧
    checked circuit 3 2 4 true ∧
    ¬ Compatible (CounteringAffect.exercises account 1) 7 6 ∧
    circuit.calls 2 4 false 6 ∧ thoughts d account panel 2 4 false 6 ∧
    moreWays (force circuit 3 2 true) (force circuit 2 4 false) ∧
    moreWays (thoughts d account panel 3 2 true) (thoughts d account panel 2 4 false) := by
  have six := (single 6).mpr rfl
  obtain ⟨via,absent,seen,ends,answer,greater⟩ := IV.counteringAffect circuit
    (good 3 (by decide)) (good 2 (by decide)) (good 4 (by decide))
    ⟨6,six⟩ (CapacityTests.single 6 six (fun e => (single e).mp))
    (z := 7) arrival (fun sub => (by decide : (7 : Nat) ≠ 0) (only sub))
    rfl basis passage roles (fun e hit => pressure e hit.1)
    ⟨5,(at3 5).mpr rfl,(at2 5).mpr (.inl rfl),pressure 5 (.inl rfl)⟩
  obtain ⟨apart,call,thought⟩ := answer _ six
  exact ⟨via,absent,seen,ends,apart,call,thought,greater⟩

/-- The very same bodily opposition, now measured from a
reference without exercise 5. The families coincide exactly. -/
theorem tie :
    checked circuit 4 2 4 true ∧
    (∀ e, force circuit 4 2 true e → ¬ Compatible (CounteringAffect.exercises account 1) 7 e) ∧
    (d.during 4).sees (ideas.idea 7) ∧
    Capacity (force circuit 4 2 true) 2 ∧
    force circuit 4 2 true = force circuit 2 4 false ∧
    ¬ moreWays (force circuit 4 2 true) (force circuit 2 4 false) := by
  have mid := good 2 (by decide)
  have endTrial := good 4 (by decide)
  have stop : checked circuit 4 2 4 true := by
    intro e yes
    exact (contrary circuit endTrial mid endTrial yes).1.mpr
      (displacement circuit mid endTrial (z := 7) arrival ((rising e).mp yes)
        (pressure e yes.1)).2.2.2.1
  have eq : force circuit 4 2 true = force circuit 2 4 false := by
    apply (exactReturn circuit endTrial mid endTrial stop).mpr
    rintro ⟨e,bad,_⟩
    rw [readings circuit endTrial endTrial] at bad
    exact bad.2 bad.1
  refine ⟨stop,fun e yes => (excludes (pressure e yes.1)).2,beyond.2.2.1,two,eq,?_⟩
  rw [eq]
  exact fun ⟨_,yes,no⟩ => no yes

/-- On the weaker reading of restraint, one of two gains is
checked by a movement of smaller force. No stronger opposing
occasion can be inferred from partial reduction. -/
theorem partialCheck :
    force circuit 4 2 true 6 ∧ ¬ force circuit 4 3 true 6 ∧
    force circuit 4 3 true 5 ∧ force circuit 2 3 false 6 ∧
    moreWays (force circuit 2 3 false) (force circuit 4 2 true) ∧
    ¬ checked circuit 4 2 3 true := by
  have atThree (e) : force circuit 4 3 true e ↔ e = 5 := by
    rw [readings circuit (good 4 (by decide)) (good 3 (by decide))]
    exact (and_iff_left (at4 e)).trans (at3 e)
  have old := (rising 6).mpr ((at2 6).mpr (.inr rfl))
  have off := mt (atThree 6).mp (by decide)
  have kept := (atThree 5).mpr rfl
  have loss := (contrary circuit (good 4 (by decide)) (good 2 (by decide))
    (good 3 (by decide)) old).1.mp off
  have one : Capacity (force circuit 2 3 false) 1 := by
    refine CapacityTests.single 6 loss fun e hit => (single e).mp ?_
    rw [readings circuit (good 3 (by decide)) (good 2 (by decide))]
    rwa [readings circuit (good 2 (by decide)) (good 3 (by decide))] at hit
  exact ⟨old,off,kept,loss,⟨2,two.1,fun hit => (by decide : ¬ 2 ≤ 1) (one.2 2 hit)⟩,
    fun all => all 5 ((rising _).mpr ((at2 5).mpr (.inl rfl))) kept⟩

/-- Withdrawing just 6 requires no new token in the bodily
record at all. The exercise got weaker without being replaced
by a fresh, positive affection in this sense. -/
theorem withdrawal :
    (∀ z, d.event 3 1 z → d.event 2 1 z) ∧
    force circuit 2 3 false 6 ∧ ¬ force circuit 4 3 true 6 := by
  refine ⟨?_,partialCheck.2.2.2.1,partialCheck.2.1⟩
  rintro _ ⟨_,key,liveNow⟩
  refine ⟨rfl,key,?_⟩
  rcases key with rfl|rfl|rfl|rfl|rfl <;>
    simp [live,stage,pattern] at liveNow ⊢

/-- Abstract directions and positive numerical forces. Even
allowing only opponents of at least the previous force to check
a direction, IV.Ax does not turn every such inequality strict. -/
def scale : PowerOrder (Bool × Nat) :=
  ⟨fun x y => x.2 < y.2,fun _ => Nat.lt_irrefl _,Nat.lt_trans⟩

def canCheck (x y : Bool × Nat) := x.1 ≠ y.1 ∧ y.2 ≤ x.2

theorem axiomLimit :
    Destructive scale (fun x => 0 < x.2) canCheck ∧
    Capacity (force circuit 4 2 true) 2 ∧ Capacity (force circuit 2 4 false) 2 ∧
    canCheck (false,2) (true,2) ∧ ¬ scale.less (true,2) (false,2) := by
  refine ⟨?_,tie.2.2.2.1,tie.2.2.2.2.1 ▸ two,⟨by decide,Nat.le_refl _⟩,Nat.lt_irrefl _⟩
  rintro ⟨b,n⟩ _
  exact ⟨(!b,n+1),Nat.zero_lt_succ _,Nat.lt_succ_self _,by cases b <;> simp,Nat.le_succ _⟩

end Ethica.Proofs.IV.CounteringAffectTests
