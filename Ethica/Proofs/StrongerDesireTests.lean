import Ethica.Proofs.StrongerDesire
import Ethica.Proofs.PassionStrengthTests

namespace Ethica.Proofs.IV.StrongerDesireTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests III.StrengthOfDesireTests
open III.PowerVariation III.ActualEssence PassionStrength ConsciousValue StrongerDesire

abbrev ok := StrengthOfDesireTests.good

/-- In both forecasts seek the guide's contribution. The
forecast need not correctly predict a successful repair. -/
def guide : circuit.Means where
  move _ := 4
  plan :=
    { operations := (· = 4)
      key := id
      background := fun _ _ => False
      rule := fun _ req => req = (· = 4) }

theorem helps (e) : circuit.useful guide e := by
  refine ⟨rfl,⟨_,rfl,fun _ mem diff => (diff mem).elim⟩,?_⟩
  rintro _ rfl _
  rfl

/-- Test 0 requires only the actual request. Test 1 also
requires exercise 6 unless a second route bypasses it. -/
def tasks (spare : Bool) (u j : Nat) (req : Nat → Prop) :=
  u = 4 ∧ ((j = 0 ∧ req = fun _ => False) ∨
    j = 1 ∧ (req = (· = 6) ∨ spare = true ∧ req = fun _ => False))

abbrev trials (spare : Bool) (n : Nat) (b : Bool) :=
  reaches circuit guide (tasks spare) 3 n b 4

theorem up : new (body d account panel 3) (body d account panel 2) 6 :=
  ⟨(at2 _).mpr (.inr rfl),mt (at3 6).mp (by decide)⟩

theorem down : new (body d account panel 4) (body d account panel 3) 5 :=
  ⟨(at3 _).mpr rfl,at4 _⟩

theorem asks : circuit.wants guide 3 2 true 4 ∧ circuit.wants guide 3 4 false 4 :=
  ⟨(circuit.wantsIff guide (ok 3 (by decide)) (ok 2 (by decide)) _).mpr
      ⟨6,up,helps _,rfl⟩,
    (circuit.wantsIff guide (ok 3 (by decide)) (ok 4 (by decide)) _).mpr
      ⟨5,down,helps _,rfl⟩⟩

theorem equalSpans :
    Capacity (force circuit 3 2 true) 1 ∧ Capacity (force circuit 3 4 false) 1 ∧
    circuit.wants guide 3 2 true = circuit.wants guide 3 4 false := by
  rw [readings circuit (ok 3 (by decide)) (ok 2 (by decide)),
    readings circuit (ok 3 (by decide)) (ok 4 (by decide))]
  refine ⟨CapacityTests.single 6 up ?_,CapacityTests.single 5 down ?_,?_⟩
  · intro e hit
    exact ((at2 e).mp hit.1).resolve_left (mt (at3 e).mpr hit.2)
  · intro e hit
    exact (at3 e).mp hit.1
  funext u
  apply propext
  exact ⟨fun ⟨_,_,eq,_⟩ => (show 4 = u from eq) ▸ asks.2,
    fun ⟨_,_,eq,_⟩ => (show 4 = u from eq) ▸ asks.1⟩

theorem plain (spare n) : ready circuit (tasks spare) n 4 0 :=
  ⟨_,⟨rfl,.inl ⟨rfl,rfl⟩⟩,fun _ no => no.elim⟩

theorem hard (spare) : ready circuit (tasks spare) 2 4 1 := by
  refine ⟨_,⟨rfl,.inr ⟨rfl,.inl rfl⟩⟩,?_⟩
  rw [affirmative circuit (ok 2 (by decide)) rfl]
  rintro _ rfl
  exact up.1

theorem onlySix (n : Nat) (off : ¬ body d account panel n 6) :
    fails (tasks false) d account panel n 4 1 := by
  rintro req ⟨_,⟨eq,_⟩|⟨_,rfl|⟨eq,_⟩⟩⟩
  · contradiction
  · exact ⟨6,rfl,off⟩
  contradiction

theorem limited : Capacity (ready circuit (tasks false) 4 4) 1 := by
  refine CapacityTests.single 0 (plain false 4) ?_
  rintro j ⟨req,law,works⟩
  exact law.2.elim And.left fun same => False.elim
    ((missing circuit (tasks false) (ok 4 (by decide)) 1).mpr
      (onlySix 4 (at4 6)) ⟨req,same.1 ▸ law,works⟩)

theorem full : Capacity (trials false 2 true) 2 := by
  have eq : trials false 2 true = (fun j => j = 0 ∨ j = 1) := by
    funext j
    apply propext
    refine ⟨fun ⟨_,_,law,_⟩ => law.2.imp And.left And.left,?_⟩
    rintro (rfl|rfl)
    · exact ⟨asks.1,plain _ _⟩
    exact ⟨asks.1,hard _⟩
  rw [eq]
  exact GiftTests.twoItems (by decide)

/-- Both demands are genuine and can answer the ordinary test.
Challenge 1 is met only with an additional joint exercise. -/
theorem strict :
    moreWays (mind d account panel 3) (mind d account panel 2) ∧
    moreWays (mind d account panel 4) (mind d account panel 3) ∧
    Capacity (trials false 4 false) 1 ∧ Capacity (trials false 2 true) 2 ∧
    moreWays (trials false 4 false) (trials false 2 true) ∧
    PassionStrength.joint d account 2 3 6 := by
  obtain ⟨joy,pain,_,wish,_,test⟩ := p18 circuit guide (tasks false)
    (ok 3 (by decide)) (ok 2 (by decide)) (ok 4 (by decide))
    up down (helps _) (helps _) rfl rfl grow32 grow43 cap3 cap4 limited
  refine ⟨joy,pain,?_,full,test.mpr ⟨1,hard _,onlySix _ (at4 6)⟩,?_⟩
  · have eq : trials false 4 false = ready circuit (tasks false) 4 4 :=
      funext fun _ => propext (and_iff_right wish)
    exact eq.symm ▸ limited
  have assist := assistance circuit (tasks false) (ok 3 (by decide)) (ok 2 (by decide))
    PassionStrengthTests.Two.matched.symm (onlySix 3 up.2)
  have work : ∀ e, e = 6 → available circuit (d.date 2) e := by
    rw [affirmative circuit (ok 2 (by decide)) rfl]
    rintro _ rfl
    exact up.1
  obtain ⟨_,rfl,_,joint⟩ := assist (· = 6) ⟨rfl,.inr ⟨rfl,.inl rfl⟩⟩ work
  exact joint

/-- The same extra route is offered on both sides. All of the
original joy, sadness and gain in joint power remain. -/
theorem bypass :
    trials true 4 false = trials true 2 true ∧
    Capacity (trials true 4 false) 2 ∧
    ¬ moreWays (trials true 4 false) (trials true 2 true) := by
  have all (n b) (ask : circuit.wants guide 3 n b 4) :
      trials true n b = (fun j => j = 0 ∨ j = 1) := by
    funext j
    apply propext
    refine ⟨fun ⟨_,_,law,_⟩ => law.2.imp And.left And.left,?_⟩
    rintro (rfl|rfl)
    · exact ⟨ask,plain _ _⟩
    exact ⟨ask,_,⟨rfl,.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩,fun _ no => no.elim⟩
  rw [all _ _ asks.1,all _ _ asks.2]
  exact ⟨rfl,GiftTests.twoItems (by decide),fun ⟨_,yes,no⟩ => no yes⟩

/-- Repair still involves a changed contribution from 14. An
actual negative response does not imply a self-contained cause. -/
theorem repair :
    striving circuit.q circuit.t circuit.m circuit.out 11 (d.date 4) 14 false False ∧
    circuit.m.uses (14,false) (11,false) ∧
    OriginOfAction.value circuit.t circuit.m 14 false (d.date 3) ≠
    OriginOfAction.value circuit.t circuit.m 14 false (d.date 4) := by
  have ask := (circuit.callsIff (ok 3 (by decide)) (ok 4 (by decide))
    (.inl rfl) (b := false)).mpr down
  obtain ⟨z,j,used,changed⟩ := repairInput circuit ask
  have who : z = 14 := used.2.1
  have which : j = false := used.2.2
  subst z j
  refine ⟨?_,used,changed⟩
  have yes := (ask.2 _ rfl).2
  rw [Bool.false_eq_true] at yes
  exact yes

end Ethica.Proofs.IV.StrongerDesireTests
