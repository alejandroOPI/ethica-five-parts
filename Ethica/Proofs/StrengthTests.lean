import Ethica.Proofs.Agency
import Ethica.Proofs.StrivingTests
import Ethica.Proofs.OutlookLimits

namespace Ethica.Proofs.III.StrengthTests

open I I.Witness StrivingTests OutlookTests EndeavourTests Recruitment

noncomputable section

/-- The same observer has n possible modifications at condition n.
Mental power is n+4, physical power is 2n. -/
def trial (base : Nat) : Scene Nat := { good with
  a := {
    toMeasures := expanding
    neutral := base
    effort := fun x => base ≤ x
    baseline := Nat.le_refl _
    prefers := by
      intro x y h up
      change x+4 < y+4 at up
      omega }
  sameBody := fun _ => rfl
  option := fun b => if b then base+1 else base
  different := Nat.succ_ne_self _ }

/-- Even and odd partners distinguish retention and recovery.
The assignment of levels to partners can repeat. -/
def partner (b : Bool) (i : Nat) := if b then 2*i else 2*i+1

def program (base : Nat) (assign : Nat → Nat) : Recruitment (trial base) Claim where
  State := Nat
  History := Bool
  Rule := Nat
  Nature := Nat
  world := contest
  life := living
  order := order
  dynamics := play
  setting b i := some (partner b (assign i))
  serves b a := ∃ i, a.2 = some (partner b i)

theorem responsive (base : Nat) (b : Bool) (x : Nat) : (program base id).separate b x := by
  refine ⟨fun i _ => ⟨i,rfl⟩,fun i j _ _ eq => ?_⟩
  have same : partner b i = partner b j := Option.some.inj (congrArg Prod.snd eq)
  cases b <;> simp [partner] at same <;> omega

/-- More bodily losses with the same useful response to every one.
Both are attributed to the same external cause. -/
theorem sharedAct :
    let c := trial 6
    let r := program 6 (fun _ => 1)
    (c.attitude 5).hate c.object () ∧ (c.attitude 4).hate c.object () ∧
    c.magnitude false 5 < c.magnitude false 4 ∧
    Capacity (r.engaged false 5) 1 ∧ Capacity (r.engaged false 4) 1 := by
  intro c r
  have ext : c.object ≠ c.viewer.body := by change (3 : Nat) ≠ 1; decide
  have hate := (c.attitudeIff 5 ext).2.mpr (by change 10 < 12; decide)
  have more : c.magnitude false 5 < c.magnitude false 4 := by change 1 < 2; decide
  have fix : ∀ i, c.affected false 5 i ↔ i = 6 := by
    intro i
    rw [c.affectedIff]
    change (5 < i ∧ i ≤ 6) ↔ i = 6
    omega
  have small : Capacity (r.engaged false 5) 1 := by
    apply (listCapacity _ _).mp
    refine ⟨fun _ => r.move false 6,fun {i j} _ => Fin.ext (by omega),fun a => ?_⟩
    rw [r.engagedIff laws false 5 hate.1 (fun _ => Or.inl rfl)]
    constructor
    · rintro ⟨_,i,hit,eq⟩
      rw [(fix i).mp hit] at eq
      exact ⟨0,eq⟩
    · rintro ⟨_,rfl⟩
      exact ⟨⟨1,rfl⟩,6,(fix 6).mpr rfl,rfl⟩
  obtain ⟨n,large⟩ := r.finite laws false 4
  have result := r.attachment laws false 5 4 ext hate more (fun _ => Or.inl rfl) small large
  have weak := (recruitmentCount r laws false 5 4 hate.1 more (fun _ => Or.inl rfl) small large).1
  have stop : ¬ 1 < n := by
    intro lt
    obtain ⟨i,_,_,_,different⟩ := result.2.mp lt
    exact different 6 ((fix 6).mpr rfl) rfl
  have eq : n = 1 := by omega
  exact ⟨hate,result.1,more,small,eq ▸ large⟩

/-- Arbitrarily large paired changes in a single, fixed scale. -/
theorem paired (n : Nat) (pos : 0 < n) :
    let c := trial n
    let r := program n id
    (c.attitude (n+n)).love c.object () ∧ (c.attitude 0).hate c.object () ∧
    Capacity (r.engaged true (n+n)) n ∧ Capacity (r.engaged false 0) n ∧
    work c false n < work c true n := by
  intro c r
  have ext : c.object ≠ c.viewer.body := by change (3 : Nat) ≠ 1; decide
  have gain : c.a.body c.a.neutral < c.a.body (n+n) := by change 2*n < 2*(n+n); omega
  have loss : c.a.body 0 < c.a.body c.a.neutral := by change 0 < 2*n; omega
  have up : span c true (n+n) = n := by change n+n-n = n; omega
  have down : span c false 0 = n := by change n-0 = n; omega
  have result := IV.pairedSteps r laws _ _ gain loss (Or.inl rfl) (up.trans down.symm)
    (responsive _ _ _) (responsive _ _ _)
  rw [up,down] at result
  exact ⟨(c.attitudeIff _ ext).1.mpr gain,(c.attitudeIff _ ext).2.mpr loss,result⟩

theorem reversal :
    let c := trial 6
    let r := program 6 id
    Capacity (r.engaged false 1) 5 ∧ Capacity (r.engaged false 0) 6 ∧
    work c false 5 = 35 ∧ work c false 6 = 39 ∧ work c false 5 < work c false 6 ∧
    IV.finalForce (c.a.mind 6) 5 > IV.finalForce (c.a.mind 6) 6 ∧
    IV.finalForce (c.a.mind 6) 4 = IV.finalForce (c.a.mind 6) 6 := by
  intro c r
  have result := r.weightedGrowth laws false 1 0 (by change 0 < 5; decide)
    (by change 5 < 6; decide) (fun _ => Or.inl rfl) (responsive _ _ _) (by change 0 < 4; decide)
  exact ⟨result.1,result.2.1,rfl,rfl,result.2.2,by change 25 > 24; decide,rfl⟩

end
end Ethica.Proofs.III.StrengthTests
