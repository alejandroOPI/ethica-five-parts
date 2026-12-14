import Ethica.Proofs.SelfPower
import Ethica.Proofs.AptitudeTests
import Ethica.Proofs.GiftTests

namespace Ethica.Proofs.III.SelfPowerTests

open I I.Witness V.FormalTests V.AptitudeTests StrivingTests SelfPower

abbrev one := reader 4 (by decide) rfl

abbrev stages : Measures Bool where
  Entity := Nat
  Attribute := Nat
  State := Bool
  frame := frame
  ground := ground
  ideas := ideas
  observer full := if full then two else one
  reports := by
    rintro (_|_) y
    · change y = ideas.idea 5 → _
      rintro rfl
      exact ⟨rfl,rfl⟩
    · change y = ideas.idea 3 ∨ y = ideas.idea 5 → _
      rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,rfl⟩
      · exact ⟨Or.inr rfl,rfl⟩
  events b := if b then 2 else 1
  thoughts b := if b then 2 else 1
  countBody := by
    rintro (_|_)
    · exact CapacityTests.single 5 rfl (fun _ h => h)
    · exact GiftTests.twoItems (by decide : 3 ≠ 5)
  countMind := by
    rintro (_|_)
    · exact CapacityTests.single 18 rfl (fun _ h => h)
    · exact GiftTests.twoItems (by decide : 12 ≠ 18)
  physical n := 2*n
  mental n := n+4
  bodyScale := by intros; omega
  mindScale := by intros; omega

/-- The earlier report settles event 5. On some trials event 3
can be present or absent independently while 5 still occurs. -/
def trial (both : Bool) : II.Experience (stages.observer both) TestCase where
  here := (true,both)
  live t _ := t.1 = true
  occurs t z := t.1 = true ∧ (z = (5 : Nat) ∨ (z = (3 : Nat) ∧ t.2 = true))
  signal t w := t.1 = true ∧ (ideas.object w = 5 ∨ (ideas.object w = 3 ∧ t.2 = true))
  actual := by
    intro z
    cases both
    · change (true = true ∧ (z = (5 : Nat) ∨ (z = (3 : Nat) ∧ false = true))) ↔ z = (5 : Nat)
      simp
    · change (true = true ∧ (z = (5 : Nat) ∨ (z = (3 : Nat) ∧ true = true))) ↔ z = (3 : Nat) ∨ z = (5 : Nat)
      simp [or_comm]
  own := by
    intro z yes
    cases both
    · exact session.own z (Or.inr yes)
    · exact session.own z yes
  source _ _ _ yes _ := yes.1
  report _ z := by simp only [ideas.faithful]

variable (b : Bool)

theorem prior : realizes stages (trial b) false Prod.fst := by
  constructor
  · cases b <;> rfl
  intro z
  change z = (5 : Nat) ↔ _
  refine ⟨?_,fun know => ((know (true,false) rfl).2).resolve_right (fun h => Bool.false_ne_true h.2)⟩
  rintro rfl t same
  exact ⟨same.symm,Or.inl rfl⟩

theorem retained : PartII.Determines (II.Reflection (trial b)) Prod.fst := by
  intro s t same
  have eq := reflectedEvent (trial b) (5 : Nat) s t same
  change (s.1 = true ∧ (5 = (5 : Nat) ∨ _)) = (t.1 = true ∧ (5 = (5 : Nat) ∨ _)) at eq
  cases hs : s.1 <;> cases ht : t.1 <;> simp_all

theorem compare :
    knows Prod.fst (trial b).here (fun t => (trial b).live t (stages.observer b).mind) ∧
    II.SelfKnowledge (trial b) ∧ growth Prod.fst (II.Reflection (trial b)) (trial b).here ∧
    (stages.mind false < stages.mind b ↔ b = true) ∧
    (covered stages (trial b) Prod.fst ↔ b = true) := by
  have self : II.SelfKnowledge (trial b) := fun t same => (retained b _ _ same).symm
  have c : II.Correspondence (trial b) :=
    ⟨fun _ x live => ⟨ideas.idea x,live,ideas.faithful x,congrArg ideas.idea (ideas.faithful x)⟩,
      fun _ _ => id⟩
  have localView : II.Supervenes (trial b) :=
    fun _ _ eq => funext fun z => congrFun eq (ideas.object z)
  have removable : II.Removable (trial b) (stages.observer b).body := by
    intro s
    refine ⟨(false,false),Bool.false_ne_true,fun z => ⟨fun hit => (Bool.false_ne_true hit.1).elim,?_⟩⟩
    intro hit
    have body : (stages.observer b).body = (4 : Nat) := by cases b <;> rfl
    rw [body] at hit
    exact (hit.2 (session.own z (hit.1.2.elim Or.inr (fun a => Or.inl a.1)))).elim
  have gain := comparison stages (trial b) c localView removable self (prior b) (retained b)
  have learn : growth Prod.fst (II.Reflection (trial b)) (trial b).here := by
    apply (reflectiveGain (U := Unit) _ stages.ground c localView removable _ (retained b) self).2.1.mpr
    refine ⟨(true,!b),(3 : Nat),rfl,?_⟩
    cases b <;> simp [trial]
  have more : stages.mind false < stages.mind b ↔ b = true := by
    rw [gain.1]
    constructor
    · rintro ⟨t,z,same,⟨_,rfl|⟨_,yes⟩⟩,missing⟩
      · exact (missing ⟨same.symm,Or.inl rfl⟩).elim
      · exact yes
    · rintro rfl
      exact ⟨(true,false),(3 : Nat),rfl,⟨rfl,Or.inr ⟨rfl,rfl⟩⟩,by simp [trial]⟩
  refine ⟨fun _ eq => eq.symm,self,learn,more,fun ok => more.mp ((gain.2.2 ok).mp learn),?_⟩
  rintro rfl t _ all
  funext z
  exact propext ⟨all z,fun hit => ⟨rfl,hit.2.imp id (fun h => ⟨h.1,rfl⟩)⟩⟩

/-- Seeing the very same pair of events carries no fresh
information when the first report already determines both. -/
theorem linked :
    II.SelfKnowledge session ∧ ¬ growth Prod.fst (II.Reflection session) session.here := by
  have fixed : PartII.Determines Prod.fst (II.Reflection session) :=
    fun _ _ eq => (II.reflectionIff session _ _).mpr
      (localView _ _ (by funext z; simp only [session,effects,eq]))
  have self : II.SelfKnowledge session := fun t same =>
    (Eq.mp (reflectedEvent session 3 _ _ same) ((session.actual 3).mpr (Or.inl rfl))).1
  exact ⟨self,fun growth => by
    obtain ⟨_,q,now,no⟩ := growth
    exact no (preserves fixed _ q now)⟩

end Ethica.Proofs.III.SelfPowerTests
