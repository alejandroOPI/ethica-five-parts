import Ethica.Proofs.AgencyTests

namespace Ethica.Proofs.IV.CoordinationTests

open I.Witness V III.CapacityTests III.EndeavourTests PartIV

def even : Rhythm Bool := ⟨fun _ => 1,fun _ => by decide⟩
def twice : Rhythm Bool := ⟨fun _ => 2,fun _ => by decide⟩
def uneven : Rhythm Bool := ⟨fun b => if b then 2 else 1,fun b => by cases b <;> decide⟩

theorem change : ¬ Ratio even uneven := fun eq => (by decide : 1*2 ≠ 1*1) (eq false true)

theorem repeatable (a : Rhythm Bool) : synchronizes a a :=
  ⟨1,1,Nat.zero_lt_one,Nat.zero_lt_one,fun _ => rfl⟩

def original (e : Nat) := e = 2

theorem initial (e) : observer.event observer.body e ↔ receives original (fun _ => even) even e :=
  ⟨fun same => ⟨same,repeatable _⟩,And.left⟩

theorem tempo :
    III.Capacity (receives original (fun _ => even) twice) 1 ∧
    III.Capacity (receives original (fun _ => even) uneven) 0 ∧
    III.Fits observer.sees 1 := by
  have result (next) := synchronousParts observer ground false even next original (fun _ => even)
    initial (fun _ _ => repeatable _) stimulated.1 Nat.zero_lt_one id Nat.lt_succ_self
  exact ⟨((result twice).1 (fun _ _ => rfl)).1,(result uneven).2.1 change,
    (result twice).2.2.2⟩

/-- Both offers are always present. Changing rhythm exchanges
which offer can be received. -/
def offers (e : Nat) := e = 2 ∨ e = 3
def input (e : Nat) := if e = 2 then even else uneven

theorem replacement :
    ¬ Ratio even uneven ∧
    (∀ e, observer.event observer.body e ↔ receives offers input even e) ∧
    ¬ (∀ e, offers e → synchronizes (input e) even) ∧
    III.Capacity (receives offers input uneven) 1 ∧
    ¬ receives offers input uneven 2 ∧ receives offers input uneven 3 := by
  have rival : ¬ synchronizes even uneven := fun h => change ((synchronization false _ _).mp h)
  have originalOnly : ¬ synchronizes (input 3) even :=
    fun h => rival (reverseRhythm h)
  have newOnly : ¬ receives offers input uneven 2 := fun hit => rival hit.2
  have new : receives offers input uneven 3 := ⟨Or.inr rfl,repeatable uneven⟩
  refine ⟨change,?_,fun all => originalOnly (all 3 (Or.inr rfl)),single 3 new ?_,newOnly,new⟩
  · intro e
    constructor
    · intro eq
      change e = 2 at eq
      subst e
      exact ⟨Or.inl rfl,repeatable even⟩
    · rintro ⟨rfl | rfl,yes⟩
      · rfl
      · exact (originalOnly yes).elim
  · rintro e ⟨rfl | rfl,yes⟩
    · exact (rival yes).elim
    · rfl

theorem unavailable : Ratio even twice ∧ III.Capacity (receives (fun _ : Nat => False)
    (fun _ => even) twice) 0 :=
  ⟨fun _ _ => rfl,empty fun _ hit => hit.1⟩

theorem bothImpulses :
    good.affirms ∧ bad.denies ∧
    (∃ rest, combined (localPower good 1) rest true < combined (localPower good 1) rest false) ∧
    (∃ rest, combined (localPower bad 1) rest false < combined (localPower bad 1) rest true) ∧
    ¬ ∃ rest, combined (localPower good 0) rest true < combined (localPower good 0) rest false := by
  have joy := p60 good true gain (fun _ => rfl)
  have pain := p60 bad false ⟨loss,Or.inl rfl⟩ (fun h => (Bool.false_ne_true h).elim)
  obtain ⟨_,first⟩ := joy.2 1
  obtain ⟨_,second⟩ := pain.2 1
  obtain ⟨_,third⟩ := joy.2 0
  exact ⟨joy.1,pain.1,first.2.2.2.mpr (by decide),second.2.2.2.mpr (by decide),
    fun better => Nat.lt_irrefl 0 (third.2.2.2.mp better)⟩

/-- If the other parts cannot be impaired, a local improvement
never damages the whole and sometimes helps it. -/
theorem independent (first second gain : Nat) (more : 0 < gain) :
    whole first second ≤ whole (first+gain) second ∧
    (whole first second < whole (first+gain) second ↔ first < second) := by
  unfold whole
  omega

end Ethica.Proofs.IV.CoordinationTests
