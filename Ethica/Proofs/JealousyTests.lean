import Ethica.Proofs.Jealousy
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.III.EndeavourTests

open PartIII Affect

def blame (x : Bool) := x = false

noncomputable def meeting (bonus : Nat) (suspects : Bool → Prop) (project : Prop) :=
  triangle false true 1 (frustration (toolsFor false) 1 1 1 bonus) suspects project

theorem equalBonds :
    (jealousy 1 1).pain = 0 ∧
    (meeting 1 blame True).love 0 false ∧
    (meeting 1 blame True).hate 1 false ∧
    envies (meeting 1 blame True) true 1 1 := by
  obtain ⟨love, _, hate, envy⟩ :=
    weightedJealousy Nat.zero_lt_one Nat.zero_lt_one (Nat.le_refl 1) Nat.zero_lt_one
      (toolsFor false) (back.onTargets _) (fun _ => gain) (available false true) false true blame
      ⟨false,rfl⟩ (fun _ h => Or.inl h) (fun h => Bool.false_ne_true (Eq.symm h)) True trivial
  exact ⟨rfl,love,hate,envy⟩

theorem noPremium :
    (toolsFor false).tries true ∧
    ¬ (meeting 0 blame True).hate 1 false ∧ ¬ (meeting 0 blame True).hate 2 true := by
  have no : ¬ 0 < (frustration (toolsFor false) 1 1 1 0).pain := fun pain =>
    Nat.lt_irrefl 0 (((frustrationIff _ Nat.zero_lt_one Nat.zero_lt_one 1 0).mp pain).2.2)
  have result := attitudes false true 1 (frustration (toolsFor false) 1 1 1 0) blame True
  exact ⟨attempts.1, fun h => no (result.1.mp h).2, fun h => no (result.2.mp h).2⟩

theorem separateAttribution :
    (meeting 1 blame False).hate 1 false ∧
    (meeting 1 blame False).evokes 2 true (frustration (toolsFor false) 1 1 1 1) ∧
    ¬ (meeting 1 blame False).hate 2 true ∧
    ¬ (meeting 1 (fun _ => True) True).hate 1 false ∧
    (meeting 1 (fun _ => True) True).hate 2 true := by
  let hurt := frustration (toolsFor false) 1 1 1 1
  have pain : 0 < hurt.pain :=
    (frustrationIff _ Nat.zero_lt_one Nat.zero_lt_one _ _).mpr
      ⟨attempts.1, Nat.le_refl _, Nat.zero_lt_one⟩
  have direct := attitudes false true 1 hurt blame False
  have shared := attitudes false true 1 hurt (fun _ => True) True
  refine ⟨direct.1.mpr ⟨⟨rfl,fun _ h => h⟩,pain⟩, ?_, fun h => (direct.2.mp h).1,
    fun h => Bool.false_ne_true (((shared.1.mp h).1.2 true trivial).symm),
    shared.2.mpr ⟨trivial,pain⟩⟩
  exact ((meeting 1 blame False).evokesIff _ _ _).mpr ⟨true,true,1,by decide,
    Or.inr ⟨rfl,Or.inr rfl⟩, Or.inr ⟨rfl,rfl⟩, rfl, rfl⟩

end Ethica.Proofs.III.EndeavourTests
