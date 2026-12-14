import Ethica.Proofs.ExposureTests

namespace Ethica.Proofs.IV

open PartIV

namespace RivalTests

open I.Witness V III.StrivingTests III.EndeavourTests AgencyTests ExposureTests

def encounters (repeatable sign : Bool) : Encounters Nat where
  possible _ _ n := n = 1 ∨ repeatable = true ∧ 0 < n
  direction _ _ _ := sign

def wish := pull 1 true (feltChange good true)

theorem criterion (a : Encounters Nat) :
    conscious (c := good) experience true ∧ 0 < wish.force ∧
    (ManyChecks observer powers a 1 wish ↔ OppositionRange observer powers a true) := by
  exact rivalsIff (c := good) experience (apparent false) rfl (fun _ _ _ => rfl)
    true bothDirections.1 powers a Nat.zero_lt_one

theorem several :
    ManyChecks observer powers (encounters true false) 1 wish ∧
    ¬ ManyChecks observer powers (encounters true true) 1 wish := by
  refine ⟨?_,fun many => ?_⟩
  · exact (manySources (c := good) experience (apparent false) rfl (fun _ _ _ => rfl)
      true bothDirections.1 powers (encounters true false) Nat.zero_lt_one
      (Or.inr ⟨(3 : Nat),(2 : Nat),restricted.1,by decide,
        fun _ pos => ⟨Or.inr ⟨rfl,pos⟩,Bool.false_ne_true⟩⟩)).2.2
  · obtain ⟨_,_,_,_,_,ne,_⟩ := (criterion _).2.2.mp many 0
    exact ne rfl

theorem aligned :
    (∀ bound, ∃ n, bound < (rival observer powers (encounters true true) 1 3 2 n).force) ∧
    (∀ y e n, ¬ Checks (rival observer powers (encounters true true) 1 y e n) wish) := by
  constructor
  · intro bound
    refine ⟨bound+1,?_⟩
    unfold rival
    rw [pullForce,Nat.one_mul,accumulated]
    exact Nat.le_mul_of_pos_right _ (by decide)
  · intro y e n check
    exact ((opposingImpulses _ _ (criterion (encounters true true)).2.1).1.mp check).1 rfl

theorem justOne :
    Overcomes (rival observer powers (encounters false false) 1 3 2 1) wish ∧
    ¬ ManyChecks observer powers (encounters false false) 1 wish ∧
    ManyChecks openMind powers (encounters false false) 1 wish := by
  have once : ∀ y e n, (encounters false false).possible y e n → n = 1 :=
    fun _ _ _ ok => ok.resolve_right (fun again => Bool.false_ne_true again.1)
  refine ⟨by rw [e4p7]; decide,fun many => restricted.2.1 ?_,?_⟩
  · intro z
    obtain ⟨y,e,hit,high,_⟩ := (onceIff _ _ _ _ once).mp ((criterion _).2.2.mp many) z
    exact ⟨y,e,hit,high⟩
  · apply (rangeIff _ _ _ Nat.zero_lt_one true (feltChange good true) (by decide)).mpr
    apply (onceIff _ _ _ _ once).mpr
    intro z
    obtain ⟨y,e,hit,hi⟩ := openContacts.1 z
    exact ⟨y,e,hit,hi,Or.inl rfl,Bool.false_ne_true⟩

end RivalTests
end Ethica.Proofs.IV
