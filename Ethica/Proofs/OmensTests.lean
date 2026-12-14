import Ethica.Proofs.Omens

namespace Ethica.Proofs.III.OmenTests

open PartIII Affect Omen

inductive Crop where
  | plenty | modest | failure
  deriving DecidableEq

open Crop

/-- No news, then notice that the crop survived, then a full count. -/
def unknownYield : II.Judgment Crop Unit Crop where
  signal _ := ()
  reality := id
  interpret _ := modest
  supported _ := ⟨modest,rfl,rfl⟩

def survived : II.Judgment Crop Bool Crop where
  signal x := decide (x ≠ failure)
  reality := id
  interpret x := if x then modest else failure
  supported x := by
    cases x
    · exact ⟨modest,rfl,rfl⟩
    · exact ⟨modest,rfl,rfl⟩
    · exact ⟨failure,rfl,rfl⟩

def counted : II.Judgment Crop Crop Crop where
  signal := id
  reality := id
  interpret := id
  supported x := ⟨x,rfl,rfl⟩

/-- The first mark has been seen with both plenty and failure.
A second mark was seen with a modest yield. -/
def diary : History Bool Crop
  | t, .inl mark => (t = 0 ∧ mark = true) ∨ (t = 1 ∧ mark = true) ∨ (t = 2 ∧ mark = false)
  | t, .inr event => (t = 0 ∧ event = (7,plenty,positive 4)) ∨
      (t = 1 ∧ event = (7,failure,negative 7)) ∨ (t = 2 ∧ event = (7,modest,positive 2))

theorem hopeful :
    unsettled diary 2 (fun _ => True) unknownYield plenty 7 true plenty (positive 4) :=
  ⟨by decide,Nat.zero_lt_succ _,(featureHistory _ _ _ _).1.mpr
    ⟨true,0,trivial,by decide,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,
    ⟨plenty,rfl,rfl⟩,modest,⟨modest,rfl,rfl⟩,by decide⟩

theorem fearful :
    unsettled diary 2 (fun _ => True) unknownYield plenty 7 false failure (negative 7) :=
  ⟨by decide,Nat.zero_lt_succ _,(featureHistory _ _ _ _).1.mpr
    ⟨true,1,trivial,by decide,Or.inr (Or.inl ⟨rfl,rfl⟩),Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,
    ⟨failure,rfl,rfl⟩,plenty,⟨plenty,rfl,rfl⟩,by decide⟩

theorem doubt : II.CanDoubt survived plenty :=
  ⟨plenty,⟨plenty,rfl,rfl⟩,by decide⟩

theorem noFailure : ¬ live survived plenty failure := by
  rintro ⟨x,same,eq⟩
  change x = failure at eq
  subst x
  exact Bool.false_ne_true same

/-- The two positive outcomes are still open. No fear is revived
under either mark even though the adverse association remains. -/
theorem oneSided :
    anticipates diary 2 (fun _ => True) unknownYield plenty 7 true ∧
    anticipates diary 2 (fun _ => True) unknownYield plenty 7 false ∧
    II.CanDoubt survived plenty ∧
    anticipates diary 3 (fun _ => True) survived plenty 7 true ∧
    ¬ anticipates diary 3 (fun _ => True) survived plenty 7 false ∧
    stirred diary 3 (fun _ => True) (7,failure,negative 7) := by
  have keep := (survives _ _ _ _ _ _ _ survived hopeful (m := 3) (by decide)).mpr
    ⟨⟨plenty,rfl,rfl⟩,doubt⟩
  refine ⟨⟨_,_,hopeful⟩,⟨_,_,fearful⟩,doubt,⟨_,_,keep⟩,?_,
    (featureHistory _ _ _ _).1.mpr ⟨true,1,trivial,by decide,Or.inr (Or.inl ⟨rfl,rfl⟩),
      Or.inr (Or.inl ⟨rfl,rfl⟩)⟩⟩
  intro fear
  obtain ⟨_,_,_,_,t,v,a,_,_,pair,possible,sign⟩ := (anticipatesIff _ _ _ _ _ _ _).mp fear
  rcases pair with ⟨_,eq⟩ | ⟨_,eq⟩ | ⟨_,eq⟩
  · cases eq
    exact Nat.lt_irrefl _ sign
  · cases eq
    exact noFailure possible
  · cases eq
    exact Nat.lt_irrefl _ sign

/-- Under the same evidence the second mark becomes sufficient
at the next probe, by recalling a different outcome. -/
theorem redundant :
    matters diary 2 (fun _ => True) survived plenty 7 true true ∧
    anticipates diary 3 (fun _ => True) survived plenty 7 true ∧
    ∀ x, ¬ matters diary 3 (fun _ => True) survived plenty 7 true x := by
  have hit : source diary 2 survived plenty 7 true true :=
    ⟨0,plenty,positive 4,by decide,Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,
      ⟨plenty,rfl,rfl⟩,Nat.zero_lt_succ _⟩
  have more : source diary 3 survived plenty 7 true false :=
    ⟨2,modest,positive 2,by decide,Or.inr (Or.inr ⟨rfl,rfl⟩),Or.inr (Or.inr ⟨rfl,rfl⟩),
      ⟨modest,rfl,rfl⟩,Nat.zero_lt_succ _⟩
  have still : source diary 3 survived plenty 7 true true := by
    obtain ⟨t,v,a,lt,rest⟩ := hit
    exact ⟨t,v,a,Nat.lt_succ_of_lt lt,rest⟩
  refine ⟨(mattersIff _ _ _ _ _ _ _ _).mpr ⟨by decide,doubt,trivial,hit,?_⟩,
    oneSided.2.2.2.1,?_⟩
  · rintro y _ ⟨t,v,a,lt,mark,_⟩
    rcases mark with ⟨_,yes⟩ | ⟨_,yes⟩ | ⟨eq,_⟩
    · exact yes
    · exact yes
    · omega
  · intro x mattersNow
    have only := ((mattersIff _ _ _ _ _ _ _ _).mp mattersNow).2.2.2.2
    exact Bool.false_ne_true ((only false trivial more).trans (only true trivial still).symm)

/-- Both associations can persist after the uncertainty is resolved. -/
theorem afterCount :
    stirred diary 4 (fun _ => True) (7,plenty,positive 4) ∧
    stirred diary 4 (fun _ => True) (7,failure,negative 7) ∧
    live counted plenty plenty ∧ ¬ live counted plenty failure ∧
    ∀ sign, ¬ anticipates diary 4 (fun _ => True) counted plenty 7 sign := by
  have clear : II.ClearAt counted plenty := fun _ => id
  have good := settled _ _ _ _ _ _ _ counted hopeful (m := 4) (by decide) clear
  have bad := settled _ _ _ _ _ _ _ counted fearful (m := 4) (by decide) clear
  exact ⟨good.1,bad.1,good.2.1.mpr rfl,fun x =>
    (by decide : failure ≠ plenty) (bad.2.1.mp x),good.2.2⟩

/-- No change in the signal accounts for the second mark becoming
effective on its own. The new supporting pair must be at time 2. -/
theorem learnedWhen :
    ∃ v a, diary 2 (.inl false) ∧ diary 2 (.inr (7,v,a)) ∧
      live survived plenty v ∧ 0 < a.joy := by
  have before := redundant.1.2
  have after : anticipates diary 3 (fun y => True ∧ y ≠ true) survived plenty 7 true :=
    Classical.byContradiction fun no => redundant.2.2 true ⟨redundant.2.1,no⟩
  obtain ⟨c,t,v,a,⟨_,ne⟩,le,lt,rest⟩ := newPair _ _ _ _ _ _ _ survived
    (fun _ => rfl) (fun _ => id) before after
  have atTwo : t = 2 := by omega
  subst t
  cases c
  · exact ⟨v,a,rest⟩
  · exact (ne rfl).elim

end Ethica.Proofs.III.OmenTests
