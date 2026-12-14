import Ethica.Proofs.BodilyKindsTests
import Ethica.Proofs.Inconstancy
import Ethica.Proofs.ElicitedKinds

namespace Ethica.Proofs.IV.InconstancyTests
open III III.BodilyKindsTests Inconstancy

/-- Subjects here are possible histories of constitutions. -/
def histories : Repertoire Bool (Bool → Bool) Bool where
  state p t := p t
  together b c := ⟨fun _ => b, fun _ => c, false, rfl, rfl⟩
  successive b c := ⟨fun t => if t then c else b, false,true,rfl,rfl⟩

/-- The same object gives different joys. One recipient is
insensitive to the choice of source, so the difference by itself
cannot establish variation between two passions. -/
theorem onlyOne :
    series.feeling true true ≠ series.feeling false true ∧
    passive series true true ∧ ¬ passive series true false ∧
    ¬ varies series true histories.state := by
  have yes : exposed series true true :=
    ⟨true,Or.inr rfl,⟨true,Or.inr rfl,rfl⟩,false,by change ¬ feature false true; simp [feature]⟩
  have no : ¬ exposed series true false := by
    rintro ⟨t,_,⟨up,openAt,_⟩,y,diff⟩
    change t = false ∨ false = true at openAt
    exact diff (Or.inl (openAt.resolve_right Bool.false_ne_true))
  refine ⟨?_,(exposure _ _ _).mpr yes,mt (exposure _ _ _).mp no,?_⟩
  · intro eq
    have same := (series.people true true false).mp eq true (Or.inr rfl)
    have h := congrFun same true
    change power true true true = power false true true at h
    simp [power] at h
  · intro change
    obtain ⟨b,c,l,r,t,_,ne⟩ := (exposedResponses series true histories).1.mp change
    cases b
    · exact no l
    cases c
    · exact no r
    exact ne rfl

/-- The second object carries a mark that opens one movement
and closes another. Its absence in the other object witnesses
external dependence for both recipients. -/
theorem twoPassions :
    varies conflict true histories.state ∧ ¬ varies conflict false histories.state ∧
    ¬ passive conflict false true ∧
    conflict.feeling true true true true ∧ conflict.feeling false true true false := by
  have opposed : opposite conflict true true true false :=
    (oneMark conflict true true true false).mpr
      ⟨Or.inr rfl,rfl,rfl,false,by change ¬ feature false true; simp [feature]⟩
  refine ⟨(exposedResponses conflict true histories).1.mpr
    ⟨true,false,(contrastIff _ _ _ _).mp (oppositeToContrast _ _ opposed)⟩,?_,
    ?_,opposed.1,opposed.2.1⟩
  · intro change
    obtain ⟨b,c,_,_,t,mark,ne⟩ := (exposedResponses conflict false histories).1.mp change
    change t = false ∨ false = true at mark
    rw [mark.resolve_right Bool.false_ne_true] at ne
    exact ne rfl
  · intro hit
    obtain ⟨t,mark,_,y,no⟩ := (exposure _ _ _).mp hit
    change t = false ∨ false = true at mark
    exact no (Or.inl (mark.resolve_right Bool.false_ne_true))

/-- Changing the source can change the profile while every
felt change at the first object persists under the substitution. -/
theorem sameJoy :
    conflict.feeling true false false true ∧
    conflict.feeling true false ≠ conflict.feeling true true ∧
    ¬ passive conflict false true := by
  refine ⟨BodilyKindsTests.opposed.1 _ _,?_,twoPassions.2.2.1⟩
  intro eq
  have yes := BodilyKindsTests.opposed.2.2.1
  rw [← eq] at yes
  have bad := ((conflict.sign _ _ _ _).mp yes).1
  exact (by simp [feature] : ¬ feature false true) bad

/-- A loss on the distinctive mark distinguishes the complete
profile but leaves the two actual joys of this subject alike. -/
theorem joyAlone :
    Matching conflict.mark (conflict.feeling false) ∧
    ¬ Matching (fun z : conflict.experienced false true => conflict.mark z.val)
      (conflict.ofSign false true) := by
  have hit (x) : ∃ t, conflict.feeling false x t true :=
    ⟨false,(conflict.sign _ _ _ _).mpr ⟨Or.inl rfl,rfl⟩⟩
  constructor
  · apply (III.classifiedObjects conflict false).2.mpr
    intro x y ne
    have diff : x ≠ y := fun eq => ne (eq ▸ rfl)
    refine ⟨true,⟨false,rfl⟩,?_⟩
    change feature x true ≠ feature y true
    cases x <;> cases y <;> simp_all [feature]
  · intro fits
    have d : conflict.mark true ≠ conflict.mark false := by
      intro eq
      have h := congrFun eq true
      change feature true true = feature false true at h
      simp [feature] at h
    obtain ⟨t,live,diff⟩ := (conflict.species false true).1.mp fits
      ⟨true,hit true⟩ ⟨false,hit false⟩ d
    change otherPower false t true at live
    cases t
    · exact diff (propext ⟨fun _ => Or.inl rfl,fun _ => Or.inl rfl⟩)
    · exact Bool.false_ne_true live.symm

end Ethica.Proofs.IV.InconstancyTests
