import Ethica.Proofs.AffirmPower
import Ethica.Proofs.ImaginationTests

namespace Ethica.Proofs.III.AffirmPowerTests

open V Image StrivingTests AffirmPower

abbrev own := repertoire play (play.essence observer.mind)

def guarded := either alone (both together (deny rival))

/-- A denial in the other branch need not defeat affirmation. -/
theorem unused :
    ¬ guarded.positive ∧ Motivated play observer.mind guarded ∧ guarded.affirms own := by
  have plan : Motivated play observer.mind guarded :=
    (planIff play laws _ _).mpr (.left (.attempt none))
  refine ⟨fun h => h.2.2,plan,(planned play laws _ plan).mpr ?_⟩
  rintro (h|h)
  · exact h
  · exact h.1

/-- A true description can require capacity and still fail to affirm
it because adding the rival's act falsifies the description. -/
theorem fragile :
    let u := both alone (deny rival)
    u.holds own ∧ u.needsPower ∧ ¬ u.affirms own ∧
      ¬ ∃ v, Image.positive v ∧ Motivated play observer.mind v ∧ v.entails u := by
  intro u
  have absent : ¬ rival.holds own := by rintro ⟨_,eq⟩; cases eq
  have needs : u.needsPower := fun h => h.1
  have fails : ¬ u.affirms own := fun h =>
    (h.2.2 (fun _ => True) (fun _ _ => trivial)).2 trivial
  exact ⟨⟨⟨none,rfl⟩,absent⟩,needs,fails,
    fun ground => fails ((groundIff play laws _ _).mpr ⟨needs,ground⟩)⟩

/-- There is no plan constructor for denial. A genuine capacity can
nevertheless entail an image whose outermost connective is denial. -/
theorem indirect :
    let u := deny (deny alone)
    ¬ Motivated play observer.mind u ∧ u.affirms own ∧
      ∃ v, Image.positive v ∧ Motivated play observer.mind v ∧ v.entails u := by
  intro u
  have no : ¬ Motivated play observer.mind u := by
    rintro ⟨_,_,plan⟩
    unfold u at plan
    cases plan
  have yes : u.affirms own :=
    ⟨fun h => h ⟨none,rfl⟩,fun h => h id,fun _ more h => h (more _ ⟨none,rfl⟩)⟩
  exact ⟨no,yes,((groundIff play laws _ _).mp yes).2⟩

/-- Keep the shared act, lose the solitary one and add a rival's act.
The new repertoire is incomparable with the old. The excluded goal
nevertheless identifies a definite lost contribution. -/
def revised (a : Claim) := a = (2,none) ∨ (own a ∧ a.2 ≠ none)

theorem exchange :
    together.holds revised ∧ rival.holds revised ∧ ¬ rival.holds own ∧
    ¬ guarded.holds revised ∧
    ∃ c a, Exertion play observer.mind c a ∧ mentions a guarded ∧ ¬ revised a ∧ c = none := by
  have late : rival.holds revised := Or.inl rfl
  have no : ¬ guarded.holds revised := by
    rintro ((wrong|here)|choice)
    · cases wrong
    · exact here.2 rfl
    · exact choice.2 late
  refine ⟨Or.inr ⟨⟨some 2,rfl⟩,by decide⟩,late,?_,no,?_⟩
  · rintro ⟨_,eq⟩; cases eq
  obtain ⟨c,a,exert,hit,miss⟩ := obstruction play laws _ unused.2.1
    (fun _ h => h) revised no
  have eq := (contribution play laws _ _ _).mp exert
  subst a
  exact ⟨_,_,exert,hit,miss,Classical.byContradiction fun ne =>
    miss (Or.inr ⟨⟨c,rfl⟩,ne⟩)⟩

end Ethica.Proofs.III.AffirmPowerTests
