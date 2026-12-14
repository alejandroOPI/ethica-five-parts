import Ethica.Proofs.ExternalAccount
import Ethica.Proofs.OriginOfActionTests

namespace Ethica.Proofs.IV.ExternalAccountTests

open I II III III.OriginOfAction III.OriginOfActionTests
open DurationKnowledgeTests ConstitutiveAnswerTests ExternalAccount

/-- The first idea of body 4 is 15. Count 18 as internal as well. -/
def pair (x : Nat) := x = 15 ∨ x = 18

theorem covered (mix : Bool) : Covered observer story (rule mix) pair false := by
  intro c first step inside
  have a : (c 0).1 = 18 := first.2.1
  have b : (c 1).1 = (c 0).1 + 3 := (step 0).2.1
  have out := inside 1
  unfold pair at out
  omega

theorem todayClear (mix : Bool) (x : Nat) :
    clear observer story (rule mix) x false := by
  intro v same
  have now := congrArg Prod.fst same
  change observer.now.1 = v.1 at now
  rw [actual,actual]
  simp [OriginOfActionTests.dated,now]

theorem tomorrowHidden (mix : Bool) (x : Nat) (on : active x) :
    ¬ clear observer story (rule mix) x true := by
  intro known
  have eq := known (true,1) rfl
  rw [actual,actual] at eq
  change dated (true,0) x true = _ at eq
  simp [OriginOfActionTests.dated,on] at eq

/-- Same outputs in all histories, same first idea, different status
of the answer about today. Every immediate input is internal. -/
theorem twoRules :
    (∀ x k w, OriginOfAction.value story (rule false) x k w =
      OriginOfAction.value story (rule true) x k w) ∧
    action observer story (rule false) 15 false ∧
    clear observer story (rule true) 15 false ∧
    (∀ x k, (rule true).uses (x,k) (15,false) → pair x) ∧
    passion observer story (rule true) 15 false := by
  refine ⟨masking.1, (III.origins ground (governed false) observer 15 false).1.mpr ?_,
    todayClear true 15, fun _ _ edge => .inr edge.2.1,
    (III.origins ground (governed true) observer 15 false).2.mpr ?_⟩
  · rintro x k ⟨_,_,eq|⟨bad,_⟩⟩
    · change k = false at eq
      exact eq.symm ▸ todayClear false x
    · cases bad
  · exact ⟨18,true,⟨⟨by decide,rfl⟩,rfl,.inr ⟨rfl,rfl,rfl⟩⟩,
      tomorrowHidden true 18 ⟨by decide,rfl⟩⟩

/-- The report of tomorrow at 21 enters through 18. No direct
input from 21 to 15 is required. -/
theorem beyond :
    Enters (rule true) pair 15 false 21 true ∧
    (∀ k, ¬ (rule true).uses (21,k) (15,false)) ∧
    ¬ clear observer story (rule true) 21 true ∧
    (∃ g, Root frame g ∧ frame.inside 15 g ∧ 15 ≠ g) ∧
    (∀ v, view observer observer.now = view observer v →
      (∀ x k, Enters (rule true) pair 15 false x k →
        OriginOfAction.value story (rule true) x k observer.now =
        OriginOfAction.value story (rule true) x k v) →
      OriginOfAction.account story (rule true) 15 false observer.now =
        OriginOfAction.account story (rule true) 15 false v) := by
  have result := IV.p2 ground (governed true)
    (show pair 15 from .inl rfl) (covered true) twoRules.2.2.2.2
  refine ⟨⟨by unfold pair; decide,.step (middle := (18,true)) ?_ (.edge ?_)⟩,
    fun _ edge => (by decide : (21 : Nat) ≠ 18) edge.2.1,
    tomorrowHidden true 21 ⟨by decide,rfl⟩,result.2.1,result.2.2.2⟩
  · exact ⟨⟨⟨by decide,rfl⟩,rfl,.inl rfl⟩,.inr rfl⟩
  · exact ⟨⟨⟨by decide,rfl⟩,rfl,.inr ⟨rfl,rfl,rfl⟩⟩,.inl rfl⟩

/-- Admit the whole ascending sequence as internal. Nature still
contains other things. The very same passion now has no entering
input, since an indefinite internal regress escapes the view. -/
theorem internal :
    passion observer story (rule true) 15 false ∧
    (∀ x k, ¬ Enters (rule true) (15 ≤ ·) 15 false x k) ∧
    ¬ Covered observer story (rule true) (15 ≤ ·) false := by
  have none (x : Nat) (k : Bool) : ¬ Enters (rule true) (15 ≤ ·) 15 false x k := by
    rintro ⟨out,path⟩
    apply out
    cases path with
    | edge e =>
      have eq : x = 18 := e.1.2.1
      omega
    | @step _ b _ e _ =>
      have eq : x = b.1 + 3 := e.1.2.1
      have le : 15 ≤ b.1 := e.2
      omega
  refine ⟨twoRules.2.2.2.2,none,fun cover => ?_⟩
  have result := IV.p2 ground (governed true)
    (show 15 ≤ 15 from Nat.le_refl 15) cover twoRules.2.2.2.2
  obtain ⟨x,k,entry,_⟩ := result.2.2.1
  exact none x k entry

end Ethica.Proofs.IV.ExternalAccountTests
