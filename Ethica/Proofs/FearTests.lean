import Ethica.Proofs.UnderstandingTests

namespace Ethica.Proofs.IV.ReasonTests

open PartIII PartIV Affect III.StrivingTests

def forecast : II.Judgment TestCase Bool Bool where
  signal := silent
  reality := left
  interpret _ := false
  supported _ := ⟨(false,false),rfl,rfl⟩

theorem doubt : II.CanDoubt forecast (true,false) :=
  ⟨true,⟨(true,false),rfl,rfl⟩,Ne.symm Bool.false_ne_true⟩

/-- Only the successful outcome has ever been associated with
the cue. Both candidates are live, but the cue revives only joy. -/
def pleasant (n : Nat) (z : Unit ⊕ (Int × Affect)) :=
  n = 0 ∧ (z = .inl () ∨ z = .inr (1,III.forecast true))

theorem hopeAlone :
    III.anticipation forecast (true,false) 1 true pleasant 1 (fun _ => True) ∧
    ¬ III.anticipation forecast (true,false) 1 false pleasant 1 (fun _ => True) ∧
    goodInItself (positive 2) ∧ ¬ attends forecast (true,false) (positive 2) := by
  have both := (III.alternatives _ _ true).mp doubt
  refine ⟨⟨by decide,(III.featureHistory _ _ _ _).1.mpr
    ⟨(),0,trivial,by decide,⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩,both⟩,fun feared => ?_,
    fun a _ small => ?_,fun test => Nat.lt_irrefl _ (test.2 both.2)⟩
  · obtain ⟨_,_,_,_,_,_,hit⟩ := (III.featureHistory _ _ _ _).1.mp feared.2.1
    rcases hit with impossible | conflict
    · cases impossible
    · cases conflict
  · simp [positive,worth] at small ⊢
    omega

theorem netBenefit :
    mixed ⟨2,1⟩ ∧ ¬ goodInItself ⟨2,1⟩ ∧ 0 < worth ⟨2,1⟩ := by
  have result := feltAlternatives _ _ _ _ _ _ _ hopeAlone.1 ⟨2,1⟩
    ⟨fun _ => by decide,fun _ => by decide⟩
  exact ⟨result.1,result.2.1,by decide⟩

end Ethica.Proofs.IV.ReasonTests

namespace Ethica.Proofs.V.InsightTests

open III.StrivingTests IV.ReasonTests

def survival (relevant : Bool) : II.Judgment TestCase Bool Bool where
  signal := if relevant then left else right
  reality := left
  interpret b := if relevant then b else false
  supported s := by
    cases relevant
    · exact ⟨(false,s.2),rfl,rfl⟩
    · exact ⟨s,rfl,rfl⟩

theorem strictFear :
    IV.extendsPower (fears (F := Unit) (survival true) (true,false))
      (fears forecast (true,false)) ∧
    IV.extendsPower (exposed left (true,false)) (exposed IV.ReasonTests.silent (true,false)) ∧
    ∀ r : Reminder Unit, ¬ fears (survival true) (true,false) r := by
  have clear : II.ClearAt (survival true) (true,false) := fun _ => id
  have result := p38 () forecast (survival true) (true,false) rfl (fun _ _ _ => rfl)
  exact ⟨result.2.1.mpr ⟨doubt,clear⟩,(result.2.2.2.2 doubt clear).2,fun _ => III.certain _ _ clear _ _ _ _ _⟩

theorem unrelatedGain :
    StrictGain forecast.signal (survival false).signal ∧
    fears (F := Unit) (survival false) (true,false) = fears forecast (true,false) ∧
    ∃ r : Reminder Unit, fears (survival false) (true,false) r := by
  have same : fears (F := Unit) (survival false) (true,false) = fears forecast (true,false) := by
    funext r
    apply propext
    refine ⟨(p38 () forecast (survival false) _ rfl (fun _ _ _ => rfl)).1 r,fun earlier =>
      ⟨earlier.1,earlier.2.1,⟨(false,false),rfl,rfl⟩,⟨(true,false),rfl,rfl⟩⟩⟩
  obtain ⟨_,r,yes,_⟩ := strictFear.1
  exact ⟨⟨fun _ _ _ => rfl,fun back =>
    Bool.false_ne_true (back (false,false) (false,true) rfl)⟩,same,r,Eq.mpr (congrFun same r) yes⟩

end Ethica.Proofs.V.InsightTests
