import Ethica.Proofs.ImageCessation
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.III.ImageCessationTests

open II Imagery Coactivation ImageTrials DispositionTests ImageTests ImageCessation

/-- The later token excludes 4 only if it carries the mark of 10.
Both the initial encounter and the available cue are fixed. -/
def against (strength z x : Nat) := z = 9 ∧ x = 4 ∧ ink strength 10 z 10

theorem initial (s : Nat) : presents d 3 (ink s 4) (against s) 0 6 0 4 := by
  have clear : ¬ veto d 3 (against s) 0 4 := by
    rintro ⟨_,ev,rfl,_⟩
    exact (by decide : (9 : Nat) ≠ 6) ((eventIff 0 9).mp ev)
  exact (II.p17 d ground reg (hit 4 (.inl rfl)) (.inr rfl) ⟨4,rfl,.inl rfl⟩
    (Nat.le_refl _) clear).mpr fun _ key => ⟨6,(hit 4 (.inl rfl)).1,key⟩

theorem strong :
    ¬ frame.holds (d.date 1) 10 ∧
    presents d 3 (ink 2 10) (against 2) 0 6 1 10 ∧
    covered d 3 (ink 2 4) 6 1 ∧
    veto d 3 (against 2) 1 4 ∧ ¬ presents d 3 (ink 2 4) (against 2) 0 6 1 4 := by
  have input : recorded d account 3 (imprint meeting 2) (ink 2) 0 :=
    fun x met => ⟨6,hit x met.2,fun _ => ⟨fun m => m.1,fun eq => ⟨eq,.inl rfl⟩⟩⟩
  have link : coupled d 3 (imprint meeting 2) (ink 2) 1 4 :=
    fun _ _ _ key out => ⟨9,(eventIff _ _).mpr rfl,key,.inr ⟨rfl,.inr out⟩⟩
  have clear : ¬ veto d 3 (against 2) 1 10 := by
    rintro ⟨_,_,_,bad,_⟩
    cases bad
  obtain ⟨⟨z,met,seen⟩,stop,gone4,_⟩ := byMemory d ground reg (imprint meeting 2)
    (by decide : 0 < 0+1) ⟨rfl,.inl (rfl : 4 = 4)⟩ input
    (fun _ => ⟨fun m => m.1,fun eq => ⟨eq,.inl rfl⟩⟩)
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => id) link (trigger 2) ⟨rfl,.inr rfl⟩ clear
    ⟨10,rfl,fun z ev key => ⟨(eventIff _ _).mp ev,rfl,key⟩⟩ (initial 2)
  have eq : z = 6 := (eventIff 0 z).mp met.1
  exact ⟨gone _ (by decide) _ (.inr rfl),eq ▸ seen,
    (II.p17 d ground reg (hit 4 (.inl rfl)) (.inr rfl) ⟨4,rfl,.inl rfl⟩
      (by decide : 0 ≤ 1) (ImageTests.clear _ _)).mp (trigger 2),stop,gone4⟩

theorem weakTrace :
    ¬ veto d 3 (against 1) 1 4 ∧ presents d 3 (ink 1 4) (against 1) 0 6 1 4 := by
  have clear : ¬ veto d 3 (against 1) 1 4 := by
    rintro ⟨_,ev,rfl,_,key⟩
    apply weak.2
    apply (II.p17 d ground reg (hit 10 (.inr rfl)) (.inr rfl)
      ⟨10,rfl,.inl rfl⟩ (by decide : 0 ≤ 1) (ImageTests.clear _ _)).mpr
    rintro _ ⟨rfl,_⟩
    exact ⟨9,ev,key⟩
  refine ⟨clear,(II.p17 d ground reg (hit 4 (.inl rfl)) (.inr rfl)
    ⟨4,rfl,.inl rfl⟩ (by decide : 0 ≤ 1) clear).mpr ?_⟩
  rintro _ ⟨rfl,_⟩
  exact ⟨9,(eventIff _ _).mpr rfl,rfl,.inr ⟨rfl,.inl rfl⟩⟩

end Ethica.Proofs.III.ImageCessationTests
