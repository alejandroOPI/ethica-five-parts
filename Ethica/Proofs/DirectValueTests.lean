import Ethica.Proofs.DirectValue
import Ethica.Proofs.WiderCapacityTests
import Ethica.Proofs.ConsciousValueTests

namespace Ethica.Proofs.IV.DirectValueTests

open I II III III.PowerVariation III.HelpfulImageTests II.BodilyDispositions
open III.StrengthOfDesireTests (more32)
open WiderCapacity

def present (y : Nat) (w : HelpfulImageTests.World) := frame.holds w y

theorem keep (e : Nat) (hit : repertoire (day 3).event 1 e) :
    repertoire (day 2).event 1 e := by
  obtain ⟨s,old⟩ := hit
  refine ⟨(),old.1,old.2.1,?_⟩
  obtain ⟨_,rfl|rfl|rfl|rfl|rfl,on⟩ := old
  all_goals simp_all [stage,pattern,live]

theorem benefit :
    increase (day 3) (day 2) 1 present ∧ ¬ increase (day 2) (day 3) 1 present :=
  DirectValue.gain ground need (power 3) (power 2) more32 keep

theorem cause :
    DirectValue.improves (day 3) (day 2) panel ∧
    new (thinking (day 3) account panel) (thinking (day 2) account panel) 16 ∧
    PowerVariation.decisive account (d.date 2) (d.date 3) 4 6 ∧
    PowerVariation.decisive account (d.date 2) (d.date 3) 14 16 := by
  apply DirectValue.assisted ground need (power 3) (power 2) ConsciousValueTests.controlled
  exact ⟨(StrengthOfDesireTests.at2 _).mpr (.inr rfl),
    mt (StrengthOfDesireTests.at3 _).mp (by decide)⟩

theorem onlyFive (y : Nat) (seen : (day 0).bodily o.subject y) : y = 15 := by
  obtain ⟨e,hit,rfl⟩ := ((day 0).imageIff ground (power 0).reg y).mp seen
  obtain rfl := (WiderCapacityTests.baseline e).mp hit
  rfl

theorem four : (day 4).bodily o.subject 14 :=
  ((day 4).imageIff ground (power 4).reg 14).mpr
    ⟨4,⟨(),rfl,.inr (.inl rfl),.inr (.inr rfl)⟩,rfl⟩

theorem seven : (day 4).bodily o.subject 17 :=
  ((day 4).imageIff ground (power 4).reg 17).mpr
    ⟨7,⟨(),rfl,.inr (.inr (.inl rfl)),rfl⟩,rfl⟩

/-- From fatigue to baseline, action 5 returns. The old
perception of 4 could distinguish idle recall from baseline.
The remaining evidence cannot do this even for a live subject. -/
theorem collateral :
    moreWays (thinking (day 4) account panel) (thinking (day 0) account panel) ∧
    DirectValue.improves (day 4) (day 0) panel ∧
    ¬ DirectValue.worsens (day 4) (day 0) panel ∧
    ¬ increase (day 4) (day 0) o.subject present := by
  have joy := variety.2.2.2.2
  obtain ⟨_,good,safe,_⟩ := p41 ground need (power 4) (power 0) joy
  refine ⟨joy,good,safe,fun more => ?_⟩
  have old := (DirectValue.wholeIff present (d.date 0)).mp more |>.1 (d.date 3) (d.date 0)
  have same : DirectValue.agree (day 0) present (d.date 3) (d.date 0) := by
    intro y seen
    obtain rfl := onlyFive y seen
    exact propext (iff_of_true ⟨rfl,by decide⟩ ⟨rfl,by decide⟩)
  have eq : pattern .idle = pattern .base := old same _ four
  exact (by unfold pattern; decide : ¬ pattern .base) (eq.mp (.inr (.inl rfl)))

/-- Restrict attention to histories in which the subject is
present. The lost fatigue signal now determines exactly when
5 is available. The comparison of the whole actually reverses. -/
def alive (y : Nat) (s : Scene) := present y (true,s)

theorem reversal :
    moreWays (thinking (day 4) account panel) (thinking (day 0) account panel) ∧
    increase (DirectValue.common (day 4) (day 0)) (DirectValue.enlarged (day 4) (day 0) panel)
      o.subject alive ∧
    increase (day 0) (day 4) o.subject alive ∧
    ¬ increase (day 4) (day 0) o.subject alive := by
  have win : increase (day 0) (day 4) o.subject alive := by
    rw [DirectValue.wholeIff alive .base]
    refine ⟨?_,.idle,.base,?_,?_⟩
    · intro u v same y seen
      obtain rfl := onlyFive y seen
      have eq : (u = Scene.fatigue) = (v = Scene.fatigue) := same 17 seven
      change (true = true ∧ u ≠ .fatigue) = (true = true ∧ v ≠ .fatigue)
      exact propext (and_congr Iff.rfl (not_congr eq.to_iff))
    · intro y seen
      obtain rfl := onlyFive y seen
      exact propext (iff_of_true ⟨rfl,by decide⟩ ⟨rfl,by decide⟩)
    intro same
    have eq : pattern .idle = pattern .base := same _ four
    exact (by unfold pattern; decide : ¬ pattern .base) (eq.mp (.inr (.inl rfl)))
  obtain ⟨q,yes,no⟩ := win.2
  have direct := DirectValue.casesIff (fun s => (true,s)) .fatigue .base ground need
    (power 4) (power 0) rfl rfl
  exact ⟨collateral.1,direct.mpr ((DirectValue.directIff ground need
    (power 4) (power 0)).mp collateral.2.1),win,fun rev => no (rev.1 q yes)⟩

end Ethica.Proofs.IV.DirectValueTests
