import Ethica.Proofs.PerfectionTests
import Ethica.Proofs.Growth

namespace Ethica.Proofs.V.ReportTests

open I I.GrowthTests PerfectionTests

/-- Retain the exact same underlying frame and the same richer
subject throughout both tests. Only expression varies. -/
def overlapping : Production model where
  express := shared
  articulate := sharedProduction.articulate
  efficacy _ _ _ sub _ _ := Or.inl (Witness.only sub)

theorem sharedContrasts :
    FiniteGrowth overlapping.express ∧ ¬ Distinctive overlapping.express ∧
    isolates (occupied overlapping 0) ∧ isolates (presented overlapping 0) ∧
    (∀ x y, comparisons (f := model) (presented overlapping 0) model.has x y) ∧
    (∀ x y, comparisons (f := model) (occupied overlapping 0) model.has x y) := by
  have change : isolates (occupied overlapping 0) := by
    intro a
    have eq (x b) : occupied overlapping 0 x b ↔ shared x b := extentIff _ source b x
    refine ⟨0,2^a,(eq _ _).mpr (above _ _ (by omega)),?_,fun b ne => ?_⟩
    · rw [eq]
      simp [shared]
    · apply propext
      rw [eq,eq]
      simp [shared,Ne.symm ne]
  have sep : isolates (presented overlapping 0) := by
    intro a
    obtain ⟨x,y,yes,no,same⟩ := change a
    exact ⟨some x,some y,yes,no,same⟩
  obtain ⟨g,r,_,all⟩ := p40 overlapping foundations
    (fun _ root => (Witness.only root.1.1.1).symm ▸ sep) model.has Eq
    (directPerception model.has noIncrease.2.1) eqDistinguishes
  rw [Witness.only r.1.1.1] at all
  exact ⟨sharedGrowth,fun unique => GrowthTests.overlap.2.2.2.2 ((recoverProfile _).mpr unique),
    change,sep,all,compareEffects _ _ noIncrease.2.1
      (fun x a => (readsAspect _ change (model.has x) a).mp)⟩

/-- For x, also withhold attribute x+1. Among all positive labels
this is the greatest omission, so the remaining labels determine
the entire presentation, including its answer about attribute 0. -/
def coded : Production model where
  express x a := shared x a ∧ a ≠ x+1
  articulate x _ _ _ := ⟨x+2,above _ _ (by omega),by omega⟩
  efficacy _ _ _ sub _ _ := Or.inl (Witness.only sub)

theorem codedGrowth : FiniteGrowth coded.express := by
  apply (freshIff _).mpr
  intro xs a fresh
  let x := mask ((a+2) :: xs)
  have high : a < x := by
    have marked : ¬ shared x (a+2) := fun h =>
      (unmarked ((a+2) :: xs) _).mp h (by simp)
    exact Nat.lt_of_not_ge (fun low => marked (above _ _ (by omega)))
  refine ⟨x,⟨(unmarked _ _).mpr ?_,by omega⟩,fun b old h =>
    (unmarked _ _).mp h.1 (List.mem_cons_of_mem _ old)⟩
  simpa using fresh

def observation := register (presented coded 0) (model.has 1)

theorem readsCode : Function.Injective observation := by
  have high (x a : Nat) (yes : x+1 < a) : observation (some x) a :=
    ⟨Or.inr (Or.inl ⟨rfl,by omega⟩),(extentIff coded source a x).mpr
      ⟨above x a (by omega),by omega⟩⟩
  have diff (x y : Nat) (lt : x < y) (same : observation (some x) = observation (some y)) :
      False := by
    have bad := Eq.mp (congrFun same (y+1)) (high x _ (by omega))
    exact bad.2.2.1.2 rfl
  intro s t same
  cases s <;> cases t
  · rfl
  · rename_i y
    exact False.elim (Eq.mpr (congrFun same (y+2)) (high y _ (by omega))).2
  · rename_i x
    exact False.elim (Eq.mp (congrFun same (x+2)) (high x _ (by omega))).2
  · rename_i x y
    have eq := Nat.le_antisymm (Nat.le_of_not_gt (fun gt => diff y x gt same.symm))
      (Nat.le_of_not_gt (fun gt => diff x y gt same))
    exact congrArg some eq

theorem growthInsufficient :
    Ground model ∧ FiniteGrowth coded.express ∧
    PartI.Reality.Enriches (model.has 1) (model.has 0) ∧
    (∀ q, activity observation q) ∧ ¬ isolates (presented coded 0) ∧
    ¬ comparisons (f := model) (presented coded 0) model.has 1 0 := by
  have all (q) : activity observation q :=
    (activityIff _ _).mpr (fun _ _ eq => congrArg q (readsCode eq))
  refine ⟨foundations,codedGrowth,richer,all,?_,?_⟩
  · intro sep
    have yes := (readsAspect _ sep (model.has 1) 0).mp (all _)
    rw [nature] at yes
    omega
  · intro claims
    obtain ⟨_,q,_,lost⟩ := claims.1.mp richer
    exact lost (all q)

end Ethica.Proofs.V.ReportTests
