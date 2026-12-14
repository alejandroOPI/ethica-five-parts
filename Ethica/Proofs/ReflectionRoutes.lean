import Ethica.Proofs.EnjoyingPower
import Ethica.Proofs.SupportForImages

namespace Ethica.Proofs.III.EnjoyingPower.Panel

open I II PartII HelpfulImage PowerVariation

variable {X A W B C : Type} {f : Frame X A W} {r : CausalAccount f}
  {Y L U R : Type} {g : Frame Y L U} {j : Ideas g} {p : Observer j R}
  {run : Trials p Nat} {rules : CausalAccount g} {panel : Y → Prop}
  {body : X} (q : Panel body run rules panel) {w : W}
  {old : W → B} {fine : W → C} {s t : Nat}

/-- Keep the other inputs to each actually working response.
The compared input can differ between responses. Nothing is
required of a rule which has failed on both occasions. -/
def matching (s t : Nat) :=
  ∀ y, q.acts s y → apart rules (run.date s) (run.date t) (q.guide y) y

theorem matched {x : Y} (same : ∀ y, panel y → q.guide y = x)
    (down : control (atTime run t) (atTime run s) rules panel x) :
    q.matching s t := by
  rintro y ⟨test,_,hit⟩
  rw [same _ test]
  exact (down () _ test (occurs hit)).choose_spec.1

theorem independent {y : Y} (test : panel y) (bypass : q.bypass s y) :
    q.acts s y := by
  obtain ⟨req,law,_,use⟩ := bypass
  exact ⟨test,(),req,law,q.need _ test _ law,use⟩

/-- On a refinement all the former abilities survive, including
ones whose actual rules ignore what the agent just learned. -/
theorem retained (before : q.tracks r w old s) (after : q.tracks r w fine t)
    (down : q.matching s t) (keep : ∀ v, fine w = fine v → old w = old v) :
    ∀ y, q.acts s y → q.acts t y := by
  intro y act
  have other := down _ act
  obtain ⟨test,_,req,law,own,use⟩ := act
  refine ⟨test,(),req,law,own,fun z key => ?_⟩
  by_cases eq : z = q.guide y
  · subst z
    exact (after _ test).mpr (fun v ev => (before _ test).mp (use _ key) v (keep v ev))
  exact other z eq (use _ key)

/-- When the later working rules are controlled, a new exercise
requires a newly known contribution even without refinement.
For the converse only this response must be prepared. -/
theorem newIff (before : q.tracks r w old s) (after : q.tracks r w fine t)
    (up : q.matching t s) (y : Y) :
    new (q.acts s) (q.acts t) y ↔ panel y ∧ q.ready t y ∧ ¬ q.bypass s y ∧
      new (affirmed r body old w) (affirmed r body fine w) (q.read y) := by
  constructor
  · rintro ⟨now,missing⟩
    have other := up _ now
    obtain ⟨test,_,req,law,own,use⟩ := now
    have absent : ¬ rules.exerts (run.date s) (q.guide y) y := by
      intro active
      refine missing ⟨test,(),req,law,own,fun z key => ?_⟩
      by_cases eq : z = q.guide y
      · exact eq.symm ▸ active
      exact other z eq (use _ key)
    have key : req (q.guide y) := Classical.byContradiction fun no =>
      missing ⟨test,(),req,law,own,fun z mem =>
        other z (fun eq => no (eq ▸ mem)) (use _ mem)⟩
    have yes := (after _ test).mp (use _ key)
    have no := mt (before _ test).mpr absent
    rw [q.subject] at yes no
    exact ⟨test,⟨req,law,key,fun z mem _ => use _ mem⟩,
      fun free => missing (q.independent test free),yes,no⟩
  rintro ⟨test,route,only,yes,no⟩
  exact ⟨q.actsOf after test route yes,fun hit => no (q.knowsOf before hit only)⟩

/-- An exact threshold without global readiness, a ban on
alternative routes, or a bound on the later repertoire. -/
theorem improvement (first : TrialsOfPower (atTime run s) rules panel)
    (last : TrialsOfPower (atTime run t) rules panel)
    (before : q.tracks r w old s) (after : q.tracks r w fine t)
    (down : q.matching s t) (up : q.matching t s)
    (keep : ∀ v, fine w = fine v → old w = old v)
    {k : Nat} (start : Capacity (q.thinks s) k) :
    moreWays (q.thinks s) (q.thinks t) ↔
      ∃ y, panel y ∧ q.ready t y ∧ ¬ q.bypass s y ∧
        new (affirmed r body old w) (affirmed r body fine w) (q.read y) := by
  have same : moreWays (q.acts s) (q.acts t) ↔ moreWays (q.thinks s) (q.thinks t) := by
    simp only [acts,thinks,moreWays,thresholds q.ground q.need first,thresholds q.ground q.need last]
  rw [← same,← exists_congr (q.newIff before after up)]
  refine ⟨SupportForImages.witness,?_⟩
  rintro ⟨y,hit,miss⟩
  refine ⟨k+1,adjoinMovement ((thresholds q.ground q.need first k).mpr start.1)
    (q.retained before after down keep) hit miss,fun many => ?_⟩
  exact Nat.not_succ_le_self _ (start.2 _ ((thresholds q.ground q.need first _).mp many))

end Ethica.Proofs.III.EnjoyingPower.Panel
