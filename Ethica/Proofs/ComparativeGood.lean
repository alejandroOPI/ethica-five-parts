import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.IV

open I II III III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.ActiveJoy III.KindsOfAffect ConsciousValue

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) (m : c.Means) {s t k : Nat}

namespace ComparativeGood

/-- Relative to a common starting point, retain every gain and incur
only losses the alternative also incurs. At least one inclusion is strict.
The two disjuncts distinguish gaining more from losing less. -/
def advantage (base left right : X → Prop) :=
  (∀ e, new base left e → new base right e) ∧
  (∀ e, new right base e → new left base e) ∧
  ((∃ e, new base right e ∧ ¬ new base left e) ∨
   (∃ e, new left base e ∧ ¬ new right base e))

/-- Changing the reference can change which disjunct supplies the
reason. The comparison of the two available outcomes is invariant. -/
theorem relative (base left right : X → Prop) :
    advantage base left right ↔ (∀ e, left e → right e) ∧ ∃ e, new left right e := by
  constructor
  · rintro ⟨gains,losses,extra | saved⟩
    all_goals
      refine ⟨fun e hit => ?_,?_⟩
      · by_cases prior : base e
        · exact Classical.byContradiction fun no => (losses e ⟨prior,no⟩).2 hit
        exact (gains e ⟨hit,prior⟩).1
    · obtain ⟨e,⟨yes,no⟩,absent⟩ := extra
      exact ⟨e,yes,fun old => absent ⟨old,no⟩⟩
    obtain ⟨e,⟨yes,no⟩,absent⟩ := saved
    exact ⟨e,Classical.byContradiction (fun off => absent ⟨yes,off⟩),no⟩
  rintro ⟨keep,e,yes,no⟩
  refine ⟨fun a gain => ⟨keep a gain.1,gain.2⟩,
    fun a loss => ⟨loss.1,mt (keep a) loss.2⟩,?_⟩
  by_cases prior : base e
  · exact .inr ⟨e,⟨prior,no⟩,fun lost => lost.2 yes⟩
  exact .inl ⟨e,⟨yes,prior⟩,fun gain => no gain.1⟩

/-- A direct motive is a conscious affirmative request on a route
whose causal account is settled. The operation must make a difference
in the plan. No ranking or exclusion of the rival enters this test. -/
def direct (s t : Nat) (u : X) :=
  ∃ e, panel e ∧ c.calls s t true e ∧ active c t e ∧ c.useful m e ∧ m.move (c.wire e) = u

theorem routeIff (first : c.Trial s) (last : c.Trial t) (u : X) :
    direct c m s t u ↔ ∃ e, new (body d r panel s) (body d r panel t) e ∧
      active c t e ∧ c.useful m e ∧ m.move (c.wire e) = u := by
  constructor
  · rintro ⟨e,key,ask,rest⟩
    exact ⟨e,(c.callsIff first last key).mp ask,rest⟩
  rintro ⟨e,gain,rest⟩
  exact ⟨e,gain.1.1,(c.callsIff first last gain.1.1).mpr gain,rest⟩

/-- IV.63C on the reverse comparison. The negative answer can
be conscious even though its particular causal origin is hidden. -/
theorem indirect (first : c.Trial s) (last : c.Trial t) {e : X}
    (key : panel e) (ask : c.calls s t true e)
    (hidden : ActiveLimit.alternatives c s e) :
    c.calls t s false e ∧ ¬ active c s e := by
  have loss : thoughts d r panel t s false e := by
    rw [parallelChange c.ground c.need last.power first.power]
    exact (c.callsIff first last key).mp ask
  have result := ActiveLimit.declined c last first loss hidden
  exact ⟨result.1,result.2.2⟩

/-- The preferred outcome is the endpoint of an active joy and
a wanted operation. The reverse comparison has no affirmative
request, even if the plan for it is changed. -/
def follows (s t : Nat) :=
  certain c s t ∧
  (∃ e, ActiveJoy.joint c s t e ∧ freshInput c s t e ∧
    direct c m s t (m.move (c.wire e)) ∧ c.wants m s t true (m.move (c.wire e))) ∧
  (∀ (p : c.Means) u, ¬ c.wants p t s true u) ∧
  (∀ e, panel e → c.calls s t true e →
    c.calls t s false e ∧ (ActiveLimit.alternatives c s e → ¬ active c s e))

/-- A diagnostic plan. Every wire controls the same one available
condition. This tests for a reverse call without assuming that the
agent's actual plan can act on every exercise. -/
def probe (a : X) : c.Means where
  move _ := a
  plan := { operations := fun _ => True, key := id, background := fun _ _ => False,
            rule := fun _ req => req = (· = a) }

theorem canTest (a : X) : c.useful (probe c a) a := by
  refine ⟨trivial,⟨_,rfl,fun _ mem diff => (diff mem).elim⟩,?_⟩
  rintro _ rfl _
  rfl

/-- Exact conditions for direct pursuit with no affirmative rival
under any plan. One usable active route suffices. The bound on
the smaller repertoire is needed to infer a strict finite test. -/
theorem criterion (base : X → Prop) (first : c.Trial s) (last : c.Trial t)
    (bounded : Capacity (body d r panel s) k) :
    follows c m s t ↔ advantage base (body d r panel s) (body d r panel t) ∧
      ∃ e, new (body d r panel s) (body d r panel t) e ∧ active c t e ∧ c.useful m e := by
  constructor
  · rintro ⟨_,⟨_,_,_,go,_⟩,none,_⟩
    obtain ⟨e,gain,act,means,_⟩ := (routeIff c m first last _).mp go
    refine ⟨(relative _ _ _).mpr ⟨?_,e,gain⟩,e,gain,act,means⟩
    intro a hit
    exact Classical.byContradiction fun off => none (probe c a) a
      ((c.wantsIff _ last first a).mpr ⟨a,⟨hit,off⟩,canTest c a,rfl⟩)
  rintro ⟨rank,e,gain,act,means⟩
  have keep := ((relative _ _ _).mp rank).1
  have more : moreWays (body d r panel s) (body d r panel t) :=
    ⟨k+1,adjoinMovement bounded.1 keep gain.1 gain.2,
      fun fit => Nat.not_succ_le_self k (bounded.2 _ fit)⟩
  have joy : moreWays (mind d r panel s) (mind d r panel t) := by
    simpa only [body,mind,moreWays,thresholds c.ground c.need first.power,
      thresholds c.ground c.need last.power] using more
  have thought : thoughts d r panel s t true e := by
    rw [parallelChange c.ground c.need first.power last.power]
    exact gain
  obtain ⟨ask,iff⟩ := ActiveJoy.request c first last joy gain thought
  have both := iff.mpr act
  refine ⟨(comparison c first last).mpr more,
    ⟨e,both,contributor c both,⟨e,gain.1.1,ask,act,means,rfl⟩,
      (c.wantsIff m first last _).mpr ⟨e,gain,means,rfl⟩⟩,?_,
    fun _ key hit => ⟨⟨hit.2,hit.1⟩,fun hidden => (indirect c first last key hit hidden).2⟩⟩
  intro p u want
  obtain ⟨a,back,_⟩ := (c.wantsIff p last first _).mp want
  exact back.2 (keep a back.1)

end ComparativeGood

open ComparativeGood

/-- IV.65. Compare the changes from a common reference, then
evaluate the opportunity against the foregone alternative. -/
theorem goods65 {base : X → Prop} (first : c.Trial s) (last : c.Trial t)
    (bounded : Capacity (body d r panel s) k)
    (rank : advantage base (body d r panel s) (body d r panel t))
    (access : ∀ v, o.view (i.idea o.subject) (d.date t) = o.view (i.idea o.subject) v →
      d.date t = v)
    (means : ∀ e, new (body d r panel s) (body d r panel t) e → c.useful m e) :
    follows c m s t := by
  obtain ⟨e,gain⟩ := ((relative _ _ _).mp rank).2
  exact (criterion c m base first last bounded).mpr
    ⟨rank,e,gain,exactView c t e access,means e gain⟩

namespace ComparativeGoodTests

open III.StrengthOfDesireTests
open III.HelpfulImageTests (account)

abbrev outcome (n : Nat) := body HelpfulImageTests.d account HelpfulImageTests.panel n

/-- Gain 5 versus gain 5 and 6. -/
theorem benefits : advantage (outcome 4) (outcome 3) (outcome 2) := by
  refine ⟨fun e hit => ⟨grow32 e hit.1,hit.2⟩,fun e loss => (at4 e loss.1).elim,
    .inl ⟨6,⟨(at2 _).mpr (.inr rfl),at4 _⟩,?_⟩⟩
  exact fun hit => (by decide : (6 : Nat) ≠ 5) ((at3 _).mp hit.1)

/-- Lose 5 and 6 versus lose just 6. -/
theorem burdens : advantage (outcome 2) (outcome 4) (outcome 3) := by
  refine ⟨fun e hit => (at4 e hit.1).elim,fun e loss => ⟨loss.1,at4 e⟩,
    .inr ⟨5,⟨(at2 _).mpr (.inl rfl),at4 _⟩,?_⟩⟩
  exact fun lost => lost.2 ((at3 _).mpr rfl)

theorem larger : follows circuit (means false) 3 2 :=
  goods65 circuit _ (good 3 (by decide)) (good 2 (by decide)) cap3 benefits
    (fun _ eq => eq) (fun e _ => useful false e)

theorem smaller : follows circuit (means false) 4 3 :=
  goods65 circuit _ (good 4 (by decide)) (good 3 (by decide)) cap4 burdens
    (fun _ eq => eq) (fun e _ => useful false e)

/-- The same operations are available but a second sufficient rule
can bypass the key. Even the certainty and active joy persist. -/
def bypassed : circuit.Means :=
  { means false with plan := { (means false).plan with
      rule := fun e req => (means false).plan.rule e req ∨ req = fun _ => False } }

theorem bypass : certain circuit 3 2 ∧ (∃ e, ActiveJoy.joint circuit 3 2 e) ∧
    ¬ follows circuit bypassed 3 2 ∧ ∀ u, ¬ circuit.wants bypassed 3 2 true u := by
  obtain ⟨known,⟨e,joy,_⟩,_⟩ := larger
  have none (u) : ¬ circuit.wants bypassed 3 2 true u := by
    rintro ⟨a,_,_,_,_,_,no⟩
    exact no ⟨_,.inr rfl,fun _ bad => bad.elim⟩
  exact ⟨known,⟨e,joy⟩,fun ⟨_,⟨_,_,_,_,want⟩,_⟩ => none _ want,none⟩

/-- The same intermediate outcome is pursued as a lesser harm
and passed over as a lesser benefit. Identify the actions. -/
theorem reversal :
    direct circuit (means false) 4 3 7 ∧ ¬ circuit.wants (means false) 2 3 true 7 ∧
    direct circuit (means false) 3 2 8 := by
  refine ⟨(ComparativeGood.routeIff circuit (means false) (good 4 (by decide)) (good 3 (by decide)) _).mpr
    ⟨5,⟨(at3 _).mpr rfl,at4 _⟩,exactView _ _ _ (fun _ eq => eq),useful false _,rfl⟩,
    larger.2.2.1 _ _,(ComparativeGood.routeIff circuit (means false) (good 3 (by decide)) (good 2 (by decide)) _).mpr
    ⟨6,⟨(at2 _).mpr (.inr rfl),?_⟩,exactView _ _ _ (fun _ eq => eq),useful false _,rfl⟩⟩
  exact fun yes => (by decide : (6 : Nat) ≠ 5) ((at3 _).mp yes)

/-- A reverse call need not be passive. The same positive
comparison survives with a fully informative view at the loss. -/
theorem reverseClear : follows circuit (means false) 3 2 ∧
    circuit.calls 2 3 false 6 ∧ active circuit 3 6 ∧ ¬ ActiveLimit.alternatives circuit 3 6 :=
  ⟨larger,ActiveLimitTests.Clear.unsettledPremise.2.2⟩

theorem reverseHidden :
    ActiveLimitTests.circuit.calls 0 1 false 6 ∧ ¬ active ActiveLimitTests.circuit 1 6 :=
  indirect ActiveLimitTests.circuit (ActiveLimitTests.good 1) (ActiveLimitTests.good 0)
    rfl ActiveLimitTests.contrast.1.2.2.1 (ActiveLimitTests.ways 1)

end ComparativeGoodTests
end Ethica.Proofs.IV
