import Ethica.Proofs.ActiveJoy
import Ethica.Proofs.RationalSources

namespace Ethica.Proofs.IV

open I II III II.ConsequentIdeas II.IdeaEvents III.OriginOfAction III.ActiveJoy
open III.EnjoyingPower III.PowerVariation III.StrengthOfDesire RationalSources

variable {X A W O J F B : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {s t k l : Nat} {stock : J → W → F} {y : X}

namespace RationalContentment

variable (q : Panel o.subject d r panel)

abbrev explanation (c : Circuit d r panel) (y : X) :=
  OriginOfAction.account c.t c.m (i.idea o.subject) (c.wire y)

/-- A fixed basis of common notions must reveal the inputs to
the very exercise counted in the joy. The bare answer alone
need not reveal these inputs. -/
def sources (c : Circuit d r panel) (stock : J → W → F) :=
  ∀ y, panel y → ∀ z j, c.m.uses (z,j) (i.idea o.subject,c.wire y) →
    From stock (value c.t c.m z j)

theorem rational (basis : ∀ j, Reason (d.during t) (stock j))
    (law : sources c stock) (check : panel y) :
    From stock (explanation c y) ∧ Reason (d.during t) (explanation c y) ∧
    active c t y ∧
    ∀ n, c.view.knowsAgain (fun w => explanation c y (d.date t) = explanation c y w)
      n (d.date t) := by
  have path : From stock (explanation c y) := by
    apply (globalTest c.ground c.op stock (d.date t)).mpr
    intro w z j used v same
    obtain ⟨decode,rule⟩ := factor.mp (law y check z j used)
    exact (rule w).symm.trans ((congrArg decode same).trans (rule v))
  have route := origin basis path
  refine ⟨path,route,route.settled,fun n => ?_⟩
  exact (Certainty.reflectionIff c.view (fun _ => explanation c y (d.date t))
    (explanation c y) n _).mpr ⟨rfl,route.settled⟩

/-- Compare contemplations of the same occasion t. The
question is whether the agent contributes to the tested effect.
A losing view may nevertheless distinguish other matters. -/
def full (t : Nat) (signal : W → B) :=
  ∀ y, panel y → input r (d.date t) o.subject (q.read y) →
    affirmed r o.subject signal (d.date t) (q.read y)

def guided (c : Circuit d r panel) (t : Nat) (signal : W → B) :=
  ∀ y, panel y → Profiles.Settled signal (explanation c y) (d.date t)

def detects (c : Circuit d r panel) (t : Nat) :=
  ∀ v, (∀ y, panel y → input r (d.date t) o.subject (q.read y) →
      input r v o.subject (q.read y)) →
    ∀ y, panel y → explanation c y (d.date t) = explanation c y v

/-- How strong is "only"? Every view answering all the positive
questions settles the causal explanations exactly when those
positive contributions jointly distinguish the relevant inputs. -/
theorem exclusiveIff :
    (∀ {D : Type} (signal : W → D), full q t signal → guided c t signal) ↔
      detects q c t := by
  constructor
  · intro all v still
    let signal := fun w => ∀ y, panel y → input r (d.date t) o.subject (q.read y) →
      input r w o.subject (q.read y)
    have yes : signal (d.date t) := fun _ _ hit => hit
    have complete : full q t signal :=
      fun y check hit _ same => (same.mp yes) y check hit
    exact fun y check => all signal complete _ check v (propext (iff_of_true yes still))
  exact fun condition _ signal complete y check v same =>
    condition v (fun z ok hit => complete z ok hit v same) y check

/-- If the agent understands the sources of its own exercise
and they suffice to settle its positive contribution, grounding
the response in those sources loses no affirmative answers. -/
theorem tracks (basis : ∀ j, Reason (d.during t) (stock j)) (law : sources c stock)
    (test : q.tracks r (d.date t) id t)
    (reads : ∀ y, panel y → input r (d.date t) o.subject (q.read y) →
      ∀ w, (∀ z, panel z → explanation c z (d.date t) = explanation c z w) →
        input r w o.subject (q.read y)) :
    q.tracks r (d.date t) (readings stock) t := by
  intro y check
  rw [test y check,q.subject]
  constructor
  · intro yes v same
    apply reads y check (yes _ rfl)
    intro z ok
    obtain ⟨decode,rule⟩ := factor.mp (rational basis law ok).1
    exact (rule _).symm.trans ((congrArg decode same).trans (rule v))
  exact fun yes v eq => yes v (congrArg (readings stock) eq)

theorem count (trial : c.Trial s) (number : Capacity (q.thinks s) k) :
    Capacity (q.acts s) k :=
  ⟨(thresholds c.ground c.need trial.power _).mpr number.1,
    fun n fit => number.2 n ((thresholds c.ground c.need trial.power _).mp fit)⟩

/-- No relative refinement assumption between the two reports.
The upper bound is realized when every positive test can operate. -/
theorem maximum {signal : W → B} (early : c.Trial s) (late : c.Trial t)
    (compare : q.tracks r (d.date t) signal s)
    (current : q.tracks r (d.date t) id t)
    (noBypass : ∀ y, panel y → ¬ q.bypass s y)
    (ready : ∀ y, panel y → q.ready s y)
    (prepared : ∀ y, panel y → q.ready t y)
    (direct : ∀ y, panel y → ¬ q.bypass t y)
    (small : Capacity (q.thinks s) k) (large : Capacity (q.thinks t) l) :
    k ≤ l ∧ (k = l ↔ full q t signal) ∧
      ∀ y, panel y → input r (d.date t) o.subject (q.read y) →
        ¬ affirmed r o.subject signal (d.date t) (q.read y) →
        new (q.acts s) (q.acts t) y := by
  have top (z) (check : panel z) (hit : input r (d.date t) o.subject (q.read z)) :
      q.acts t z :=
    q.actsOf current check (prepared _ check) fun w eq => (show d.date t = w from eq) ▸ hit
  have kept (z) (act : q.acts s z) : q.acts t z :=
    top z act.1 (q.knowsOf compare act (noBypass _ act.1) _ rfl)
  have extra (z) (test : panel z) (hit : input r (d.date t) o.subject (q.read z))
      (no : ¬ affirmed r o.subject signal (d.date t) (q.read z)) :
      new (q.acts s) (q.acts t) z :=
    ⟨top _ test hit,fun prior => no (q.knowsOf compare prior (noBypass _ test))⟩
  have a := count q early small
  have b := count q late large
  have le := compareEvents a b ⟨id,kept,fun _ _ _ _ eq => eq⟩
  refine ⟨le,⟨?_,?_⟩,extra⟩
  · intro eq z test hit
    exact Classical.byContradiction fun no => (Nat.ne_of_lt
      ((freshMovement a b kept).mpr ⟨z,extra z test hit no⟩)) eq
  intro enough
  exact Nat.le_antisymm le (compareEvents b a
    ⟨id,fun z act => q.actsOf compare act.1 (ready z act.1)
      (enough z act.1 (q.knowsOf current act (direct _ act.1) _ rfl)),
      fun _ _ _ _ eq => eq⟩)

end RationalContentment
open RationalContentment

/-- IV.52. Compare joy from a common baseline. An actual
contribution missing from the baseline supplies a strict gain.
Use the inputs to the action, not bare accuracy of a rating,
to test the explanatory content of a tie. -/
theorem rationalContentment (q : Panel o.subject d r panel)
    (basis : ∀ j, Reason (d.during t) (stock j)) (law : sources c stock)
    (current : q.tracks r (d.date t) id t)
    (reads : ∀ z, panel z → input r (d.date t) o.subject (q.read z) →
      ∀ w, (∀ b, panel b → explanation c b (d.date t) = explanation c b w) →
        input r w o.subject (q.read z))
    {signal : W → B} (early : c.Trial s) (late : c.Trial t)
    (compare : q.tracks r (d.date t) signal s)
    (noBypass : ∀ z, panel z → ¬ q.bypass s z) (ready : ∀ z, panel z → q.ready s z)
    (prepared : ∀ z, panel z → q.ready t z) (direct : ∀ z, panel z → ¬ q.bypass t z)
    (small : Capacity (q.thinks s) k) (large : Capacity (q.thinks t) l)
    (check : panel y) (event : d.event t o.subject (q.read y))
    (gap : ¬ affirmed r o.subject signal (d.date t) (q.read y)) :
    q.tracks r (d.date t) (readings stock) t ∧
    Reason (d.during t) (explanation c y) ∧
    (∀ n, c.view.knowsAgain (fun w => input r w o.subject (q.read y)) n (d.date t)) ∧
    k < l ∧ ActiveJoy.joint c s t y ∧ freshInput c s t y ∧
    ∀ {D : Type} (other : W → D) {p m : Nat}, c.Trial p →
      q.tracks r (d.date t) other p →
      (∀ z, panel z → ¬ q.bypass p z) → (∀ z, panel z → q.ready p z) →
      Capacity (q.thinks p) m →
      m ≤ l ∧ (m - k = l - k ↔ full q t other) ∧
        (detects q c t → m - k = l - k → guided c t other) := by
  have test := maximum q early late compare current noBypass ready prepared direct small large
  have present := (c.reg.laws t).active _ _ o.includes event
  have extra := test.2.2 y check present gap
  have more := Nat.lt_of_le_of_ne test.1 (fun eq => gap (test.2.1.mp eq y check present))
  have joy : moreWays (q.thinks s) (q.thinks t) :=
    ⟨l,large.1,fun yes => Nat.not_le_of_gt more (small.2 _ yes)⟩
  have thought : new (q.thinks s) (q.thinks t) (i.idea y) := by
    refine ⟨(correspondence c.ground c.need late.power _).mpr ⟨y,extra.1,rfl⟩,?_⟩
    intro old
    obtain ⟨z,act,eq⟩ := (correspondence c.ground c.need early.power _).mp old
    have same : z = y := by simpa only [i.faithful] using congrArg i.object eq
    exact extra.2 (same ▸ act)
  obtain ⟨_,route,active,_⟩ := rational basis law check
  have both := (request c early late joy extra thought).2.mpr active
  refine ⟨tracks q basis law current reads,route,
    (selfOfContribution c.view c.reg event c.dates).1,more,both,contributor c both,?_⟩
  intro D other p m trial measured fixed paths scale
  obtain ⟨le,eq,_⟩ := maximum q trial late measured current fixed paths prepared direct scale large
  have iff : m - k = l - k ↔ full q t other := (show m - k = l - k ↔ m = l by omega).trans eq
  exact ⟨le,iff,fun detects tie => (exclusiveIff q).mpr detects other (iff.mp tie)⟩

end Ethica.Proofs.IV
