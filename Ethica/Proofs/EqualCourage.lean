import Ethica.Proofs.Resistance
import Ethica.Proofs.ComparativeGood

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open PassionStrength CounteringAffect Resistance ComparativeGood

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel}

namespace EqualCourage

/-- The two options are withdrawal (false) and engagement (true).
The forecasts are compared separately from the trial where one
operation competes with a rival demand. -/
structure Choice (c : Circuit d r panel) where
  means : c.Means
  operation : Bool → X
  distinct : operation true ≠ operation false
  forecast : Bool → Nat
  cue : X
  contest : Contest r o.subject panel
  base : Nat
  high : Nat
  last : Nat

namespace Choice

variable (p : Choice c) (face : Bool)

/-- The course is selected by IV.65's criterion on the two
forecasts. At some trial compatible with the cue for engagement,
strictly fewer thoughts are available than in the outcome sought. -/
def selected :=
  follows c p.means (p.forecast (!face)) (p.forecast face) ∧
  direct c p.means (p.forecast (!face)) (p.forecast face) (p.operation face) ∧
  d.event (p.forecast true) o.subject p.cue ∧
  ∃ v, c.Trial v ∧ d.event v o.subject p.cue ∧ moreWays (mind d r panel v) (mind d r panel (p.forecast face))

/-- A threshold for force, independent of either actual command.
The old responses are the drive to take the other course. -/
def minimum (k : Nat) :=
  ¬ withstand c p.contest p.base p.high k ∧
    ∀ n, n < k → withstand c p.contest p.base p.high n

def load := p.contest.load (p.operation face)

structure Test : Prop where
  first : c.Trial p.base
  peakTrial : c.Trial p.high
  lastTrial : c.Trial p.last
  felt : ∃ e, force c p.base p.high true e
  opposed : ∀ e, force c p.base p.high true e →
    c.useful p.means e ∧ p.means.move (c.wire e) = p.operation (!face)
  bound : ∃ n, ∀ e (hit : force c p.base p.high true e),
    (p.contest.plan e hit.1).limit (d.date p.high) ≤ n
  fixed : ∀ e (hit : force c p.base p.high true e),
    (p.contest.plan e hit.1).limit (d.date p.high) =
      (p.contest.plan e hit.1).limit (d.date p.last)
  keep : ∀ e (hit : force c p.base p.high true e),
    stays (d := d) (p.contest.plan e hit.1) p.high p.last
  supply : ∀ e, force c p.base p.high true e → ∀ y,
    r.exerts (d.date p.last) y e → r.exerts (d.date p.high) y e
  arrives : d.event p.last o.subject (p.operation face)
  major : ∀ z, d.event p.last o.subject z → ¬ d.event p.high o.subject z →
    p.contest.load z ≤ p.load face
  warning : d.event (p.forecast true) o.subject p.cue
  shared : d.event p.last o.subject p.cue
  risk : moreWays (body d r panel p.last) (body d r panel (p.forecast face))
  other : c.Trial (p.forecast (!face))
  preferred : c.Trial (p.forecast face)
  finite : ∃ n, Capacity (body d r panel (p.forecast (!face))) n
  better : advantage (body d r panel p.base)
    (body d r panel (p.forecast (!face))) (body d r panel (p.forecast face))
  resolve : ∀ v, o.view (i.idea o.subject) (d.date (p.forecast face)) =
    o.view (i.idea o.subject) v → d.date (p.forecast face) = v
  way : ∀ e, new (body d r panel (p.forecast (!face))) (body d r panel (p.forecast face)) e →
    c.useful p.means e ∧ p.means.move (c.wire e) = p.operation face

theorem motive (test : p.Test face) :
    p.selected face ∧ c.wants p.means p.base p.high true (p.operation (!face)) := by
  obtain ⟨n,cap⟩ := test.finite
  have yes := IV.goods65 c p.means test.other test.preferred cap test.better test.resolve
    (fun e gain => (test.way e gain).1)
  obtain ⟨e,gain⟩ := ((relative _ _ _).mp test.better).2
  obtain ⟨a,old⟩ := test.felt
  refine ⟨⟨yes,(ComparativeGood.routeIff c p.means test.other test.preferred _).mpr
    ⟨e,gain,ActiveJoy.exactView _ _ _ test.resolve,test.way _ gain⟩,test.warning,_,test.lastTrial,test.shared,?_⟩,
    (c.wantsIff _ test.first test.peakTrial _).mpr ⟨a,?_,test.opposed _ old⟩⟩
  · simpa only [body,mind,moreWays,thresholds c.ground c.need test.lastTrial.power,
      thresholds c.ground c.need test.preferred.power] using test.risk
  exact (congrFun (readings c test.first test.peakTrial true) _).mp old

theorem least (test : p.Test face) : ∃ n, p.minimum (n+1) := by
  obtain ⟨n,⟨e,hit,req,law,used⟩,top⟩ :=
    strongest c p.contest test.first test.peakTrial test.felt test.bound
  exact ⟨n,top,fun k below => ⟨e,hit,req,law,fun z key =>
    ⟨(used z key).1,Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt_succ below) _)
      (used z key).2⟩⟩⟩

theorem restraint (test : p.Test face) {n : Nat} (limit : p.minimum (n+1)) :
    checked c p.base p.high p.last true ↔ n < p.load face := by
  constructor
  · intro done
    obtain ⟨_,z,k,actual,fresh,_,_,off,over⟩ := IV.p7 c p.contest
      test.first test.peakTrial test.lastTrial test.felt test.bound
      (fun e hit => Nat.le_of_eq (test.fixed e hit)) test.keep done
    have le := ceiling c p.contest off n (limit.2 n (Nat.lt_succ_self _))
    exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le over (test.major _ actual fresh))
  exact fun over => defeats c p.contest test.first test.lastTrial limit.1
    (fun e hit => Nat.le_of_eq (test.fixed e hit).symm) test.supply test.arrives over

/-- Match the working inputs to gained exercises, comparing
spare capacity rather than the costs or budgets in isolation. -/
def fitsIn (q : Choice c) :=
  ∀ e (hit : force c p.base p.high true e) req, r.rule e req →
    (∀ y, req y → r.exerts (d.date p.high) y e) →
    ∃ a, ∃ other : force c q.base q.high true a, ∃ next, r.rule a next ∧
      ∀ z, next z → r.exerts (d.date q.high) z a ∧
        ∃ y, req y ∧ ∀ n, n + (p.contest.plan e hit.1).cost y ≤
          (p.contest.plan e hit.1).limit (d.date p.high) →
          n + (q.contest.plan a other.1).cost z ≤
            (q.contest.plan a other.1).limit (d.date q.high)

theorem compare {q : Choice c} (map : p.fitsIn q) (n : Nat)
    (yes : withstand c p.contest p.base p.high n) :
    withstand c q.contest q.base q.high n := by
  obtain ⟨e,hit,req,law,works⟩ := yes
  obtain ⟨a,other,next,rule,carry⟩ := map e hit req law (fun z key => (works z key).1)
  refine ⟨a,other,next,rule,fun z key => ?_⟩
  obtain ⟨on,y,mem,ok⟩ := carry z key
  exact ⟨on,ok _ (works y mem).2⟩

end Choice
end EqualCourage

open EqualCourage

/-- IV.69. Compare the least force required. No equality of the
two actual expenditures follows. The identification of the rival
drives with blind daring and fear is a further reading. -/
theorem equalCourage (retreat engage : Choice c)
    (leave : retreat.Test false) (stay : engage.Test true)
    (left : retreat.fitsIn engage) (right : engage.fitsIn retreat) :
    (retreat.selected false ∧ c.wants retreat.means retreat.base retreat.high true
      (retreat.operation true)) ∧
    (engage.selected true ∧ c.wants engage.means engage.base engage.high true
      (engage.operation false)) ∧
    ∃ n, retreat.minimum (n+1) ∧ engage.minimum (n+1) ∧
      (checked c retreat.base retreat.high retreat.last true ↔ n < retreat.load false) ∧
      (checked c engage.base engage.high engage.last true ↔ n < engage.load true) := by
  obtain ⟨n,minimum⟩ := retreat.least false leave
  have other : engage.minimum (n+1) :=
    ⟨fun yes => minimum.1 (engage.compare right _ yes),
      fun k lt => retreat.compare left _ (minimum.2 k lt)⟩
  exact ⟨retreat.motive false leave,engage.motive true stay,n,minimum,other,
    retreat.restraint false leave minimum,engage.restraint true stay other⟩

end Ethica.Proofs.IV
