import Ethica.Proofs.ActiveJoy
import Ethica.Proofs.KindsOfAffect

namespace Ethica.Proofs.IV

open I II III II.Form II.ReflectiveOrder III.StrengthOfDesire
open III.StrengthOfDesire.Circuit III.ActualEssence III.HelpfulImage III.PowerVariation
open III.KindsOfAffect

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {u v : Nat} {x e : X}

namespace ConsciousValue

/-- IV.D1–2 on one interpretation of preservation. Test which
exercise gets an affirmative contribution on the route returning
to the subject. A request to repair an unavailable exercise also
expresses striving, but does not yet supply that exercise. -/
def available (w : W) (e : X) :=
  panel e ∧ striving c.q c.t c.m c.out (i.idea o.subject) w (c.partner e) (c.wire e) True

/-- Both endpoints must be known. In the gain reading the lower
endpoint u is the reference, in the loss reading it is the result.
The comparison must hold throughout both information states. -/
def certain (u v : Nat) :=
  c.view.knowsAgain (fun w => c.view.knowsAgain
    (fun z => moreWays (available c w) (available c z)) 1 (d.date v)) 1 (d.date u)

theorem affirmative (now : c.Trial u) {w : W}
    (same : o.view (i.idea o.subject) (d.date u) = o.view (i.idea o.subject) w) :
    available c w = body d r panel u := by
  have eq := (c.view.same 1 _ _).mpr same
  funext e
  apply propext
  constructor
  · rintro ⟨check,_,rfl,_,_,on⟩
    apply Classical.byContradiction
    intro absent
    have negative := (c.response now check false).mpr (iff_of_false absent Bool.false_ne_true)
    obtain ⟨_,_,rfl,_,_,off⟩ := negative w eq
    have yes := (OriginOfAction.readIff c.ground c.op _ _ _ _).mp on
    have no := (OriginOfAction.readIff c.ground c.op _ _ _ _).mp off
    exact Bool.false_ne_true ((yes.symm.trans no).mp trivial)
  intro hit
  have positive := (c.response now hit.1 true).mpr (iff_of_true hit rfl)
  exact ⟨hit.1,eq_true rfl ▸ (positive _ eq).2⟩

theorem comparison (low : c.Trial u) (high : c.Trial v) :
    certain c u v ↔ moreWays (body d r panel u) (body d r panel v) := by
  unfold certain
  rw [c.view.iterated]
  constructor
  · intro know
    have seen := (c.view.iterated _ _ _).mp (know _ rfl) _ rfl
    rw [affirmative c low rfl,affirmative c high rfl] at seen
    exact seen
  intro more w left
  apply (c.view.iterated _ _ _).mpr
  intro z right
  rw [affirmative c low left,affirmative c high right]
  exact more

/-- Reflection where the exercise occurs. In the loss reading the
conscious *negative* answer at the other endpoint belongs to the
call. We do not attribute a current perception of an absent event. -/
def reflected (x : X) (u v : Nat) (e : X) :=
  (d.during v).sees (i.idea e) ∧
  aware c.view (d.date v) (i.idea (i.idea e)) ∧
  expression i (i.idea (i.idea e)) = expression i (i.idea e) ∧
  i.idea (i.idea e) ≠ i.idea e ∧
  PowerVariation.decisive r (d.date v) (d.date u) x e ∧
  PowerVariation.decisive r (d.date v) (d.date u) (i.idea x) (i.idea e) ∧
  EnjoyingPower.affirmed r o.subject (c.view.atLevel 1) (d.date v) e ∧
  EnjoyingPower.affirmed r x (c.view.atLevel 1) (d.date v) e

/-- Information and occurrence of the second idea are distinct
conditions. Its causal path follows from the thought's actual rule. -/
theorem recognition (ev : BodyEvidence o c.p r o.subject K)
    (low : c.Trial u) (high : c.Trial v)
    (fixed : control (atTime d u) (atTime d v) r panel x)
    (ext : i.aspect e = i.extension) (dates : CompleteAt (d.during v) e)
    (gain : new (body d r panel u) (body d r panel v) e) :
    reflected c x u v e := by
  obtain ⟨_,_,_,_,⟨req,law,used,_⟩,left,right⟩ :=
    helped c.ground c.need low.power high.power fixed gain
  obtain ⟨_,hit⟩ := high.power.observed e gain.1
  obtain ⟨seen,again⟩ := II.p22 d c.view c.ground c.p ev c.reg (n := v) (e := e)
    hit (.edge (r.produces _ _ law _ used)) dates
  refine ⟨seen,again,(thought ext 1).trans (thought ext 0).symm,
    fun eq => (by decide : 2 ≠ 1) (unique ext ext 2 1 eq).2,left,right,
    EnjoyingPower.recognized c.view c.reg (n := v) hit,?_⟩
  obtain ⟨req,law,used,all⟩ := left.1
  exact fun w same => ⟨req,law,used,fun z key =>
    (c.reg.laws v).stable _ _ o.includes hit z (all z key) w ((c.view.same _ _ _).mp same)⟩

/-- Either orientation of a controlled comparison. Both describe
the same contrast in power. The corresponding efforts differ. -/
def felt (x : X) (u v : Nat) (joy : Bool) :=
  moreWays (mind d r panel u) (mind d r panel v) ∧
  ∃ e, new (mind d r panel u) (mind d r panel v) (i.idea e) ∧ reflected c x u v e ∧
    (if joy then c.calls u v true e else c.calls v u false e)

/-- If every returning answer counts, a negative request still
counts as much as its fulfillment. This test cannot discriminate
any of the trials, even when one shows a genuine gain. -/
def engaged (w : W) (e : X) :=
  panel e ∧ ∃ a, striving c.q c.t c.m c.out (i.idea o.subject) w (c.partner e) (c.wire e) a

theorem whole (now : c.Trial u) {w : W}
    (same : o.view (i.idea o.subject) (d.date u) = o.view (i.idea o.subject) w) :
    engaged c w = panel := by
  funext e
  apply propext
  refine ⟨And.left,fun check => ⟨check,?_⟩⟩
  have eq := (c.view.same 1 _ _).mpr same
  by_cases hit : body d r panel u e
  · exact ⟨_,((c.response now check true).mpr (iff_of_true hit rfl) w eq).2⟩
  exact ⟨_,((c.response now check false).mpr (iff_of_false hit Bool.false_ne_true) w eq).2⟩

theorem unchanged (low : c.Trial u) (high : c.Trial v) :
    ¬ moreWays (engaged c (d.date u)) (engaged c (d.date v)) := by
  rw [whole c low rfl,whole c high rfl]
  exact fun ⟨_,yes,no⟩ => no yes

end ConsciousValue

open ConsciousValue

/-- IV.8. The gained and lost exercise are the same when one
reverses the comparison. It is the available act, not every
possible preservation benefit, that is being valued. -/
theorem p8 (ev : BodyEvidence o c.p r o.subject K)
    (low : c.Trial u) (high : c.Trial v)
    (fixed : control (atTime d u) (atTime d v) r panel x)
    (ext : ∀ e, panel e → i.aspect e = i.extension)
    (dates : ∀ e, new (body d r panel u) (body d r panel v) e →
      CompleteAt (d.during v) e) (joy : Bool) :
    certain c u v ↔ felt c x u v joy := by
  have parallel : moreWays (body d r panel u) (body d r panel v) ↔
      moreWays (mind d r panel u) (mind d r panel v) := by
    simp only [body,mind,moreWays,thresholds c.ground c.need low.power,
      thresholds c.ground c.need high.power]
  rw [comparison c low high,parallel]
  refine ⟨fun more => ⟨more,?_⟩,fun hit => hit.1⟩
  obtain ⟨e,gain⟩ := c.steps (b := true) low high more
  have up : new (body d r panel u) (body d r panel v) e := gain
  refine ⟨e,(helped c.ground c.need low.power high.power fixed up).1,
    recognition c ev low high fixed (ext _ up.1.1) (dates _ up) up,?_⟩
  cases joy
  · exact (c.callsIff high low up.1.1).mpr up
  exact (c.callsIff low high up.1.1).mpr up

end Ethica.Proofs.IV
