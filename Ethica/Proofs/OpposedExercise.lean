import Ethica.Proofs.CommonPower
import Ethica.Proofs.CounteringAffect

namespace Ethica.Proofs.IV

open I II III PartIII III.HelpfulImage III.PowerVariation III.StrengthOfDesire
open III.StrengthOfDesire.Circuit III.HinderingImage II.IdeaEvents
open CounteringAffect CommonPower ConsciousValue

variable {X A W O C K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {r : CausalAccount f} {d : Trials o Nat} {panel : X → Prop} {x y z e : X}
  {u v n : Nat} {w s : W}

namespace OpposedExercise

/-- An amount that fits beside an actual way of performing e.
The action can include several indispensable inputs. -/
def fits (budget : Resource r y e) (amount : Nat) :=
  ∃ w req, r.rule e req ∧ ∀ a, req a →
    r.exerts w a e ∧ amount + budget.cost a ≤ budget.limit w

theorem alongside (budget : Resource r y e) {a : X}
    (left : input r w y a) (right : input r w y e) :
    fits budget (budget.load a) := by
  obtain ⟨_,_,key,on⟩ := left
  obtain ⟨req,law,_,acts⟩ := right
  exact ⟨w,req,law,fun z hz => ⟨acts z hz,budget.joint w a z (on _ key) (acts z hz)⟩⟩

/-- An aspect shared with the threatened exercise must at least
fit beside it on some occasion. This includes every constituent
of a common whole in the exercise reading of III.5. -/
theorem fitsPart (budget : Resource r y e) {a : X}
    (common : Compatible (CounteringAffect.exercises r y) a e) :
    fits budget (budget.load a) := by
  obtain ⟨thing,⟨⟨w,yes⟩,one⟩,_,two⟩ := common
  exact alongside budget (one w yes) (two w yes)

/-- The harmful load must exceed every amount that can actually
coexist with the exercise. In the controlled comparison the costly
input identified in each previously working rule must be the
very contribution x that has ceased. -/
theorem compare (old : input r w y e) (arrival : input r s y z)
    (keep : apart r w s x e) (pressure : crowds r y z e) :
    ∃ budget : Resource r y e,
      (∀ amount, fits budget amount → amount < budget.load z) ∧
      (∀ a, Compatible (CounteringAffect.exercises r y) a e → budget.load a < budget.load z) ∧
      r.exerts w x e ∧ (∀ v, budget.limit v < budget.load z + budget.cost x) ∧
      ∀ v, input r v y z → ¬ r.exerts v x e := by
  obtain ⟨budget,tight⟩ := pressure
  have strict (amount) (safe : fits budget amount) : amount < budget.load z := by
    obtain ⟨v,req,law,room⟩ := safe
    obtain ⟨j,used,over⟩ := tight req law
    exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt (room j used).2 (over v))
  obtain ⟨req,law,_,acts⟩ := old
  obtain ⟨j,used,over⟩ := tight req law
  have clash (v) (event : input r v y z) : ¬ r.exerts v j e := by
    obtain ⟨_,_,key,on⟩ := event
    exact fun ex => Nat.not_le_of_lt (over v) (budget.joint v z j (on _ key) ex)
  have eq : j = x := Classical.byContradiction fun ne =>
    clash s arrival (keep j ne (acts j used))
  subst j
  exact ⟨budget,strict,fun _ common => strict _ (fitsPart budget common),
    acts x used,over,clash⟩

/-- Exact limit of a claim about a positive antagonist. The
withdrawal of a previous contribution does not supply an event
that is incompatible with the exercise. -/
theorem withdrawal (c : Circuit d r panel)
    (subset : ∀ a, d.event u o.subject a → d.event v o.subject a)
    (active : body d r panel v e) :
    ∀ a, d.event u o.subject a →
      ¬ (CounteringAffect.exercises r o.subject).canDestroy a e := by
  intro a hit conflict
  obtain ⟨_,_,old⟩ := active
  exact conflict _ ((c.reg.laws v).active _ _ o.includes (subset a hit)) old

end OpposedExercise

open OpposedExercise

/-- IV.30. Distinguish the incoming exercise z from the earlier
supplier x. Identify a common attribute, the excess over any
compatible share, and opposition to this very exercise, without
identifying partial impairment with destruction of the person. -/
theorem p30 (c : Circuit d r panel)
    {concept : Concepts f c.p.express C} (ok : Passage concept)
    (explain : ExplanationBy concept) (low : c.Trial u) (high : c.Trial v)
    (fixed : control (atTime d u) (atTime d v) r panel x)
    (mode : ¬ Substance f x) (pass : inherits concept r panel (d.date v))
    (ev : BodyEvidence o c.p r o.subject K)
    (ext : ∀ e, panel e → i.aspect e = i.extension)
    (dates : ∀ e, new (body d r panel u) (body d r panel v) e →
      ReflectiveOrder.CompleteAt (d.during v) e)
    (event : d.event u o.subject z) (on : body d r panel v e)
    (incoming : ¬ Substance f z) (throughBody : through concept o.subject z)
    (pressure : crowds r o.subject z e)
    (small : Capacity (body d r panel u) n)
    (retain : ∀ a, body d r panel u a → body d r panel v a) :
    certain c u v ∧ felt c x u v false ∧ reflected c x u v e ∧
    (∃ a, c.p.express o.subject a ∧ c.p.express x a ∧ c.p.express e a) ∧
    shares c.p o.subject z ∧ c.calls v u false e ∧ ¬ d.event v o.subject z ∧ (d.during u).sees (i.idea z) ∧
    ¬ Compatible (CounteringAffect.exercises r o.subject) z e ∧
    ∃ budget : Resource r o.subject e,
      (∀ amount, fits budget amount → amount < budget.load z) ∧
      (∀ a, Compatible (CounteringAffect.exercises r o.subject) a e → budget.load a < budget.load z) ∧
      r.exerts (d.date v) x e ∧ (∀ w, budget.limit w < budget.load z + budget.cost x) ∧
      ∀ w, input r w o.subject z → ¬ r.exerts w x e := by
  obtain ⟨absent,seen,oppose,loss,_⟩ := displacement c high low event on pressure
  have change : new (body d r panel u) (body d r panel v) e :=
    (c.callsIff high low on.1).mp loss.2
  have known := (comparison c low high).mpr
    ⟨n+1,adjoinMovement small.1 retain on change.2,
      fun fit => Nat.not_succ_le_self _ (small.2 _ fit)⟩
  obtain ⟨shared,_⟩ := changed c ok explain low high fixed mode pass change
  have common := (passageIff c.ground ok explain (CommonPower.inputs c low high fixed change).1
    incoming).mp (fun _ need inventory ready => need inventory (throughBody inventory ready))
  have actual : input r (d.date v) o.subject e := on.2.choose_spec
  obtain ⟨_,apart,_⟩ := fixed () e on.1 (occurs actual)
  exact ⟨known,(IV.p8 c ev low high fixed ext dates false).mp known,
    recognition c ev low high fixed (ext e on.1) (dates e change) change,shared,common,loss.2,
    absent,seen,oppose,compare actual ((c.reg.laws u).active _ _ o.includes event) apart pressure⟩

end Ethica.Proofs.IV
