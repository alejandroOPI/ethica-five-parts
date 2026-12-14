import Ethica.Proofs.CounteringAffect

namespace Ethica.Proofs.IV.Resistance

open I II III PartIII StrengthOfDesire StrengthOfDesire.Circuit
open PowerVariation HinderingImage PassionStrength CounteringAffect KindsOfAffect

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {a s t n : Nat} {e : X}
  (budget : Resource r o.subject e)

/-- Test a hypothetical load against each of the inputs to one
working rule. A different rule may be used for each load. -/
def bears (s n : Nat) :=
  ∃ req, r.rule e req ∧ ∀ y, req y →
    r.exerts (d.date s) y e ∧ n + budget.cost y ≤ budget.limit (d.date s)

def peak (s n : Nat) :=
  bears (d := d) budget s n ∧ ¬ bears (d := d) budget s (n+1)

private theorem lastFit {P : Nat → Prop} (start : P 0) (k : Nat) (max : ∀ n, P n → n ≤ k) :
    ∃ n, P n ∧ ¬ P (n+1) := by
  apply Classical.byContradiction
  intro none
  have all (n : Nat) : P n := by
    induction n with
    | zero => exact start
    | succ n ih => exact Classical.byContradiction fun off => none ⟨n,ih,off⟩
  exact Nat.not_succ_le_self k (max _ (all _))

theorem resistance (need : requiresBody r o.subject panel)
    (working : body d r panel s e) : ∃ n, peak (d := d) budget s n := by
  obtain ⟨test,_,req,law,key,all⟩ := working
  apply lastFit (k := budget.limit (d.date s))
  · refine ⟨req,law,fun y mem => ⟨all y mem,?_⟩⟩
    have le := budget.joint (d.date s) e y (all _ key) (all _ mem)
    omega
  rintro n ⟨route,ok,works⟩
  exact Nat.le_trans (Nat.le_add_right _ _) (works _ (need e test _ ok)).2

/-- An earlier supplier stays if it fits alongside each present
registered demand. There is no upper bound on their number. -/
def stays (s t : Nat) :=
  ∀ y, r.exerts (d.date s) y e →
    (∀ z, d.event t o.subject z → budget.load z + budget.cost y ≤ budget.limit (d.date t)) →
    r.exerts (d.date t) y e

/-- No premise about an incoming affection is needed. If a gain
is checked while supply is stable and inputs persist when affordable,
some new affection must exceed the resistance of the best old rule. -/
theorem must (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (gain : force c a s true e) (lost : ¬ force c a t true e)
    (best : peak (d := d) budget s n)
    (funds : budget.limit (d.date s) ≤ budget.limit (d.date t))
    (keep : stays (d := d) budget s t) :
    force c s t false e ∧ thoughts d r panel s t false e ∧
    ∃ z, d.event t o.subject z ∧ ¬ d.event s o.subject z ∧
      (d.during t).sees (i.idea z) ∧ n < budget.load z := by
  have down := (contrary c first mid last gain).1.mp lost
  refine ⟨down,(congrFun (thinkingChange c mid last false) _).mp down,?_⟩
  have off := ((congrFun (readings c mid last false) _).mp down).2
  obtain ⟨req,law,works⟩ := best.1
  apply Classical.byContradiction
  intro none
  refine off ⟨gain.1,(),req,law,c.need _ gain.1 _ law,fun y mem =>
    keep _ (works y mem).1 (fun z event => ?_)⟩
  by_cases old : d.event s o.subject z
  · have used := (c.reg.laws s).active _ _ o.includes old
    obtain ⟨_,_,key,all⟩ := used
    exact Nat.le_trans (budget.joint _ _ _ (all _ key) (works y mem).1) funds
  have small : budget.load z ≤ n := Nat.le_of_not_gt fun more =>
    none ⟨z,event,old,d.represented c.ground c.reg _ _ event,more⟩
  exact Nat.le_trans (Nat.add_le_add_right small _) (Nat.le_trans (works y mem).2 funds)

/-- Conversely, a load exceeding the previous maximum prevents
the gain from persisting when neither funds nor suppliers grow. -/
theorem blocks (first : c.Trial a) (last : c.Trial t)
    (best : peak (d := d) budget s n)
    (funds : budget.limit (d.date t) ≤ budget.limit (d.date s))
    (supply : ∀ y, r.exerts (d.date t) y e → r.exerts (d.date s) y e)
    {z : X} (hit : d.event t o.subject z) (over : n < budget.load z) :
    ¬ force c a t true e := by
  intro yes
  obtain ⟨_,_,req,law,_,all⟩ := ((congrFun (readings c first last true) _).mp yes).1
  obtain ⟨_,_,key,active⟩ := (c.reg.laws t).active _ _ o.includes hit
  refine best.2 ⟨req,law,fun y mem => ⟨supply _ (all _ mem),?_⟩⟩
  exact Nat.le_trans (Nat.add_le_add_right over _)
    (Nat.le_trans (budget.joint _ _ _ (active _ key) (all _ mem)) funds)

/-- All the old responses face the same incoming loads. Their
own input costs can differ. -/
structure Contest (r : CausalAccount f) (subject : X) (panel : X → Prop) where
  plan : ∀ e, panel e → Resource r subject e
  load : X → Nat
  common : ∀ e (test : panel e), (plan e test).load = load

variable (q : Contest r o.subject panel)

/-- The old affect can bear this much if some gained exercise has
a working rule whose inputs each fit beside that load. -/
def withstand (a s n : Nat) :=
  ∃ e, ∃ hit : force c a s true e, bears (d := d) (q.plan e hit.1) s n

theorem ceiling (upper : ¬ withstand c q a s (n+1)) :
    ∀ m, withstand c q a s m → m ≤ n := by
  rintro m ⟨e,hit,req,law,works⟩
  apply Nat.le_of_not_gt
  intro above
  exact upper ⟨e,hit,req,law,fun y mem => ⟨(works y mem).1,
    Nat.le_trans (Nat.add_le_add_right above _) (works y mem).2⟩⟩

theorem strongest (first : c.Trial a) (mid : c.Trial s)
    (felt : ∃ e, force c a s true e)
    (bounded : ∃ b, ∀ e (hit : force c a s true e), (q.plan e hit.1).limit (d.date s) ≤ b) :
    ∃ n, withstand c q a s n ∧ ¬ withstand c q a s (n+1) := by
  obtain ⟨b,bound⟩ := bounded
  apply lastFit (k := b)
  · obtain ⟨y,yes⟩ := felt
    have on := ((congrFun (readings c first mid true) _).mp yes).1
    obtain ⟨k,⟨req,law,works⟩,_⟩ := resistance (q.plan y yes.1) c.need on
    exact ⟨y,yes,req,law,fun z mem => ⟨(works z mem).1,
      Nat.le_trans (Nat.add_le_add_right (Nat.zero_le k) _) (works z mem).2⟩⟩
  rintro n ⟨y,yes,req,law,works⟩
  have cost := (works _ (c.need y yes.1 req law)).2
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) cost) (bound y yes)

/-- New routes to an old exercise are the obstruction to the
converse. Only the inputs to gained exercises need be controlled. -/
theorem defeats (first : c.Trial a) (last : c.Trial t)
    (upper : ¬ withstand c q a s (n+1))
    (funds : ∀ e (hit : force c a s true e),
      (q.plan e hit.1).limit (d.date t) ≤ (q.plan e hit.1).limit (d.date s))
    (supply : ∀ e, force c a s true e → ∀ y, r.exerts (d.date t) y e → r.exerts (d.date s) y e)
    {z : X} (event : d.event t o.subject z) (over : n < q.load z) :
    checked c a s t true := by
  intro e gain yes
  obtain ⟨_,_,req,law,_,all⟩ := ((congrFun (readings c first last true) _).mp yes).1
  obtain ⟨_,_,key,active⟩ := (c.reg.laws t).active _ _ o.includes event
  refine upper ⟨e,gain,req,law,fun y mem => ⟨supply _ gain _ (all _ mem),?_⟩⟩
  have fits := (q.plan e gain.1).joint _ _ _ (active _ key) (all _ mem)
  rw [q.common] at fits
  exact Nat.le_trans (Nat.add_le_add_right over _) (Nat.le_trans fits (funds _ gain))

end Ethica.Proofs.IV.Resistance

namespace Ethica.Proofs.IV
open I II III StrengthOfDesire StrengthOfDesire.Circuit PowerVariation
open PassionStrength CounteringAffect KindsOfAffect Resistance

/-- IV.7, necessary direction on the local measure of resistance.
No opponent, exercise lost beyond the original gain, or numerical
size of an opposing affect is supplied as a premise. -/
theorem p7 {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
    (c : Circuit d r panel) (q : Contest r o.subject panel) {a s t : Nat}
    (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (felt : ∃ e, force c a s true e)
    (bounded : ∃ b, ∀ e (hit : force c a s true e), (q.plan e hit.1).limit (d.date s) ≤ b)
    (funds : ∀ e (hit : force c a s true e),
      (q.plan e hit.1).limit (d.date s) ≤ (q.plan e hit.1).limit (d.date t))
    (keep : ∀ e (hit : force c a s true e), stays (d := d) (q.plan e hit.1) s t)
    (ends : checked c a s t true) :
    (∀ e, force c a s true e → c.calls s t false e ∧ thoughts d r panel s t false e) ∧
    ∃ z n, d.event t o.subject z ∧ ¬ d.event s o.subject z ∧ (d.during t).sees (i.idea z) ∧
      withstand c q a s n ∧ ¬ withstand c q a s (n+1) ∧ n < q.load z := by
  obtain ⟨n,available,upper⟩ := strongest c q first mid felt bounded
  obtain ⟨e,gain,works⟩ := available
  have best : peak (d := d) (q.plan e gain.1) s n :=
    ⟨works,fun more => upper ⟨e,gain,more⟩⟩
  obtain ⟨_,_,z,hit,newEvent,seen,over⟩ := must c _ first mid last gain
    (ends _ gain) best (funds _ gain) (keep _ gain)
  rw [q.common] at over
  refine ⟨fun y yes => ?_,z,n,hit,newEvent,seen,⟨e,gain,works⟩,upper,over⟩
  have down := (contrary c first mid last yes).1.mp (ends y yes)
  exact ⟨down.2,(congrFun (thinkingChange c mid last false) y).mp down⟩

end Ethica.Proofs.IV
