import Ethica.Proofs.Withdrawal

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.RecalledAffect III.KindsOfAffect II.BodilyDispositions

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {base n u v : Nat}

namespace PassionStrength

/-- The part of the power of thinking affected on this panel,
measured by distinct exercises calling for maintenance or repair.
Two calls can still be served by the same means (III.37). -/
def force (base n : Nat) (b : Bool) (e : X) :=
  panel e ∧ c.calls base n b e

def persists (base : Nat) (s : Nat → Nat) (b : Bool) (h : Nat) :=
  ∀ k, k ≤ h → ∃ e, force c base (s k) b e

def grows (base : Nat) (s : Nat → Nat) (b : Bool) (k : Nat) :=
  moreWays (force c base (s k) b) (force c base (s (k+1)) b)

theorem readings (before : c.Trial base) (now : c.Trial n) (b : Bool) :
    force c base n b = RecalledAffect.shift b (body d r panel base) (body d r panel n) := by
  funext e
  apply propext
  refine ⟨fun yes => (c.callsIff before now yes.1).mp yes.2,fun hit => ?_⟩
  have check : panel e := by cases b <;> exact hit.1.1
  exact ⟨check,(c.callsIff before now check).mpr hit⟩

theorem thinkingChange (before : c.Trial base) (now : c.Trial n) (b : Bool) :
    force c base n b = thoughts d r panel base n b := by
  rw [readings c before now,parallelChange c.ground c.need before.power now.power]
  rfl

/-- What the body contributes to each exercise before the joint
result, and where the remaining requirements of at least one
sufficient rule are met. Neither side counts the net outcome. -/
def mine (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) (e : X) :=
  panel e ∧ r.exerts (d.date n) o.subject e

def others (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) (e : X) :=
  panel e ∧ ∃ req, r.rule e req ∧
    ∀ z, req z → z ≠ o.subject → r.exerts (d.date n) z e

theorem comparePower (need : requiresBody r o.subject panel) (n : Nat) :
    body d r panel n = fun e => mine d r panel n e ∧ others d r panel n e := by
  funext e
  apply propext
  constructor
  · rintro ⟨test,_,req,law,own,all⟩
    exact ⟨⟨test,all _ own⟩,test,req,law,fun z mem _ => all z mem⟩
  rintro ⟨⟨check,own⟩,_,req,law,rest⟩
  refine ⟨check,(),req,law,need e check req law,fun z mem => ?_⟩
  by_cases eq : z = o.subject
  · exact eq.symm ▸ own
  exact rest z mem eq

/-- All admissible finite force thresholds at each date, strict
increases, and horizons of uninterrupted presence. The last
test does not require a single unchanging movement throughout. -/
def course (base : Nat) (b : Bool) (s : Nat → Nat) :=
  (fun k => Fits (force c base (s k) b),grows c base s b,persists c base s b)

variable {b : Bool} {s t : Nat → Nat}

theorem sameCourse (same : ∀ k, force c base (s k) b = force c base (t k) b) :
    course c base b s = course c base b t :=
  congrArg (fun a : Nat → X → Prop =>
    (fun k => Fits (a k),fun k => moreWays (a k) (a (k+1)),
      fun h => ∀ k, k ≤ h → ∃ e, a k e)) (funext same)

/-- Pick a contribution that is exercised in one trial and missing
in the other. The two natures occur in the very idea whose
exercise is lost. An alternative rule could involve another body. -/
def joint (d : Trials o Nat) (r : CausalAccount f) (u v : Nat) (e : X) :=
  ∃ x, contact d.event r d.date u o.subject x e ∧ ¬ r.exerts (d.date v) x e ∧
    IncludesNature f e o.subject ∧ IncludesNature f e x ∧
    IdeaOrder f i (i.idea o.subject) (i.idea e) ∧ IdeaOrder f i (i.idea x) (i.idea e)

theorem externalLoss (on : c.Trial u) (off : c.Trial v)
    (same : mine d r panel u = mine d r panel v)
    {e : X} (hit : body d r panel u e) (lost : ¬ body d r panel v e) :
    joint d r u v e := by
  have loss : thoughts d r panel u v false e := by
    rw [parallelChange c.ground c.need on.power off.power]
    exact ⟨hit,lost⟩
  have kept : mine d r panel v e := by
    rw [← same]
    exact ((congrFun (comparePower (d := d) c.need u) e).mp hit).1
  obtain ⟨_,ev⟩ := on.power.observed e hit
  have gap := Withdrawal.interruption c on off loss ((Withdrawal.replayIff c.need hit).mpr kept.2)
  obtain ⟨_,_,req,law,own,works⟩ := hit
  obtain ⟨x,key,ne,missing⟩ := gap req law works
  have hit : contact d.event r d.date u o.subject x e :=
    ⟨ev,Ne.symm ne,req,law,own,key,works⟩
  obtain ⟨left,right,both⟩ := II.p16 c.ground.cognition (physical d.event r d.date u) hit
  exact ⟨_,hit,missing,left,right,both i⟩

/-- Exact test for a different joint outcome when the subject's
contributions stay fixed. Differences in an external power that
the subject cannot exercise with it have no effect here. -/
theorem overlap (need : requiresBody r o.subject panel)
    (same : mine d r panel u = mine d r panel v) :
    body d r panel u = body d r panel v ↔
    ∀ e, mine d r panel u e → (others d r panel u e ↔ others d r panel v e) := by
  rw [comparePower need u,comparePower need v,← same]
  constructor
  · intro eq e ok
    exact ⟨fun yes => ((congrFun eq e).mp ⟨ok,yes⟩).2,
      fun yes => ((congrFun eq e).mpr ⟨ok,yes⟩).2⟩
  intro agree
  exact funext fun e => propext (and_congr_right (agree e))

/-- A change of this particular call due to a missing contribution
in one of the two alternatives. For a gain the joint event occurs
where the call is made. For a loss it occurs in the other trial. -/
def difference (base u v : Nat) (b : Bool) (e : X) :=
  force c base u b e ∧ ¬ force c base v b e ∧
    (if b then joint d r u v e else joint d r v u e)

theorem locate (before : c.Trial base) (first : c.Trial u) (last : c.Trial v)
    (same : mine d r panel u = mine d r panel v) {e : X}
    (yes : force c base u b e) (no : ¬ force c base v b e) :
    difference c base u v b e := by
  refine ⟨yes,no,?_⟩
  rw [readings c before first] at yes
  rw [readings c before last] at no
  cases b
  · exact externalLoss c last first same.symm (Classical.byContradiction fun off =>
      no ⟨yes.1,off⟩) yes.2
  exact externalLoss c first last same yes.1 (fun on => no ⟨on,yes.2⟩)

/-- Interrupted exposure compared with unbroken exposure. A
renewal from zero counts as growth. This is a test on freely
selected sequences of trials, without a law of succession. -/
def contrastAt (base : Nat) (b : Bool) (s t : Nat → Nat) :=
  (∀ k, mine d r panel (s k) = mine d r panel (t k)) ∧
  (∀ k, c.Trial (s k) ∧ c.Trial (t k)) ∧
  moreWays (force c base (s 1) b) (force c base (t 1) b) ∧
  grows c base s b 1 ∧ ¬ grows c base t b 1 ∧
  ¬ persists c base s b 1 ∧ ∀ h, persists c base t b h

/-- A single live call at the same contribution from the body as
at baseline gives contrasts for each of the three measures. The
same II.16 contact accounts for the affected exercise. -/
theorem renewed (before : c.Trial base) (now : c.Trial n)
    (same : mine d r panel base = mine d r panel n) {e : X}
    (hit : force c base n b e) :
    difference c base n base b e ∧ ∃ s t, s 0 = t 0 ∧ contrastAt c base b s t := by
  have none (z : X) : ¬ force c base base b z := by
    rw [readings c before before]
    cases b <;> exact fun h => h.2 h.1
  have more : moreWays (force c base base b) (force c base n b) := by
    refine ⟨1,⟨fun _ => e,fun _ => hit,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩
    rintro ⟨_,yes,_⟩
    exact none _ (yes 0)
  refine ⟨locate c before now before same.symm hit (none e),
    fun k => if k = 1 then base else n,fun _ => n,rfl,?_,?_,more,more,
    fun ⟨_,yes,no⟩ => no yes,?_,fun _ _ _ => ⟨_,hit⟩⟩
  · intro k
    dsimp only
    split
    · exact same
    rfl
  · intro k
    refine ⟨?_,now⟩
    dsimp only
    split
    · exact before
    exact now
  intro survives
  obtain ⟨z,on⟩ := survives 1 (Nat.le_refl _)
  exact none z on

end PassionStrength

open PassionStrength

/-- IV.5 on the interpretation of force by the part of power
affected (III.37). Compare sequences of trials from a common
reference condition. The two contributing profiles suffice.
If any of the three measures varies under fixed contributions
from the subject, locate a particular joint affection of II.16.
Passivity by itself does not guarantee such variation. -/
theorem p5 {b : Bool} {s : Nat → Nat} (before : c.Trial base)
    (first : ∀ k, c.Trial (s k)) :
    (∀ k, force c base (s k) b = thoughts d r panel base (s k) b ∧
      force c base (s k) b = RecalledAffect.shift b
        (fun e => mine d r panel base e ∧ others d r panel base e)
        (fun e => mine d r panel (s k) e ∧ others d r panel (s k) e)) ∧
    (∀ k e, mine d r panel base = mine d r panel (s k) → force c base (s k) b e →
      difference c base (s k) base b e ∧
      ∃ u v, u 0 = v 0 ∧ contrastAt c base b u v) ∧
    ∀ t : Nat → Nat, (∀ k, c.Trial (t k)) →
      (∀ k, mine d r panel (s k) = mine d r panel (t k)) →
      ((∀ k e, mine d r panel (s k) e →
        (others d r panel (s k) e ↔ others d r panel (t k) e)) →
          course c base b s = course c base b t) ∧
      (course c base b s ≠ course c base b t →
        ∃ k e, difference c base (s k) (t k) b e ∨ difference c base (t k) (s k) b e) := by
  refine ⟨fun k => ⟨thinkingChange c before (first k) b,?_⟩,
    fun k _ eq hit => renewed c before (first k) eq hit,fun t last same => ⟨?_,?_⟩⟩
  · rw [readings c before (first k),comparePower c.need,comparePower c.need]
  · intro rest
    apply sameCourse
    intro k
    rw [readings c before (first k),readings c before (last k),
      (overlap c.need (same k)).mpr (rest k)]
  intro changed
  apply Classical.byContradiction
  intro none
  apply changed
  apply sameCourse
  intro k
  funext e
  apply propext
  exact ⟨fun yes => Classical.byContradiction fun no =>
    none ⟨k,e,.inl (locate c before (first k) (last k) (same k) yes no)⟩,
    fun yes => Classical.byContradiction fun no =>
    none ⟨k,e,.inr (locate c before (last k) (first k) (same k).symm yes no)⟩⟩

end Ethica.Proofs.IV
