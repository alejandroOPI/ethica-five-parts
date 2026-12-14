import Ethica.Proofs.Freedom
import Ethica.Proofs.Suspense
import Ethica.Proofs.Endeavour
import Ethica.Proofs.EndeavourTests
import Ethica.Proofs.FearTests

namespace Ethica.Proofs.IV

open PartIII PartIV Affect III.Omen

namespace Flight

variable {X S O F V : Type} (c : III.Scene X) (j : II.Judgment S O Bool)
  (past : History F Bool) (n : Nat) (cue : F → Prop) (date : Int)

/-- True keeps the harmful image. False is its exclusion. The remembered
sadness is measured on that very scene, before relief. -/
def fear (s : S) :=
  unsettled past n cue j s date false true (c.transition c.a.neutral (c.option true))

/-- A channel of effort initiated by this recollection. Other motives
for the same operation need not disappear when this channel closes. -/
def attempt (r : III.Means c) (s : S) :=
  fear c j past n cue date s ∧ r.tries false

/-- The power at stake in the forecast, not the constant power of
the subject after successful prevention. -/
def stake (s : S) := c.a.mind (c.option (j.reality s))

/-- An enriched account for comparison, not a claim of earlier foresight. -/
def full (s : S) := (j.signal s, stake c j s)

variable {s : S}

theorem recognized (h : fear c j past n cue date s) :
    III.judged j.signal s (fear c j past n cue date) := by
  apply (III.judgedIff _ _ _).mpr
  refine ⟨h,?_⟩
  intro u v same
  unfold fear unsettled live
  rw [same]

/-- With the episode fixed, the exact cost of active authorship is
recovering the benchmark. Recognizing one's own fear costs less. -/
theorem criterion (h : fear c j past n cue date s) (old : S → V) :
    III.activeAffect old j.signal s (fear c j past n cue date) ↔
      PartII.Determines j.signal old := by
  rw [III.activeAffectIff]
  exact and_iff_right (recognized _ _ _ _ _ _ h)

theorem response (h : fear c j past n cue date s) (restore : c.restores) :
    c.denies ∧ c.a.mind (c.option true) < c.a.mind (c.option false) ∧
      mixed (Suspense.episode c false) ∧ ¬ goodInItself (Suspense.episode c false) := by
  have hurts : avoids (c.transition c.a.neutral (c.option true)) := by
    have pain : 0 < (c.transition c.a.neutral (c.option true)).pain := h.2.1
    simp only [avoids,III.Scene.transition] at pain ⊢
    omega
  have loss := (c.transitionIff _ _).2.mp hurts
  obtain ⟨deny,rise⟩ := III.reliefOption c loss restore
  have both := (Suspense.reversal c false).mpr
    (Or.inr ⟨loss,(III.parallelScales c.a.toMeasures _ _).1.mpr rise⟩)
  exact ⟨deny,rise,both,(costOfMixture _ both).1⟩

/-- No requirement that all previous distinctions be retained or
that the actual state be the threatening one. -/
theorem split (h : fear c j past n cue date s)
    (rise : c.a.mind (c.option true) < c.a.mind (c.option false)) :
    ∃ u v, j.signal u = j.signal s ∧ j.signal v = j.signal s ∧
      stake c j u < stake c j v := by
  obtain ⟨u,hu,bad⟩ := h.2.2.2.1
  obtain ⟨b,⟨v,hv,other⟩,diff⟩ := h.2.2.2.2
  cases b
  · exact ⟨u,v,hu,hv,by unfold stake; rw [bad,other]; exact rise⟩
  · exact (diff rfl).elim

theorem missing (h : fear c j past n cue date s)
    (rise : c.a.mind (c.option true) < c.a.mind (c.option false)) :
    III.growth j.signal (full c j) s := by
  obtain ⟨u,v,hu,hv,lt⟩ := split _ _ _ _ _ _ h rise
  apply (III.growthIff (old := j.signal) (view := full c j)
    (fun _ _ eq => congrArg Prod.fst eq) s).mpr
  by_cases eq : full c j s = full c j u
  · exact ⟨v,hv.symm,fun e => Nat.ne_of_lt lt (congrArg Prod.snd (eq.symm.trans e))⟩
  · exact ⟨u,hu.symm,eq⟩

/-- Even if the new signal also teaches something, any actual prior
that resolved the stake within this one class suffices. -/
theorem prior (h : fear c j past n cue date s) (restore : c.restores)
    (old : S → V)
    (settled : ∀ u v, j.signal u = j.signal s → j.signal v = j.signal s →
      old u = old v → stake c j u = stake c j v) :
    III.Passive j ∧ ¬ III.activeAffect old j.signal s (fear c j past n cue date) := by
  obtain ⟨u,v,hu,hv,lt⟩ := split _ _ _ _ _ _ h (response _ _ _ _ _ _ h restore).2.1
  have same := hu.trans hv.symm
  refine ⟨⟨u,v,same,fun eq => Nat.ne_of_lt lt (congrArg (fun b => c.a.mind (c.option b)) eq)⟩,?_⟩
  intro act
  exact Nat.ne_of_lt lt (settled u v hu hv ((criterion _ _ _ _ _ _ h old).mp act u v same))

end Flight

open Flight

variable {X S O F : Type}

/-- IV.63. A single indispensable reminder of the feared outcome,
a restorative alternative and a represented means. Active direction
is assessed on the motive including the power at stake. -/
theorem flight63 (c : III.Scene X) (j : II.Judgment S O Bool)
    (past : History F Bool) (n : Nat) (cue : F → Prop) (date : Int) (s : S)
    (x : F) (h : fear c j past n cue date s)
    (key : matters past n cue j s date false x)
    (restore : c.restores) (r : III.Means c) (back : r.analyzed)
    (route : r.imagined false) :
    c.denies ∧ attempt c j past n cue date r s ∧
      ¬ attempt c j past n (fun y => cue y ∧ y ≠ x) date r s ∧
      c.a.mind (c.option true) < c.a.mind (c.option false) ∧
      ¬ goodInItself (Suspense.episode c false) ∧
      III.judged j.signal s (fear c j past n cue date) ∧
      ¬ III.activeAffect (full c j) j.signal s (fear c j past n cue date) := by
  obtain ⟨deny,rise,_,cost⟩ := response _ _ _ _ _ _ h restore
  have effort := (r.effortIff back deny.1).mpr route
  have decline := missing _ _ _ _ _ _ h rise
  exact ⟨deny,⟨h,effort⟩,fun a => key.2 ⟨_,_,a.1⟩,rise,cost,
    Flight.recognized _ _ _ _ _ _ h,p63 _ _ _ _ (fun _ => decline)⟩

namespace FlightTests

open III.EndeavourTests ReasonTests

/-- Counterexample to inferring inactivity from recalled fear alone.
Using only the surviving signal as the benchmark reverses the verdict
for the same episode, effort and missing-cue test. -/
theorem trial :
    ∃ past : History Unit Bool,
      attempt bad forecast past 1 (· = ()) 1 (toolsFor true) (true,false) ∧
      ¬ attempt bad forecast past 1 (fun _ => False) 1 (toolsFor true) (true,false) ∧
      ¬ III.activeAffect (full bad forecast) forecast.signal (true,false)
        (fear bad forecast past 1 (· = ()) 1) ∧
      III.activeAffect forecast.signal forecast.signal (true,false)
        (fear bad forecast past 1 (· = ()) 1) := by
  obtain ⟨past,h,key,_⟩ := (anyMark forecast (true,false) 1 false ()
    true (bad.transition bad.a.neutral (bad.option true))).mpr
    ⟨by decide,show 0 < 1 from Nat.zero_lt_one,⟨(true,false),rfl,rfl⟩,doubt⟩
  obtain ⟨_,act,stop,_,_,_,no⟩ := flight63 bad forecast past 1 (· = ()) 1
    (true,false) () h key (Or.inl rfl) (toolsFor true) (back.onTargets _) (available true false)
  have blank : (fun y : Unit => y = () ∧ y ≠ ()) = (fun _ => False) := by
    funext y
    simp
  rw [blank] at stop
  exact ⟨past,act,stop,no,(criterion _ _ _ _ _ _ act.1 _).mpr (fun _ _ => id)⟩

/-- Formerly the first bit was observed. Now only the second is.
The conclusion survives, but an overall decrease in knowledge fails. -/
theorem exchange :
    let j := V.InsightTests.survival false
    ∃ past : History Unit Bool,
      fear bad j past 1 (· = ()) 1 (true,false) ∧
      ¬ III.growth j.signal left (true,false) ∧
      ¬ III.activeAffect left j.signal (true,false) (fear bad j past 1 (· = ()) 1) := by
  intro j
  obtain ⟨past,h,_⟩ := (anyMark j (true,false) 1 false ()
    true (bad.transition bad.a.neutral (bad.option true))).mpr
    ⟨by decide,show 0 < 1 from Nat.zero_lt_one,⟨(true,false),rfl,rfl⟩,
      true,⟨(true,false),rfl,rfl⟩,Ne.symm Bool.false_ne_true⟩
  refine ⟨past,h,?_,(prior bad j past 1 (· = ()) 1 h (Or.inl rfl) left
    (fun _ _ _ _ eq => congrArg (fun b => bad.a.mind (bad.option b)) eq)).2⟩
  intro loss
  exact Bool.false_ne_true (loss.1 (fun t => t.2 = false)
    (fun _ same => Eq.symm same) (true,true) rfl).symm

end FlightTests
end Ethica.Proofs.IV
