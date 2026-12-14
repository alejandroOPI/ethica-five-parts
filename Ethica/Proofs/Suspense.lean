import Ethica.Proofs.Agreement
import Ethica.Proofs.Loss
import Ethica.Proofs.Omens

namespace Ethica.Proofs.IV.Suspense

open PartIII PartIV Affect
variable {X S O F : Type} (c : III.Scene X)

/-- A dated image is first entertained as present. The second act
either keeps it (true) or represents something excluding it (false).
Count successive changes separately, before taking the net value. -/
def episode (keep : Bool) :=
  (c.transition c.a.neutral (c.option true)).add (c.reaction keep)

/-- The second image must reverse a strict change. Taking both
alternatives from the same baseline would be a different experiment. -/
theorem reversal (keep : Bool) :
    mixed (episode c keep) ↔
      (c.a.body c.a.neutral < c.a.body (c.option true) ∧
       c.a.body (c.option keep) < c.a.body (c.option true)) ∨
      (c.a.body (c.option true) < c.a.body c.a.neutral ∧
       c.a.body (c.option true) < c.a.body (c.option keep)) := by
  have first := c.transitionIff c.a.neutral (c.option true)
  have next := c.transitionIff (c.option true) (c.option keep)
  rw [← first.1,← first.2,← next.1,← next.2]
  simp only [episode,III.Scene.reaction,III.Scene.transition,mixed,seeks,avoids,add]
  omega

theorem net (keep : Bool) :
    worth (episode c keep) = worth (c.transition c.a.neutral (c.option keep)) := by
  simp only [episode,III.Scene.reaction,III.Scene.transition,worth,add]
  omega

/-- The explanation following Definitions XII and XIII starts either
from a loved prospect or a hated prospect. The Boolean indicates which
outcome is imagined first on the good/bad scale of III.50. -/
def prospect (pleasant : Bool) :=
  (c.attitude (c.option true)).attachment c.object pleasant () ∧
    if pleasant then c.noReplacement else c.restores

theorem turns {pleasant : Bool} (h : prospect c pleasant) (keep : Bool) :
    mixed (episode c keep) ↔ ¬ c.seen keep (c.time+1) := by
  have no : ¬ mixed (episode c true) := by
    rw [reversal]
    simp
  cases keep
  · have gone : ¬ c.seen false (c.time+1) :=
      fun seen => Bool.false_ne_true ((c.appearances false).2.mp seen)
    refine iff_of_true ?_ gone
    cases pleasant
    · obtain ⟨_,hurt,relief⟩ := III.hatedOption c _ h.1 (c.sameActivity _) h.2
      have rise := (relief false).mpr gone
      simp only [episode,mixed,add,avoids,seeks] at hurt rise ⊢
      omega
    · have loved := III.lovedOption c _ h.1 (c.sameActivity _)
      have joy := loved.2.1
      have hurt := (loved.2.2.2.2 h.2 false).1.mpr gone
      simp only [episode,mixed,add,avoids,seeks] at joy hurt ⊢
      omega
  · exact iff_of_false no (fun absent => absent ((c.appearances true).2.mpr rfl))

variable (j : II.Judgment S O Bool) (s : S) (date : Int) (pleasant : Bool)
  (history : Nat → F ⊕ (Int × Affect) → Prop) (n : Nat) (cue : F → Prop)

/-- The premise about felt weights in IV.47 follows exactly when
the imagination runs through the excluding alternative. Doubt licenses
that alternative, but a single presentation need not enact it. -/
theorem attendsIff (start : III.anticipation j s date pleasant history n cue)
    (h : prospect c pleasant) (keep : Bool) :
    attends j s (episode c keep) ↔ keep = false := by
  obtain ⟨yes,no⟩ := (III.alternatives j s true).mp
    ((III.alternatives j s pleasant).mpr start.2.2)
  have both : attends j s (episode c keep) ↔ mixed (episode c keep) :=
    ⟨fun w => ⟨w.1 yes,w.2 no⟩,fun a => ⟨fun _ => a.1,fun _ => a.2⟩⟩
  rw [both,turns c h,(c.appearances keep).2]
  cases keep <;> simp

/-- A cue can set off this episode without directly supplying
the forecast. The second act is a separate imaginative step. -/
theorem incidental (x : F) (h : prospect c pleasant) :
    (∃ past t, III.anticipation j s date pleasant past t (fun y => y = x) ∧
      ¬ III.anticipation j s date pleasant past t (fun _ => False) ∧
      ¬ III.probe past t (fun y => y = x) t (.inr (date, III.forecast pleasant)) ∧
      ¬ attends j s (episode c true) ∧ mixed (episode c false) ∧
      ¬ goodInItself (episode c false)) ↔ date ≠ 0 ∧ II.CanDoubt j s := by
  refine ⟨?_,?_⟩
  · rintro ⟨past,t,start,blank,indirect,_⟩
    exact (III.recalledForecast j s date x pleasant).mp ⟨past,t,start,blank,indirect⟩
  · intro openCase
    obtain ⟨past,t,start,blank,indirect⟩ := (III.recalledForecast j s date x pleasant).mpr openCase
    have both := attendsIff c j s date pleasant past t _ start h
    have limit := feltAlternatives j s date pleasant past t _ start _ ((both false).mpr rfl)
    exact ⟨past,t,start,blank,indirect,fun yes => Bool.false_ne_true ((both true).mp yes).symm,
      limit.1,limit.2.1⟩

open III.Omen

variable {V : Type} (view : II.Judgment S O V) (outcome : V)
  (retains : V → Bool)

/-- The event can be coarser than the answer to the question.
For instance, two different dates can both preserve the concert.
A possible answer must exclude the pictured event to reverse the feeling. -/
theorem possibleIff (h : prospect c pleasant) (here : retains outcome = true) :
    (∃ w, live view s w ∧ w ≠ outcome ∧ mixed (episode c (retains w))) ↔
      ∃ w, live view s w ∧ retains w = false := by
  have test (w : V) : mixed (episode c (retains w)) ↔ retains w = false := by
    rw [turns c h,(c.appearances _).2]
    cases retains w <;> simp
  constructor
  · rintro ⟨w,ok,_,both⟩
    exact ⟨w,ok,(test w).mp both⟩
  · rintro ⟨w,ok,excludes⟩
    exact ⟨w,ok,fun eq => Bool.false_ne_true (excludes.symm.trans (eq ▸ here)),(test w).mpr excludes⟩

/-- Use the actual initial change of power in the remembered episode.
An arbitrary cue can be decisive for this hope or fear and an imagined
alternative can reverse it exactly under the following conditions. -/
theorem companion (x : F) (h : prospect c pleasant) (here : retains outcome = true) :
    let first := c.transition c.a.neutral (c.option true)
    (∃ past : History F V, unsettled past 1 (· = x) view s date pleasant outcome first ∧
      matters past 1 (· = x) view s date pleasant x ∧
      ∃ w, live view s w ∧ w ≠ outcome ∧ mixed (episode c (retains w)) ∧
        ¬ goodInItself (episode c (retains w))) ↔
      date ≠ 0 ∧ live view s outcome ∧ ∃ w, live view s w ∧ retains w = false := by
  intro first
  have change := possibleIff c s pleasant view outcome retains h here
  constructor
  · rintro ⟨_,start,_,w,ok,ne,both,_⟩
    exact ⟨start.1,start.2.2.2.1,change.mp ⟨w,ok,ne,both⟩⟩
  · rintro ⟨time,possible,other⟩
    obtain ⟨w,ok,ne,both⟩ := change.mpr other
    have sign : felt pleasant first := by
      cases pleasant <;> exact h.1.1
    have doubt := (III.Omen.rival view s outcome possible).mp ⟨w,ok,ne⟩
    obtain ⟨past,start,why,_⟩ := (anyMark view s date pleasant x outcome first).mpr
      ⟨time,sign,possible,doubt⟩
    exact ⟨past,start,why,w,ok,ne,both,(costOfMixture _ both).1⟩

end Ethica.Proofs.IV.Suspense
