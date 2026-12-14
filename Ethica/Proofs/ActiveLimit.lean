import Ethica.Proofs.ActiveJoy
import Ethica.Proofs.KindsOfAffect

namespace Ethica.Proofs.III

open I II PartII PartIII StrengthOfDesire StrengthOfDesire.Circuit
open OriginOfAction ActiveJoy PowerVariation KindsOfAffect

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {s t : Nat} {e : X}

namespace ActiveLimit

/-- Worlds matching the other observations in this comparison.
For these worlds the remaining datum is the occurrence of e.
The two failures need not include the actual world. -/
def alternatives (t : Nat) (e : X) :=
  ∃ fixed : W → Prop, ∃ u j,
    (∀ v, fixed v → (f.holds (d.date t) e ↔ f.holds v e) →
      view (d.during t) (d.date t) = view (d.during t) v) ∧
    (d.during t).sees u ∧
    produces c.m (c.t.source (d.date t)) u j (i.idea o.subject) (c.wire e) ∧
    ∃ v w, fixed v ∧ fixed w ∧ ¬ f.holds v e ∧ ¬ f.holds w e ∧
      value c.t c.m u j v ≠ value c.t c.m u j w

/-- On a single source, an effective test already makes the two
possible groups distinguishable, as required by III.1. -/
theorem visible {u : X} {j : c.K}
    (out : produces c.m (c.t.source (d.date t)) u j (i.idea o.subject) (c.wire e)) :
    ReadsPower c.p (fun z => (d.during t).sees z ∧ z = u)
      (OriginOfAction.probe c.m (c.t.source (d.date t)) j) := by
  obtain ⟨a,b,diff⟩ := out
  intro _ _ left right sub sup matchAll attr _
  have one (g : X → Prop) (only : ∀ z, g z → (d.during t).sees z ∧ z = u) (hit : g u) :
      g = (· = u) :=
    funext fun z => propext ⟨fun h => (only z h).2,fun eq => eq.symm ▸ hit⟩
  have empty (g : X → Prop) (only : ∀ z, g z → (d.during t).sees z ∧ z = u)
      (no : ¬ g u) : g = (fun _ => False) :=
    funext fun z => propext ⟨fun h => no ((only z h).2 ▸ h),False.elim⟩
  have same := matchAll (i.idea o.subject) (c.wire e,a,b)
  by_cases l : left u
  · rw [one left sub l] at same ⊢
    by_cases h : right u
    · rw [one right sup h]
    rw [empty right sup h] at same
    exact (diff same).elim
  rw [empty left sub l] at same ⊢
  by_cases h : right u
  · rw [one right sup h] at same
    exact (diff same.symm).elim
  rw [empty right sup h]

/-- What is missing in the negative answer? Once the loss is
given, activity fails exactly when some used input is not settled.
A perfectly clear negative answer is consistent with either case. -/
theorem cost (t : Nat) (e : X) :
    ¬ active c t e ↔ ∃ u j, c.m.uses (u,j) (i.idea o.subject,c.wire e) ∧
      ¬ clear (d.during t) c.t c.m u j := by
  rw [activeIff]
  refine ⟨fun missing => Classical.byContradiction fun none => ?_,?_⟩
  · exact missing (fun u j edge => Classical.byContradiction
      fun no => none ⟨u,j,edge,no⟩)
  rintro ⟨u,j,edge,no⟩ all
  exact no (all u j edge)

/-- In particular the changed answer itself can be clear across
all the histories in the observer's view, despite the variation
in its inputs. This is local clarity on the very same wire. -/
theorem settled (call : c.calls s t false e) :
    clear (d.during t) c.t c.m (i.idea o.subject) (c.wire e) := by
  have negative (v) (same : view (d.during t) (d.date t) = view (d.during t) v) :
      value c.t c.m (i.idea o.subject) (c.wire e) v = (false = true) := by
    obtain ⟨_,_,rfl,_,_,out⟩ := call.2 v ((c.view.same _ _ _).mpr same)
    exact (readIff c.ground c.op _ _ _ _).mp out
  exact fun v same => (negative _ rfl).trans (negative v same).symm

/-- Two indistinguishable failures with different effective inputs
already settle the status of a missing exercise's answer. No earlier
trial or change of power is needed for this inference. -/
theorem failedAnswer (absent : ¬ f.holds (d.date t) e)
    (ways : ActiveLimit.alternatives c t e) :
    passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧ ¬ active c t e := by
  obtain ⟨_,u,j,report,held,made,v,w,left,right,no,off,diff⟩ := ways
  have hidden : ¬ clear (d.during t) c.t c.m u j := by
    intro all
    exact diff ((all v (report v left (iff_of_false absent no))).symm.trans
      (all w (report w right (iff_of_false absent off))))
  have origin := III.p1 c.ground c.op (d.during t) (domain := (· = u))
    held rfl (visible c made)
  exact ⟨origin.2.2.2 _ _ made hidden,(cost c t e).mpr ⟨u,j,uses made,hidden⟩⟩

theorem declined (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e)
    (ways : ActiveLimit.alternatives c t e) :
    c.calls s t false e ∧ passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧
      ¬ active c t e := by
  rw [parallelChange c.ground c.need first.power last.power] at loss
  have check : panel e := loss.1.1
  have absent : ¬ f.holds (d.date t) e :=
    fun yes => loss.2 ⟨check,(),member c.need check yes⟩
  exact ⟨(c.callsIff first last check).mpr loss,failedAnswer c absent ways⟩

/-- Use the primitive families as in III.57. A request can be
affirmative or newly restorative. A restraint on one exercise
need not be a net loss over the whole panel. -/
def refers (s t : Nat) (e : X) : Family → Prop
  | .joy => thoughts d r panel s t true e
  | .pain => thoughts d r panel s t false e
  | .desire => c.known t e true ∨ c.calls s t false e

/-- The same affirmative exercise that witnesses III.58 permits
both active families. -/
theorem both (joint : ActiveJoy.joint c s t e) :
    refers c s t e .joy ∧ refers c s t e .desire ∧ active c t e :=
  ⟨joint.2.1,.inl joint.2.2.1.2,joint.2.2.2⟩

/-- A strict net decline necessarily includes a lost exercise.
Only one passive loss is needed to rule out activity throughout. -/
theorem net (first : c.Trial s) (last : c.Trial t)
    (loss : moreWays (mind d r panel t) (mind d r panel s))
    (ways : ∀ y, panel y → ActiveLimit.alternatives c t y) :
    ∃ y, panel y ∧ c.calls s t false y ∧ ¬ active c t y := by
  obtain ⟨y,gone⟩ := c.steps (b := false) first last loss
  have check : panel y := gone.1.1
  have shift : thoughts d r panel s t false y := by
    rw [parallelChange c.ground c.need first.power last.power]
    exact gone
  obtain ⟨call,_,no⟩ := declined c first last shift (ways y check)
  exact ⟨y,check,call,no⟩

end ActiveLimit
open ActiveLimit

/-- III.59 on the exercise in question. The distinction between
being aware of a lost capacity and settling the causal account
of its negative answer is essential. No retention of old powers
or of every former distinction is assumed. -/
theorem p59 (first : c.Trial s) (last : c.Trial t)
    (family : Family) (felt : refers c s t e family)
    (ways : ActiveLimit.alternatives c t e) (acts : active c t e) :
    family = .joy ∨ family = .desire := by
  cases family with
  | joy => exact Or.inl rfl
  | desire => exact Or.inr rfl
  | pain => exact ((declined c first last felt ways).2.2 acts).elim

end Ethica.Proofs.III
