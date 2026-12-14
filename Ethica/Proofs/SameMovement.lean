import Ethica.Proofs.GuidedLife
import Ethica.Proofs.ActiveLimit

namespace Ethica.Proofs.IV

open I II III II.ConsequentIdeas II.IdeaEvents II.NecessityOfReason
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.OriginOfAction
open III.AwareEffort III.ActualEssence III.ActiveJoy III.RecalledAffect
open III.PowerVariation GuidedLife

variable {X A W O V F : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {s t : Nat} {e y : X} {b : Bool}

namespace SameMovement

variable (c : Circuit d r panel)

/-- A physical reading of the gesture. The command reaches the
idea of the operation to which the body contributes. The sign is
kept even when a coarser description could omit it. -/
def performs (w : W) (e y : X) (b : Bool) :=
  c.partner e = i.idea y ∧ input r w o.subject y ∧
  exercise c.q c.t c.m c.out (i.idea o.subject) (i.idea y) (c.wire e) w 0 ∧
  striving c.q c.t c.m c.out (i.idea o.subject) w (i.idea y) (c.wire e) (b = true)

/-- The condition on the new evidence is confined to inputs of
the issued command. A change in any other response is harmless. -/
def distinguishes (facts : W → F) (w : W) (e : X) :=
  ∀ v z k, c.m.uses (z,k) (i.idea o.subject,c.wire e) →
    value c.t c.m z k w ≠ value c.t c.m z k v → facts w ≠ facts v

theorem exactTest (facts : W → F) (w : W) (e : X) :
    distinguishes c facts w e ↔ OwnLaws.byNature c.t c.m facts w (i.idea o.subject) (c.wire e) := by
  rw [OwnLaws.criterion c.ground c.op,← inputsIff c.ground c.op]
  exact ⟨fun test z k used v same => Classical.byContradiction fun ne =>
    test v z k used ne same,fun all v z k used ne same => ne (all z k used v same)⟩

/-- Preserve the issuing response under the relevant inputs by
II.44. The route is standing. Its present exercise and the
recipient's presence still need a live sender. -/
theorem issue (call : c.calls s t b e) (via : c.partner e = i.idea y)
    (w : W) (here : c.q.present (i.idea o.subject) w 0) (check : panel e)
    (fixed : inputs c.t c.m (i.idea o.subject) (c.wire e) (d.date t) w)
    (move : input r w o.subject y) : performs c w e y b := by
  have route := c.via e check
  obtain ⟨_,_,rfl,_,_,old⟩ := call.2 _ rfl
  have kept := (necessaryIff c.ground c.op (expressed c.op (i.idea o.subject) (c.wire e))
    (d.date t) _).mpr ((readIff c.ground c.op _ _ _ _).mp old) w fixed
  refine ⟨via,move,?_,?_⟩
  · rw [← via]
    exact (onRoute c.ground c.op c.law.returning route here).1
  rw [← via]
  exact ⟨_,rfl,route.1,route.2 _,(readIff c.ground c.op _ _ _ _).mpr kept⟩

/-- Preserve just one actual rule for the operation. The other
possible ways of producing it can cease to work. -/
def retained (facts : W → F) (w : W) (y : X) :=
  ∃ req, r.rule y req ∧ req o.subject ∧
    ∀ v, facts w = facts v → ∀ z, req z → r.exerts v z y

end SameMovement

open SameMovement

/-- IV.59 at one opportunity. Keep the physical history, the
mechanism and its output route fixed. Give a second view of the
same person an independent rational basis. The guide must cover
each passive response for the unrestricted generalization. -/
theorem sameMovement (c : Circuit d r panel)
    (first : c.Trial s) (last : c.Trial t) (check : panel e)
    (change : RecalledAffect.shift b (body d r panel s) (body d r panel t) e)
    (pass : passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e))
    (via : c.partner e = i.idea y)
    (better : Observer i V) (same : better.subject = o.subject) (now : better.now = d.date t)
    (facts : W → F) (reason : Reason better facts)
    (read : distinguishes c facts (d.date t) e)
    (alive : ∀ v, facts (d.date t) = facts v → c.q.present (i.idea o.subject) v 0)
    (motor : retained (o := o) (r := r) facts (d.date t) y) :
    c.calls s t b e ∧ ¬ active c t e ∧
    action better c.t c.m (i.idea better.subject) (c.wire e) ∧
    ¬ passion better c.t c.m (i.idea better.subject) (c.wire e) ∧
    OwnLaws.byNature c.t c.m facts better.now (i.idea better.subject) (c.wire e) ∧
    performs c better.now e y b ∧
    (∀ v, facts better.now = facts v → performs c v e y b) ∧
    ∃ v, view (d.during t) (d.date t) = view (d.during t) v ∧ facts (d.date t) ≠ facts v := by
  rw [same,now]
  have call := (c.callsIff first last check).mpr change
  have nature := (exactTest c facts _ _).mp read
  have account := (OwnLaws.criterion c.ground c.op).mp nature
  have acts := understanding c.ground c.op reason
    ((inputsIff c.ground c.op).mpr (now.symm ▸ account))
  have all (v) (eq : facts (d.date t) = facts v) : performs c v e y b := by
    obtain ⟨req,rule,own,used⟩ := motor
    exact issue c call via v (alive v eq) check ((accountIff c.ground c.op).mp (account v eq))
      ⟨req,rule,own,used _ eq⟩
  obtain ⟨v,matchOld,diff⟩ := pass
  refine ⟨call,fun yes => diff (yes v matchOld),acts,?_,nature,all _ rfl,all,
    v,matchOld,fun eq => diff (account _ eq)⟩
  exact fun ⟨u,eq,ne⟩ => ne (acts u eq)

end Ethica.Proofs.IV
