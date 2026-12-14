import Ethica.Proofs.CounteringAffect
import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.TruthAlone

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.HelpfulImage III.KindsOfAffect
open PassionStrength CounteringAffect ConsciousValue TruthAlone

variable {X A W O D K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} (c : Circuit d r panel)
  {a s t n k : Nat} {b : Bool} {e x : X}

namespace TruthAndForce

/-- Apply IV.1's test to the qualities present among all current
thoughts, including those not employed on the selected panel. -/
def record (quality : X → D) (n : Nat) :=
  qualities i { c.q with present := fun z w _ => f.holds w z }
    0 quality (d.date n)

/-- Can a test of these qualities suffice to exclude this call?
Hold the original comparison condition a fixed. Permit repetitions
of a trial, including the one where the call is still present. -/
def byTest (a t : Nat) (b : Bool) (e : X) (quality : X → D) :=
  ∃ test : (D → Prop) → Prop, test (record c quality t) ∧
    ∀ u, c.Trial u → test (record c quality u) → ¬ force c a u b e

theorem separates (quality : X → D) :
    byTest c a t b e quality ↔
      ∀ u, c.Trial u → force c a u b e → record c quality u ≠ record c quality t := by
  constructor
  · rintro ⟨_,works,excludes⟩ u trial hit eq
    exact excludes u trial (eq.symm ▸ works) hit
  intro distinct
  exact ⟨(· = record c quality t),rfl,fun u trial eq hit => distinct u trial hit eq⟩

/-- The constitutive idea ensures that there is at least one
mental mode at every trial. The rest of the record may vary. -/
theorem sameTruth (analysis : FiniteAnalysis f (fun _ => True)) (u : Nat) :
    record c (truth i) u = (· = True) := by
  have act := ((firstIdea _ o.a3 o.focus _).mpr rfl).1
  exact TruthAlone.unchanged c.ground analysis (i.thinking o.subject)
    c.law.mode.1 (d.actual u _ act)

theorem noTruthTest (analysis : FiniteAnalysis f (fun _ => True))
    (mid : c.Trial s) (yes : force c a s b e) :
    ¬ byTest c a t b e (truth i) :=
  fun works => (separates c _).mp works s mid yes
    ((sameTruth c analysis s).trans (sameTruth c analysis t).symm)

/-- Keeping the name of the thought restores exactly the
distinction needed to read this bodily exercise. -/
theorem named (now : c.Trial t) (check : panel e) :
    record c id t (i.idea e) ↔ body d r panel t e := by
  constructor
  · rintro ⟨z,here,_,_,eq⟩
    change z = i.idea e at eq
    subst z
    exact ⟨check,(),member c.need check (d.fidelity _ _ here)⟩
  intro hit
  obtain ⟨_,_,req,law,used,all⟩ :=
    (correspondence c.ground c.need now.power (i.idea e)).mpr ⟨e,hit,rfl⟩
  refine ⟨_,r.sufficient _ _ law _ all,i.thinking _,?_,rfl⟩
  exact fun sub => r.external _ _ law _ used
    (sub.2 _ (c.ground.cognition _ _ (r.produces _ _ law _ used)))

theorem byName (first : c.Trial a) (last : c.Trial t) (check : panel e) :
    byTest c a t b e id ↔ ¬ force c a t b e := by
  rw [separates]
  refine ⟨fun yes on => yes t last on rfl,fun off u trial hit eq => ?_⟩
  have agree := (named c trial check).symm.trans
    ((congrFun eq (i.idea e)).to_iff.trans (named c last check))
  rw [readings c first trial] at hit
  rw [readings c first last] at off
  cases b
  · exact off ⟨hit.1,mt agree.mpr hit.2⟩
  exact off ⟨agree.mp hit.1,hit.2⟩

/-- Use the orientation of IV.8. The original increase calls for
a contrary loss, the original decrease for a contrary gain. -/
def low (s t : Nat) (b : Bool) := if b then t else s
def high (s t : Nat) (b : Bool) := if b then s else t

theorem contraryValue (mid : c.Trial s) (last : c.Trial t)
    (nested : Circuit.extendsPower d r panel (!b) s t)
    (finite : Capacity (body d r panel (low s t b)) k)
    (counter : force c s t (!b) e) :
    certain c (low s t b) (high s t b) := by
  have small : c.Trial (low s t b) := by cases b; exact mid; exact last
  have large : c.Trial (high s t b) := by cases b; exact last; exact mid
  have keep : ∀ y, body d r panel (low s t b) y → body d r panel (high s t b) y := by
    cases b <;> exact nested
  have fresh : new (body d r panel (low s t b)) (body d r panel (high s t b)) e := by
    rw [readings c mid last] at counter
    cases b <;> exact counter
  exact (comparison c small large).mpr
    ⟨k+1,adjoinMovement finite.1 keep fresh.1 fresh.2,
      fun fits => Nat.not_succ_le_self _ (finite.2 _ fits)⟩

/-- If a particular contributor is isolated across the comparison,
the certain verdict has IV.8's source-specific reflective reading. -/
theorem identified (mid : c.Trial s) (last : c.Trial t)
    (ev : BodyEvidence o c.p r o.subject K)
    (fixed : control (atTime d (low s t b)) (atTime d (high s t b)) r panel x)
    (ext : ∀ y, panel y → i.aspect y = i.extension)
    (dates : ∀ y, new (body d r panel (low s t b)) (body d r panel (high s t b)) y →
      ReflectiveOrder.CompleteAt (d.during (high s t b)) y)
    (known : certain c (low s t b) (high s t b)) :
    felt c x (low s t b) (high s t b) (!b) := by
  have small : c.Trial (low s t b) := by cases b; exact mid; exact last
  have large : c.Trial (high s t b) := by cases b; exact last; exact mid
  exact (IV.p8 c ev small large fixed ext dates _).mp known

end TruthAndForce

open TruthAndForce

/-- IV.14. Even the disappearance of one call cannot be explained
by the bare truth record. At the level of effects each lost call
requires a contrary movement of thought. On a finite nested panel
the contrary change gives certain knowledge of a benefit or harm.
Strict superiority for complete checking needs one more reversal
beyond the original family. -/
theorem p14 (analysis : FiniteAnalysis f (fun _ => True))
    (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (live : ∃ e, force c a s b e) (old : Capacity (force c a s b) n)
    (nested : Circuit.extendsPower d r panel (!b) s t)
    (finite : Capacity (body d r panel (low s t b)) k) :
    (∀ e, force c a s b e → ¬ byTest c a t b e (truth i)) ∧
    (∀ e, force c a s b e → (¬ force c a t b e ↔
      c.calls s t (!b) e ∧ thoughts d r panel s t (!b) e)) ∧
    (checked c a s t b →
      certain c (low s t b) (high s t b) ∧
      (moreWays (force c a s b) (force c s t (!b)) ↔
        ∃ e, force c a t (!b) e ∧ force c s t (!b) e)) := by
  refine ⟨fun _ hit => noTruthTest c analysis mid hit,?_,?_⟩
  · intro e hit
    rw [(contrary c first mid last hit).1,← thinkingChange c mid last]
    exact ⟨fun yes => ⟨yes.2,yes⟩,And.right⟩
  intro ends
  obtain ⟨e,yes⟩ := live
  exact ⟨contraryValue c mid last nested finite
    ((contrary c first mid last yes).1.mp (ends e yes)),strictIff c first mid last old ends⟩

end Ethica.Proofs.IV
