import Ethica.Proofs.SelfKnowledge
import Ethica.Proofs.Outlook

namespace Ethica.Proofs.IV

open III

namespace Flattery

variable {S O X : Type} (j : II.Judgment S O Nat) (s : S)

def estimate := j.interpret (j.signal s)

def canOverrate := ∃ t, j.signal s = j.signal t ∧ j.reality s < j.reality t

/-- A particular mechanism for the "præ amore sui" of III, definition
XXVIII. In contemplating oneself, one favors the most pleasing estimate
compatible with one's information. This rule of selection is stronger
than the definition. It need not hold for a mistaken judgment. -/
structure Favor (j : II.Judgment S O Nat) (s : S) (v : Outlook X) where
  depicts : v.c.object = v.c.viewer.body
  contemplate : Nat → X
  chosen : contemplate (estimate j s) = v.c.option true
  rises : ∀ n m, n < m → v.c.a.mind (contemplate n) < v.c.a.mind (contemplate m)
  tolerable : v.c.a.mind v.c.a.neutral ≤ v.c.a.mind (contemplate (j.reality s))
  best : ∀ t, j.signal s = j.signal t →
    v.c.a.mind (contemplate (j.reality t)) ≤ v.c.a.mind (v.c.option true)

variable {j s} {v : Outlook X}

theorem Favor.inflated (f : Favor j s v) :
    j.reality s < estimate j s ↔ canOverrate j s := by
  constructor
  · intro high
    obtain ⟨t,same,rating⟩ := j.supported s
    exact ⟨t,same,rating ▸ (show j.reality s < j.interpret (j.signal s) from high)⟩
  · rintro ⟨t,same,high⟩
    have bound := f.best t same
    rw [← f.chosen] at bound
    exact Nat.lt_of_lt_of_le high (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge bound (f.rises _ _ h))

/-- The pleasure of contemplating this assessment sustains the
image by III.12. If exclusion offers no compensating activities,
each occasion of maintaining it enables strictly more movements. -/
theorem Favor.preserve (f : Favor j s v) (room : canOverrate j s)
    (limit : v.c.noReplacement) :
    j.reality s < estimate j s ∧ Passive j ∧
    0 < (v.c.transition v.c.a.neutral (v.c.option true)).joy ∧
    v.c.affirms ∧ v.absent < v.present := by
  have high := f.inflated.mpr room
  have up := Nat.lt_of_le_of_lt f.tolerable (f.rises _ _ high)
  rw [f.chosen] at up
  have gain := (III.parallelScales v.c.a.toMeasures _ _).1.mpr up
  have drop := Nat.lt_of_le_of_lt (v.c.exclusionBound limit) gain
  exact ⟨high,(passiveReport j (fun clear => Nat.ne_of_lt high
    (II.supportedTruth j clear s).symm)).2, Nat.sub_pos_of_lt up, III.gainOption _ gain,
    (scaleComparison v.c.a.bodyScale _ _).mp drop⟩

/-- A report supplies more or less backing for the opinion. Each
threshold in v.tests is the backing needed for one rehearsal. The
bridge to the visitor's effect counts the same movements as the
separate occasions of rehearsing or losing the image. It applies only
to an image the subject strives to keep. -/
structure Audience (v : Outlook X) where
  before : Nat
  confirms : Nat
  disputes : Nat

namespace Audience
variable (a : Audience v)

def backing (claim report : Nat) := if claim ≤ report then a.confirms else a.disputes

structure Visit (a : Audience v) (claim report : Nat) (c : Scene X) : Prop where
  listener : HEq c.viewer v.c.viewer
  outside : c.object ≠ c.viewer.body
  prior : Capacity (occasions v.c a.before v.tests) (c.a.events c.a.neutral)
  reception : v.c.a.effort (v.c.option true) →
    Capacity (occasions v.c (a.backing claim report) v.tests) (c.a.events (c.option true))

variable {a} {claim report : Nat} {c : Scene X}

/-- III.11 transfers the comparison to the listener. On the reading
of causal credit in Scene.attitude, the perceived event presents its
external contributor. The comparative effects can both vanish. -/
theorem Visit.effect (w : a.Visit claim report c) (effort : v.c.affirms)
    (rise : v.absent < v.present) :
    let n := a.backing claim report
    (c.gain ↔ crosses v.tests a.before n) ∧
    (c.loss ↔ crosses v.tests n a.before) ∧
    ((c.attitude (c.option true)).love c.object () ↔ crosses v.tests a.before n) ∧
    ((c.attitude (c.option true)).hate c.object () ↔ crosses v.tests n a.before) := by
  intro n
  have number (k m : Nat) (h : Capacity (occasions v.c k v.tests) m) :
      m = slots v.absent v.present k v.tests := by
    have total := countOccasions v.c k v.tests
    exact Nat.le_antisymm (total.2 _ h.1) (h.2 _ total.1)
  have first := number _ _ w.prior
  have last := number _ _ (w.reception effort.1)
  have gain : c.gain ↔ crosses v.tests a.before n := by
    unfold Scene.gain Measures.body
    rw [scaleComparison c.a.bodyScale,first,last,slotOrder rise]
  have loss : c.loss ↔ crosses v.tests n a.before := by
    unfold Scene.loss Measures.body
    rw [scaleComparison c.a.bodyScale,first,last,slotOrder rise]
  have attached := c.attitudeIff (c.option true) w.outside
  exact ⟨gain,loss,attached.1.trans gain,attached.2.trans loss⟩

end Audience
end Flattery

open Flattery

/-- IV.57. Flattery endorses at least the exaggerated opinion. The
frank visitor reports the actual level. For love and hate together
one rehearsal must be newly possible, another vulnerable to loss.
The final clause distinguishes the effort to avoid the visitor in
the proof from hatred in the proposition. -/
theorem p57 {S O X : Type} (j : II.Judgment S O Nat) (s : S) {v : Outlook X}
    (f : Favor j s v) (room : canOverrate j s) (limit : v.c.noReplacement)
    (a : Audience v) (warm cold : Scene X) (report : Nat) (praise : estimate j s ≤ report)
    (flatterer : a.Visit (estimate j s) report warm)
    (frank : a.Visit (estimate j s) (j.reality s) cold) :
    j.reality s < estimate j s ∧ Passive j ∧ v.c.affirms ∧
    (((warm.attitude (warm.option true)).love warm.object () ∧
      (cold.attitude (cold.option true)).hate cold.object ()) ↔
      crosses v.tests a.before a.confirms ∧ crosses v.tests a.disputes a.before) ∧
    (crosses v.tests a.before a.confirms → warm.affirms) ∧
    (crosses v.tests a.disputes a.before → cold.restores → cold.denies) := by
  obtain ⟨high,passive,_,effort,rise⟩ := f.preserve room limit
  have more := flatterer.effect effort rise
  have less := frank.effect effort rise
  simp only [Audience.backing,ite_eq_left praise,ite_eq_right (Nat.not_le_of_lt high)] at more less
  exact ⟨high,passive,effort,and_congr more.2.2.1 less.2.2.2,
    fun h => III.gainOption _ (more.1.mpr h), fun h relief => (III.reliefOption _ (less.2.1.mpr h) relief).1⟩

end Ethica.Proofs.IV
