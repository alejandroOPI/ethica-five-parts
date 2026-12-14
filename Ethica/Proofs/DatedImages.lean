import Ethica.Proofs.ImaginedAffection
import Ethica.Proofs.Association
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.V

open I II II.Imagery III.ImaginedAffection

section

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {date : Nat → W}
  (marks : X → X → K → Prop) (excludes : X → X → Prop) {n : Nat} {x : X}

namespace DatedImages

/-- Trials supply the observer's view for recorded events only.
The calendar need not support an active observer on other dates. -/
def aligned (date : Nat → W) :=
  ∀ n z, d.event n o.subject z →
    o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) (date n)

def image (n : Nat) (x : X) :=
  ∃ t e, presents d o.subject (marks x) excludes t e n x

/-- Only a fresh cue can trigger the association. Exclusion here
blocks inheritance of a Trace, leaving the stored pair intact. -/
def remembers := II.Recalled (image d marks excludes) (fun _ _ => True)

theorem recallIff :
    remembers d marks excludes n x ↔
      ∃ cue, image d marks excludes n cue ∧ II.Stored (image d marks excludes) cue x n := by
  constructor
  · rintro ⟨cue,trigger,pair⟩
    exact ⟨cue,III.fresh trigger,pair⟩
  · rintro ⟨cue,now,pair⟩
    exact ⟨cue,.contact now,pair⟩

theorem historyIff :
    remembers d marks excludes n x ↔
      ∃ cue t, image d marks excludes n cue ∧ t < n ∧
        image d marks excludes t cue ∧ image d marks excludes t x := by
  constructor
  · intro hit
    obtain ⟨cue,now,pair⟩ := (recallIff d marks excludes).mp hit
    obtain ⟨t,lt,both⟩ := III.storedBefore pair
    exact ⟨cue,t,now,lt,both⟩
  · rintro ⟨cue,t,now,lt,both⟩
    exact II.memoryReport lt both (.contact now)

/-- II.17 supplies a perceived carrier. II.12 registration transfers
the entire exercised rule to the calendar at the same view. -/
theorem current (h : Ground f) (reg : d.Registered r o.subject)
    (same : aligned d date) (seen : image d marks excludes n x) :
    ∃ z, Actual d r o.subject n z ∧ IdeaEvents.input r (date n) o.subject z ∧
      f.holds (date n) o.subject := by
  obtain ⟨t,e,appears⟩ := seen
  obtain ⟨z,_,_,_,now⟩ := carrier d h reg appears
  obtain ⟨req,rule,member,acts⟩ := now.input
  have exercise : ∀ u, req u → r.exerts (date n) u z :=
    fun u hu => (reg.laws n).stable _ _ o.includes now.event u (acts u hu) _ (same n z now.event)
  exact ⟨z,now,⟨req,rule,member,exercise⟩,r.present _ _ _ (exercise _ member)⟩

end DatedImages

open DatedImages

/-- V.21. Absence of this body rules out any current image and
therefore any act of recall, even when the association is stored. -/
theorem duration21 (h : Ground f) (reg : d.Registered r o.subject)
    (same : aligned d date) (away : ¬ f.holds (date n) o.subject) :
    ∀ x, ¬ image d marks excludes n x ∧ ¬ remembers d marks excludes n x := by
  have no (y) (hit : image d marks excludes n y) : False := by
    obtain ⟨_,_,_,here⟩ := current d marks excludes h reg same hit
    exact away here
  intro x
  refine ⟨no x,?_⟩
  intro hit
  obtain ⟨cue,now,_⟩ := (recallIff d marks excludes).mp hit
  exact no cue now

end

namespace DatedImagesTests

open DatedImages

open II.DispositionTests (frame ground ideas account)
open II.ImageTrials (d observer reg hit eventIff)
open II.ImageTests (ink quiet together)

def calendar (n : Nat) := if n < 2 then d.date n else none

def record : Trials observer Nat := { d with
  event := fun n b e => n < 2 ∧ d.event n b e }

theorem registered : record.Registered account observer.subject := by
  have entry : record.event 0 observer.subject 6 := ⟨by decide,(eventIff 0 6).mpr rfl⟩
  refine ⟨fun n => ?_,⟨0,6,entry,d.represented ground reg 0 6 entry.2⟩,
    fun missing => (missing observer.includes).elim⟩
  exact ⟨fun b e obj ev => (reg.laws n).dated b e obj ev.2,
    fun b e obj ev => (reg.laws n).active b e obj ev.2,
    fun b e obj ev => (reg.laws n).stable b e obj ev.2⟩

theorem same : aligned record calendar := by
  intro n e ev
  rw [calendar,ite_eq_left ev.1]
  rfl

abbrev seen := image record (ink 2) quiet

theorem encounter (x : Nat) (old : x = 4 ∨ x = 10) : seen 0 x := by
  have contact : BodilyDispositions.contact record.event account record.date 0 3 x 6 :=
    ⟨⟨by decide,(hit x old).1⟩,(hit x old).2⟩
  refine ⟨0,6,(II.p17 record ground registered contact (.inr rfl)
    ⟨x,rfl,.inl rfl⟩ (Nat.le_refl _) ?_).mpr ?_⟩
  · exact fun ⟨_,_,bad⟩ => bad
  · exact fun _ key => ⟨6,contact.1,key⟩

/-- II.18 supplies the returning cue and companion. Neither external
object is still present, but the observer's body acts at date 1. -/
theorem living :
    ¬ frame.holds (calendar 1) 4 ∧ ¬ frame.holds (calendar 1) 10 ∧
    seen 1 4 ∧ seen 1 10 ∧ remembers record (ink 2) quiet 1 10 ∧
    IdeaEvents.input account (calendar 1) 3 9 ∧ frame.holds (calendar 1) 3 := by
  obtain ⟨gone,other,cue,companion⟩ := together
  have keep (x) (yes : presents d 3 (ink 2 x) quiet 0 6 1 x) : seen 1 x := by
    obtain ⟨le,ev,felt,live,nature,order,key,all,_⟩ := yes
    refine ⟨0,6,le,⟨by decide,ev⟩,felt,live,nature,order,key,?_,fun ⟨_,_,_,bad⟩ => bad⟩
    intro k mark
    obtain ⟨z,now,rest⟩ := all k mark
    exact ⟨z,⟨by decide,now⟩,rest⟩
  have fresh := keep 4 cue
  obtain ⟨z,now,used,here⟩ := current record (ink 2) quiet ground registered same fresh
  have nine : z = 9 := (eventIff 1 z).mp now.event.2
  exact ⟨gone,other,fresh,keep 10 companion,(historyIff record (ink 2) quiet).mpr
    ⟨4,0,fresh,by decide,encounter 4 (.inl rfl),encounter 10 (.inr rfl)⟩,nine ▸ used,here⟩

/-- On the very same image history, unopposed Trace retention
lets II.Recalled persist indefinitely without a current carrier. -/
theorem after (n : Nat) (late : 2 ≤ n) :
    ¬ frame.holds (calendar n) 3 ∧
    (∀ x, ¬ seen n x ∧ ¬ remembers record (ink 2) quiet n x) ∧
    II.Recalled seen (fun _ _ => False) n 10 := by
  have gone : ¬ frame.holds (calendar n) 3 := by
    simp [calendar,Nat.not_lt_of_ge late,frame,II.DispositionTests.live]
  refine ⟨gone,duration21 record (ink 2) quiet ground registered same gone,?_⟩
  have first := encounter 4 (.inl rfl)
  apply II.memoryReport (by omega : 0 < n) ⟨first,encounter 10 (.inr rfl)⟩
  simpa only [Nat.zero_add] using
    (II.retainTrace (excluded := fun _ _ => False) first n (fun _ _ => id))

end DatedImagesTests
end Ethica.Proofs.V
