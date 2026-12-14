import Ethica.Proofs.ChangedAttribution
import Ethica.Proofs.EncounterJudgment

namespace Ethica.Proofs.III

open I II EncounterJudgment ChangedAttribution

namespace ImputedFreedom

variable {X A W K Act U Y : Type} {f : Frame X A W} {i : Ideas f}
  (b : EvidenceBook i U K) (w : U) (h : History f U Act)
  (x : X) (actor : X → Y)

/-- For an observer who tracksActor the action, put the agent in the
picture and add the particular determinants named in accessible
entries. The action test of II.35S does not certify independent
existence. We picture no other source of existence here. -/
def portrait (can : (K → Prop) → Prop) : ActImage Y where
  existence y := y = actor x
  action y := y = actor x ∨ ∃ stock, can stock ∧ ∃ k, stock k ∧
    b.licenses w stock (determinesAt h x (i.object (b.idea w k))) ∧
    actor (i.object (b.idea w k)) = y

/-- Expanding access to a sound record can remove the appearance of
freedom. The newly pictured determinant really determines an act in
this history. Nothing here makes it a cause of the observer's joy. -/
theorem revision {can more : (K → Prop) → Prop}
    (kept : ∀ stock, can stock → more stock)
    (early : seemsFree b can w h x) (later : ¬ seemsFree b more w h x)
    (ok : sound b more w) (apart : ∀ z, determinesAt h x z w → actor z ≠ actor x) :
    (portrait b w h x actor can).free (actor x) ∧
    (portrait b w h x actor more).compelled (actor x) ∧
    ∃ z, determinesAt h x z w ∧
      (portrait b w h x actor more).action (actor z) ∧
      ¬ (portrait b w h x actor can).action (actor z) := by
  have alone : (portrait b w h x actor can).free (actor x) := by
    refine ⟨fun _ yes => yes,?_⟩
    rintro y (same|⟨stock,use,k,mem,known,_⟩)
    · exact same
    exact (early.2 ⟨stock,use,k,mem,known⟩).elim
  obtain ⟨stock,use,_,k,entry,known⟩ := (reviseFreedom b can w h x more kept early).mp later
  have actual := known w (fun j mem => ok stock use j mem)
  have named : (portrait b w h x actor more).action (actor (i.object (b.idea w k))) :=
    .inr ⟨stock,use,k,entry,known,rfl⟩
  exact ⟨alone,⟨_,apart _ actual,named⟩,_,actual,named,fun old => apart _ actual (alone.2 _ old)⟩

variable {S Z T : Type} (r : Series X Y S Z T) (a : Y)

/-- Record participation by the other pictured determinants.
In the absence of any, the observer tracks the agent. If other
determinants appear, attention to the agent can vary by portion.
The test records participation, never a feeling or an attribution. -/
def track (image : ActImage Y) (keep : T → Prop) (t : T) (z : Y) :=
  (z = a ∧ (¬ image.compelled a ∨ keep t)) ∨ (z ≠ a ∧ image.action z)

def report (image : ActImage Y) (keep : T → Prop) (t : T) (v : S) (z : Y) :=
  track a image keep t z ∧ r.p.active v z

/-- The intervention omitting an untracked participant leaves
every tracked contribution untouched. Hence no genuine omission
can be repaired by looking at all the remaining participants. -/
theorem omitted (image : ActImage Y) (keep : T → Prop) (t : T) (z : Y)
    (here : r.p.active (r.scene t) z) :
    r.omission (report r a image keep) z t ↔ ¬ track a image keep t z := by
  constructor
  · rintro ⟨v,eq,off⟩ tracked
    exact off ((congrFun eq z).mp ⟨tracked,here⟩).2
  intro hidden
  refine ⟨r.p.without (r.scene t) z,?_,r.p.absent _ _⟩
  funext y
  apply propext
  exact and_congr_right fun seen =>
    (r.p.others (r.scene t) z y (fun eq => hidden (eq.symm ▸ seen))).symm

theorem tracksActor (image : ActImage Y) (keep : T → Prop) (t : T) (z : Y)
    (here : r.p.active (r.scene t) z) (seen : track a image keep t z) :
    r.identifies (report r a image keep) z t :=
  fun _ eq => ((congrFun eq z).mp ⟨seen,here⟩).2

end ImputedFreedom
open ImputedFreedom

/-- III.49. Fix the change, the two actors' pictured effectiveness
and the response tests. Treat the identified external determinant
of the act as a participant in that change. This is a further
hypothesis beyond I.D7. Compare retained portions and divided
credit separately, without assuming a loss on either measure. -/
theorem p49 {X Y S Z T : Type} [DecidableEq Y]
    (r : Series X Y S Z T) (a : Y) {up : Bool}
    (simple complex : ActImage Y) (free : simple.free a) (forced : complex.compelled a)
    (agent : r.effective a up) (here : ∀ t, r.p.active (r.scene t) a)
    (contributes : ∀ y, y ≠ a → complex.action y →
      r.effective y up ∧ ∀ t, r.p.active (r.scene t) y) (keep : T → Prop) :
    let first := r.view (report r a simple keep)
    let later := r.view (report r a complex keep)
    (∀ t, first.attachment a up t ∧ (later.attachment a up t ↔ keep t)) ∧
    (∃ y, y ≠ a ∧ complex.action y ∧ ∀ t, later.attachment y up t) ∧
    (properPart (later.attachment a up) (first.attachment a up) ↔ ∃ t, ¬ keep t) ∧
    ∀ (u : Division first up) (v : Division later up) (ts : List T),
      ts ≠ [] → v.total ts = u.total ts → v.strength a ts < u.strength a ts := by
  intro first later
  have no : ¬ simple.compelled a := fun ⟨y,ne,drive⟩ => ne (free.2 y drive)
  have old (t) := tracksActor r a simple keep t a (here t) (.inl ⟨rfl,.inl no⟩)
  have only (t z) (ne : z ≠ a) : r.omission (report r a simple keep) z t := by
    by_cases acts : r.p.active (r.scene t) z
    · apply (omitted r a simple keep t z acts).mpr
      rintro (⟨eq,_⟩|⟨_,drive⟩)
      · exact ne eq
      exact ne (free.2 z drive)
    exact ⟨_,rfl,acts⟩
  have loss (t) : r.omission (report r a complex keep) a t ↔ ¬ keep t := by
    rw [omitted r a complex keep t a (here t)]
    simp [track,forced]
  obtain ⟨y,ne,drive⟩ := forced
  obtain ⟨works,on⟩ := contributes y ne drive
  have fresh (t) := tracksActor r a complex keep t y (on t) (.inr ⟨ne,drive⟩)
  obtain ⟨both,retain,_,part,_⟩ := III.changedAttribution r (report r a simple keep)
    (report r a complex keep) ne agent works old fresh
  refine ⟨fun t => ⟨(both t).1,(retain t).trans ((not_congr (loss t)).trans
    (Classical.not_not))⟩,⟨y,ne,drive,fun t => (both t).2⟩,part.trans (exists_congr loss),?_⟩
  rintro u v (_|⟨t,ts⟩) nonempty fixed
  · exact (nonempty rfl).elim
  exact (r.shares u v ne only works (t := t) (by simp) (fresh t) fixed).2

end Ethica.Proofs.III
