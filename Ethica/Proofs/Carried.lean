import Ethica.Proofs.Blame
import Ethica.Proofs.Names

namespace Ethica.Proofs.III.Witnessing

open ImageOf PartIII Affect

variable {Y G O : Type} {v : Outlook Y} {d : Rehearsal} {sender : v.c.a.Entity}
  (w : Witnessing v d sender) (j : II.Judgment v.c.a.Entity O G)

/-- One report under the sender's group name. A bystander may
introduce the name independently of the observer's attribution.
No other meeting or feeling enters this memory. -/
def archive (mentioned : Prop) : Names v.c.a.Entity G where
  met t x c := t = 0 ∧ x = sender ∧ c = j.reality sender ∧ (mentioned ∨ w.changes sender)
  felt t a := t = 0 ∧ a = v.reaction d.own d.received
  cause t x c a := t = 0 ∧ x = sender ∧ c = j.reality sender ∧
    a = v.reaction d.own d.received ∧ w.changes sender

variable (mentioned : Prop)

theorem entry (g : G) (a : Affect) :
    (w.archive j mentioned).paired 1 g a ↔
      g = j.reality sender ∧ (mentioned ∨ w.changes sender) ∧
      a = v.reaction d.own d.received := by
  constructor
  · rintro ⟨_,_,_,⟨_,_,group,named⟩,_,felt⟩
    exact ⟨group,named,felt⟩
  · rintro ⟨group,named,felt⟩
    exact ⟨sender,0,Nat.zero_lt_one,⟨rfl,rfl,group,named⟩,rfl,felt⟩

/-- If only causal descriptions are recorded, the new hatred
depends on the observer's blame. An incidental mention can pair
the label with the very same pain when no such blame was present. -/
theorem carries (love : v.prior true) (fixed : v.c.noReplacement)
    (pain : 0 < d.response.pain) (bg : G → Prop) (y : v.c.a.Entity) :
    ((w.archive j mentioned).test j bg).hate 1 (person y) ↔
      j.interpret (j.signal y) = j.reality sender ∧ ¬ bg (j.reality sender) ∧
      (w.hates sender ∨ mentioned ∧ 0 < (v.reaction d.own d.received).pain) := by
  let a := v.reaction d.own d.received
  have start : w.hates sender ↔ 0 < a.pain ∧ w.changes sender :=
    (w.observer love fixed pain sender).trans
      (and_congr_left fun _ => (threshold (d := d) love fixed _).symm)
  rw [((w.archive j mentioned).attitudes j 1 bg _).2]
  constructor
  · rintro ⟨b,paired,clear,hurt⟩
    obtain ⟨group,named,rfl⟩ := (w.entry j mentioned _ b).mp paired
    exact ⟨group,fun here => clear ⟨_,here,(w.entry j mentioned _ _).mpr ⟨rfl,named,rfl⟩⟩,
      named.elim (fun said => Or.inr ⟨said,hurt⟩) (fun blame => Or.inl (start.mpr ⟨hurt,blame⟩))⟩
  · rintro ⟨group,clear,why⟩
    have both : 0 < a.pain ∧ (mentioned ∨ w.changes sender) := by
      rcases why with hate|⟨said,hurt⟩
      · exact ⟨(start.mp hate).1,Or.inr (start.mp hate).2⟩
      · exact ⟨hurt,Or.inl said⟩
    refine ⟨a,(w.entry j mentioned _ _).mpr ⟨group,both.2,rfl⟩,?_,both.1⟩
    rintro ⟨c,background,paired⟩
    exact clear (((w.entry j mentioned c a).mp paired).1 ▸ background)

/-- From a friendly observer's perception of an injury in III.45
to everyone reached by a single remembered name in III.46. -/
theorem fromHostility (love : v.prior true) (fixed : v.c.noReplacement)
    (ascribed : v.c.a.Entity → Prop)
    (incoming : (withCauses d.observed ascribed).hate v.c.object ())
    (inner : Testimony d v.c.object sender)
    (different : j.reality sender ≠ j.reality v.c.viewer.body)
    (seen : visible (v := v) (d := d) d.received) (decisive : w.changes sender)
    (bg : G → Prop) :
    let g := j.reality sender
    let r := w.archive j False
    let a := v.reaction d.own d.received
    w.hates sender ∧ (r.images j).hate 0 (visitor sender g) ∧
    (r.robust j 1 bg g a ↔ ¬ bg g ∧
      ∀ y, j.reality y = g → ¬ II.CanDoubt j y) ∧
    (∀ y, (r.test j bg).hate 1 (person y) ↔ j.interpret (j.signal y) = g ∧ ¬ bg g) := by
  intro g r a
  have h := witnessOutlook v love fixed d _ incoming inner w
  have feels := h.2.2.1.mpr seen
  have blame := h.2.2.2.1.mpr ⟨seen,decisive⟩
  have out := classifiedSigns r j different Nat.zero_lt_one
    ⟨rfl,rfl,rfl,Or.inr decisive⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl,decisive⟩ (Or.inr feels) bg
  have unique c (pair : r.paired 1 c a) := ((w.entry j False c a).mp pair).1
  have mask : r.masked 1 bg a ↔ bg g := by
    exact ⟨fun ⟨c,yes,pair⟩ => (show c = g from unique c pair) ▸ yes,fun here =>
      ⟨_,here,(w.entry j False _ _).mpr ⟨rfl,Or.inr decisive,rfl⟩⟩⟩
  have all := (out.2.2.2.2.2 unique).2.1
  refine ⟨blame,out.1.2 feels,all.trans (and_congr_left fun _ => not_congr mask),?_⟩
  intro y
  exact (w.carries j False love fixed h.2.1 bg y).trans
    (and_congr_right fun _ => and_iff_left (Or.inl blame))

end Ethica.Proofs.III.Witnessing
