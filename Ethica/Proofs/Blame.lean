import Ethica.Proofs.Witnessing

namespace Ethica.Proofs.III

open PartIII Affect

variable {Y : Type} {v : Outlook Y} {d : Rehearsal} {sender : v.c.a.Entity}

theorem Testimony.repeatsLoss (r : Testimony d v.c.object sender)
    (pain : 0 < d.response.pain) (xs : List v.c.a.Entity) :
    r.repeats xs ↔ d.own.number (r.input xs) < d.own.number (fun _ => False) := by
  have hurt := (d.own.direction d.received).2.2.2.mp pain
  constructor
  · rintro ⟨b,felt,more⟩
    cases b
    · exact (d.own.direction _).2.1.mp more
    · exact (Nat.lt_asymm hurt felt).elim
  · intro less
    exact ⟨false,hurt,(d.own.direction _).2.1.mpr less⟩

namespace Witnessing

variable (w : Witnessing v d sender)

/-- The participants use the same signs in each reconstruction.
They can still detect different changes of power. -/
def agrees (r : Testimony d v.c.object sender) := ∀ xs, w.input xs = r.input xs

theorem agreement (first : w.reads v.c.object) (second : w.reads sender) :
    w.agrees w.report := by
  intro xs
  funext c
  apply propext
  refine ⟨And.left,fun h => ?_⟩
  have shown := d.accurate c h.1.2.1
  exact ⟨h,first c shown,second c shown⟩

def tracks :=
  ∀ xs, d.own.number (w.input xs) < d.own.number (fun _ => False) →
    visible (v := v) (d := d) (w.input xs)

theorem tracksIff (love : v.prior true) (fixed : v.c.noReplacement)
    (pain : 0 < d.response.pain) (r : Testimony d v.c.object sender) (same : w.agrees r) :
    w.tracks ↔ ∀ xs, w.notices xs ↔ r.repeats xs := by
  have test (xs) : r.repeats xs ↔
      d.own.number (w.input xs) < d.own.number (fun _ => False) := by
    rw [r.repeatsLoss pain,same xs]
  have mark (xs) : w.notices xs ↔ visible (v := v) (d := d) (w.input xs) :=
    threshold love fixed _
  refine ⟨fun sees xs => ⟨fun yes => (test xs).mpr (crossed _ _ _ ((mark xs).mp yes)),
    fun loss => (mark xs).mpr (sees xs ((test xs).mp loss))⟩,?_⟩
  exact fun all xs less => (mark xs).mp ((all xs).mpr ((test xs).mpr less))

/-- A version of the relay that needs no premise about innocence.
Agreement on every loss is stronger than agreement on the full scene. -/
theorem transfer (love : v.prior true) (fixed : v.c.noReplacement)
    (ascribed : v.c.a.Entity → Prop)
    (incoming : (withCauses d.observed ascribed).hate v.c.object ())
    (r : Testimony d v.c.object sender) (same : w.agrees r)
    (all : w.tracks) (x : v.c.a.Entity) :
    w.hates x ↔ 0 < (v.reaction d.own d.received).pain ∧
      (withCauses d.response r.names).hate x () := by
  have h := witnessOutlook v love fixed d _ incoming r w
  have pain := h.2.1
  have exactSigns := (w.tracksIff love fixed pain r same).mp all
  have assign : w.changes x ↔ r.names x := by
    simp only [changes,Testimony.names,exactSigns]
  have returned : (withCauses d.response r.names).hate x () ↔ r.names x :=
    (withCausesIff _ _ _ false).trans (and_iff_right pain)
  rw [w.observer love fixed pain,assign,returned,h.2.2.1]

/-- A person newly blamed by the observer can only have changed
a loss already felt by the beloved into one the observer detects. -/
theorem extraBlame (love : v.prior true) (fixed : v.c.noReplacement)
    (pain : 0 < d.response.pain) (r : Testimony d v.c.object sender) (same : w.agrees r)
    (x : v.c.a.Entity) (notNamed : ¬ r.names x) :
    w.hates x ↔ 0 < (v.reaction d.own d.received).pain ∧
      ∃ xs, r.repeats xs ∧ ¬ w.notices xs ∧ w.notices (x :: xs) ∧
        d.own.number (r.input (x :: xs)) < d.own.number (r.input xs) := by
  rw [w.observer love fixed pain,threshold (d := d) love fixed]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨xs,no,yes⟩
    have smaller := (threshold (d := d) love fixed _).mp yes
    have past : r.repeats xs := Classical.byContradiction fun absent =>
      notNamed ⟨xs,absent,(r.repeatsLoss pain _).mpr
        (by rw [← same]; exact crossed _ _ _ smaller)⟩
    refine ⟨xs,past,no,yes,?_⟩
    rw [← same,← same]
    obtain ⟨k,mem,lt,le⟩ := smaller
    exact Nat.lt_of_lt_of_le lt (Nat.le_of_not_gt fun below =>
      no ((threshold (d := d) love fixed _).mpr ⟨k,mem,below,le⟩))
  · rintro ⟨xs,_,no,yes,_⟩
    exact ⟨xs,no,yes⟩

end Witnessing
end Ethica.Proofs.III
