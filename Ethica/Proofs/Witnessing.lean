import Ethica.Proofs.Conflict

namespace Ethica.Proofs.III

open PartIII Affect

variable {Y : Type} {v : Outlook Y} {d : Rehearsal} {sender : v.c.a.Entity}

/-- In the observer's picture, the beloved is the recipient of
the signs. The two people can explain those signs differently.
A mark can be familiar in one person's case but not another's. -/
structure Witnessing (v : Outlook Y) (d : Rehearsal) (sender : v.c.a.Entity) where
  outside : sender ≠ v.c.viewer.body
  report : Testimony d v.c.object sender
  familiar : v.c.a.Entity → d.Cue → Prop

namespace Witnessing

variable (w : Witnessing v d sender)

def shares (x : v.c.a.Entity) (c : d.Cue) :=
  w.familiar v.c.viewer.body c ∧ w.familiar x c

def alike (x : v.c.a.Entity) := ∃ c, d.shown c ∧ w.shares x c
def reads (x : v.c.a.Entity) := ∀ c, d.shown c → w.shares x c

/-- Vary the sources of the signs, keeping the beloved's response
to any given collection of signs fixed. -/
def input (xs : List v.c.a.Entity) (c : d.Cue) :=
  w.report.input xs c ∧ w.shares v.c.object c ∧ w.shares sender c

def notices (xs : List v.c.a.Entity) :=
  0 < (v.reaction d.own (w.input xs)).pain

def changes (x : v.c.a.Entity) :=
  ∃ xs, ¬ w.notices xs ∧ w.notices (x :: xs)

def visible (s : d.Cue → Prop) :=
  crosses v.tests (d.own.number s) (d.own.number (fun _ => False))

theorem threshold (love : v.prior true) (fixed : v.c.noReplacement) (s : d.Cue → Prop) :
    0 < (v.reaction d.own s).pain ↔ visible (v := v) (d := d) s :=
  (show 0 < (v.reaction d.own s).pain ↔ v.power (d.own.number s) <
    v.power (d.own.number (fun _ => False)) from ⟨Nat.lt_of_sub_pos,Nat.sub_pos_of_lt⟩).trans ((outlookLove v love fixed d.own).2.1 _ _)

/-- A candidate explanation adds a person to a background of
sources on which the observer registered no loss. The resulting
loss in the beloved can still escape the observer's attention. -/
def reasons : Explanation v.c.a.Entity where
  Thought := v.c.a.Entity × List v.c.a.Entity
  occurs p := ¬ w.notices p.2 ∧
    d.own.number (w.input (p.1 :: p.2)) < d.own.number (fun _ => False)
  names p x := p.1 = x
  omitted p := ¬ w.notices (p.1 :: p.2)

def hates (x : v.c.a.Entity) :=
  (w.reasons.accompanies (v.reaction d.own d.received)).hate x ()

theorem keeps (love : v.prior true) (fixed : v.c.noReplacement) (x : v.c.a.Entity) :
    ¬ w.reasons.lost x ↔ w.changes x := by
  constructor
  · intro keep
    apply Classical.byContradiction
    intro none
    apply keep
    rintro ⟨y,xs⟩ ⟨blank,_⟩ eq hit
    change y = x at eq
    subst y
    exact none ⟨xs,blank,hit⟩
  · rintro ⟨xs,blank,hit⟩ lost
    have loss := crossed _ _ _ ((threshold love fixed _).mp hit)
    exact lost (x,xs) ⟨blank,loss⟩ rfl hit

theorem empty : ¬ w.notices [] := by
  have eq : w.input [] = fun _ => False := by funext c; simp [input,Testimony.input]
  simp [notices,eq,Outlook.reaction]

/-- The initiator acting alone restores the display exactly when
the report supplies it and both people are legible on every mark. -/
theorem allMarks :
    w.input [sender] = d.received ↔
      w.report.presented ∧ w.report.unearned ∧ w.reads v.c.object ∧ w.reads sender := by
  have hit (c) (h : d.shown c) : d.received c := by
    rw [(d.toDisplay.intact d.accurate).mpr d.openMarks]; exact h
  constructor
  · intro eq
    have full (c) (h : d.shown c) : w.input [sender] c := by rw [eq]; exact hit c h
    have report : w.report.input [sender] = d.received := by
      funext c
      exact propext ⟨fun h => h.1,fun h => (full c (d.accurate _ h.2.1)).1⟩
    exact ⟨(w.report.exactInput.mp report).1,(w.report.exactInput.mp report).2,
      fun c h => (full c h).2.1,fun c h => (full c h).2.2⟩
  · rintro ⟨clear,free,first,second⟩
    funext c
    apply propext
    refine ⟨fun h => h.1.1,fun h => ?_⟩
    have shown := d.accurate c h.2.1
    exact ⟨by rw [w.report.exactInput.mpr ⟨clear,free⟩]; exact h,
      first c shown,second c shown⟩

theorem needed (x : v.c.a.Entity) (blame : w.changes x) :
    ∃ c, d.shown c ∧ w.shares v.c.object c ∧ w.shares sender c ∧ w.report.supplies x c := by
  obtain ⟨xs,no,yes⟩ := blame
  apply Classical.byContradiction
  intro none
  have same : w.input (x :: xs) = w.input xs := by
    funext c
    apply propext
    constructor
    · rintro ⟨⟨h,notEarned,y,mem,given⟩,a,b⟩
      rcases List.mem_cons.mp mem with rfl|later
      · exact (none ⟨c,d.accurate c h.2.1,a,b,given⟩).elim
      · exact ⟨⟨h,notEarned,y,later,given⟩,a,b⟩
    · rintro ⟨⟨h,notEarned,y,mem,given⟩,a,b⟩
      exact ⟨⟨h,notEarned,y,List.mem_cons_of_mem _ mem,given⟩,a,b⟩
  exact no (by unfold notices at *; rw [same] at yes; exact yes)

theorem observer (love : v.prior true) (fixed : v.c.noReplacement)
    (pain : 0 < d.response.pain) (x : v.c.a.Entity) :
    w.hates x ↔ visible (v := v) (d := d) d.received ∧ w.changes x := by
  have visibleIff := threshold (d := d) love fixed d.received
  constructor
  · intro hate
    exact ⟨visibleIff.mp hate.1,(w.keeps love fixed x).mp
      ((w.reasons.identified x _).2.mp hate).2⟩
  · rintro ⟨seen,blame⟩
    have notice : v.distinguishes d.own d.received := by
      have smaller := crossed _ _ _ seen
      exact ⟨fun more => (Nat.lt_asymm smaller more).elim,fun _ => seen⟩
    have survives := (w.keeps love fixed x).mpr blame
    have pictured : w.reasons.pictured x := by
      obtain ⟨p,h,id⟩ := (w.reasons.remains x (v.reaction d.own d.received)).mpr survives
      exact ⟨p,h.1,id⟩
    exact (outlookCredit v love fixed _ _ notice w.reasons x pictured).2.1.mpr ⟨pain,survives⟩

end Witnessing

/-- III.45. Distinguish the beloved's explanation from the
observer's. The first clause recovers the textual use of III.40.
The observer can register the same injury even without reciprocity. -/
theorem witnessOutlook (v : Outlook Y) (love : v.prior true) (fixed : v.c.noReplacement)
    (d : Rehearsal) {sender : v.c.a.Entity} (ascribed : v.c.a.Entity → Prop)
    (incoming : (withCauses d.observed ascribed).hate v.c.object ())
    (inner : Testimony d v.c.object sender) (w : Witnessing v d sender) :
    let feels := v.reaction d.own d.received
    let sees := Witnessing.visible (v := v) (d := d) d.received
    (inner.presented → inner.unearned → (withCauses d.response inner.names).hate sender ()) ∧
    0 < d.response.pain ∧ (0 < feels.pain ↔ sees) ∧
    (w.hates sender ↔ sees ∧ w.changes sender) ∧
    (w.hates sender → w.alike v.c.object ∧ w.alike sender) ∧
    (w.report.presented → w.report.unearned → w.reads v.c.object → w.reads sender →
      (w.hates sender ↔ sees)) := by
  intro feels sees
  have hurt := (imitationDisplay d.toDisplay d.alike d.accurate d.openMarks).2.2.2.mpr incoming.1
  have criterion := w.observer love fixed hurt sender
  have mark := Witnessing.threshold (d := d) love fixed d.received
  refine ⟨fun clear no => (echoOfHatred d _ _ _ incoming inner clear no).1,
    hurt,mark,criterion,?_,?_⟩
  · intro hate
    obtain ⟨c,shown,a,b,_⟩ := w.needed _ (criterion.mp hate).2
    exact ⟨⟨c,shown,a⟩,⟨c,shown,b⟩⟩
  · intro clear no a b
    have full := w.allMarks.mpr ⟨clear,no,a,b⟩
    refine ⟨fun hate => (criterion.mp hate).1,fun seen =>
      criterion.mpr ⟨seen,[],w.empty,?_⟩⟩
    rw [Witnessing.notices,full]
    exact mark.mpr seen

end Ethica.Proofs.III
