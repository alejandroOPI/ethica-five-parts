import Ethica.Proofs.ReciprocatedHatred
import Ethica.Proofs.ThirdPartyCause

namespace Ethica.Proofs.III

open I II PartII PartIII Affect AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages SupportForImages HinderingImage
open PreservingLove SharedTransition ThirdPartyCause FellowFeeling ApprovalEffort
open ReciprocatedHatred SelfAppraisal

namespace HatredByAffection

variable {F Y C M : Type} {w : Y} {u : Audience F w}

/-- In the lover's reconstruction the beloved is the observer
of III.40. The lover reads signs on the sender through their
own disposition. The beloved must also identify the intended
target, possibly from a less informative description. -/
def witnessed (u : Audience F w) (v : Constitution F) (notes : u.Y → Prop) :
    V.Context Unit u.Y u.Y where
  joy _ := seeks (v.body.change (shown u.frame u.mark u.feeling))
  sadness _ := avoids (v.body.change (shown u.frame u.mark u.feeling))
  withIdea _ := notes
  presents := Eq

def recognized {Z : Type} (code : Z → C) (notes : Z → Prop) (y : Z) :=
  ∀ z, code y = code z → notes z

theorem target (v : Constitution F) (sender : v.alike u.pictured)
    {notes : u.Y → Prop} (hate : (witnessed u v notes).hate u.observer.subject ())
    (code : u.Y → C) :
    (incoming u (recognized code notes)).hate u.observer.subject () ↔
      Profiles.Settled code notes u.observer.subject := by
  obtain ⟨pain,_,mem,rfl⟩ := hate
  have shared := FellowFeeling.echo sender (input := shown u.frame u.mark u.feeling)
    (source := shown u.frame u.mark u.feeling) (fun _ _ => Iff.rfl)
  constructor
  · rintro ⟨_,_,read,rfl⟩ z same
    exact propext (iff_of_true mem (read _ same))
  intro know
  exact ⟨shared.2.1.mp pain,_,fun z same => (know z same).mp mem,rfl⟩

/-- The lover reconstructs the beloved's possible movements
from the same sign explanations the beloved considers. None is
the comparison without any display. Some s is a scene in which
the sign rules are applied to the contributions in s. -/
abbrev SceneFor (u : Audience F w) := Option (u.Y → Prop)

def picture (u : Audience F w) : Picture (SceneFor u) u.Y where
  prior _ := none
  active s y := ∃ row, s = some row ∧ row y
  without s y := s.map fun row => omitAct row y
  absent := by
    rintro (_|row) y ⟨_,eq,on⟩
    · contradiction
    cases eq
    exact on.2 rfl
  others := by
    rintro (_|row) y z ne
    · simp
    simp [omitAct,Ne.symm ne]

variable (r : Reading u) (v : Constitution F)

def signs : SceneFor u → F → Prop
  | none => fun _ => False
  | some row => predicts r.story row

def count (s : SceneFor u) := v.body.number (signs r s)
def moves (s : SceneFor u) := v.body.available (signs r s)
theorem capacity (s : SceneFor u) : Capacity (moves r v s) (count r v s) :=
  v.body.a.countBody _

/-- Measure the beloved's actual copied loss on the lover's
scale of movements. This direction does not require innocence. -/
theorem loss (beloved : v.alike u.own) :
    avoids u.response ↔ count r v (some r.scene) < count r v none := by
  obtain ⟨_,_,copy,_⟩ := u.imitation
  have transfer (input) : v.body.number input = u.pictured.body.number input :=
    (v.body.sameNumber _ (v.similar _ beloved) input).trans
      (u.own.body.sameNumber _ (u.own.similar _ u.like) input)
  change avoids u.response ↔ v.body.number (predicts r.story r.scene) <
    v.body.number (fun _ => False)
  rw [copy.2.1,(u.pictured.body.direction _).2.1,transfer,transfer,u.pictured.limited r.fits]

theorem restored (beloved : v.alike u.own) (answer : r.reply.hate u.spectator ()) :
    count r v none ≤ count r v ((picture u).without (some r.scene) u.spectator) := by
  obtain ⟨pain,y,⟨_,_,absent⟩,eq⟩ := answer
  change y = u.spectator at eq
  subst y
  have same := v.body.sameNumber _ (v.similar _ beloved)
  change v.body.number (fun _ => False) ≤ v.body.number (r.without u.spectator)
  rw [same,same]
  exact Nat.le_of_not_lt (mt (u.own.body.direction _).2.1.mpr (absent pain))

/-- The beloved's return of hatred makes the omission of the
sender remove the loss. Hence it strictly improves the count
relative to the displayed scene. -/
theorem credited (beloved : v.alike u.own) (answer : r.reply.hate u.spectator ()) :
    (picture u).depicts (count r v) (some r.scene) u.spectator false := by
  have drop := (loss r v beloved).mp answer.1
  have less := restored r v beloved answer
  refine ⟨⟨_,rfl,?_⟩,drop,Nat.lt_of_lt_of_le drop less⟩
  apply Classical.byContradiction
  intro off
  have eq : (picture u).without (some r.scene) u.spectator = some r.scene := by
    apply congrArg some
    funext y
    exact propext ⟨And.left,fun on => ⟨on,fun eq => off (eq ▸ on)⟩⟩
  rw [eq] at less
  exact Nat.not_le_of_gt drop less

def resolve (tests : List Nat) (read : SceneFor u → M) :=
  Profiles.Settled read ((picture u).role (count r v) u.spectator) (some r.scene) ∧
    ∀ s, read (some r.scene) = read s →
      (picture u).legible (count r v) tests u.spectator s

/-- Three items suffice in the lover's report. There is no need
to retain the whole display, nor to distinguish any two outsiders. -/
def record (s : SceneFor u) :=
  ((picture u).active s u.spectator, count r v s,
    count r v ((picture u).without s u.spectator))

theorem enough (beloved : v.alike u.own) (answer : r.reply.hate u.spectator ())
    (tests : List Nat) {read : SceneFor u → M}
    (kept : Profiles.Settled read (record r v) (some r.scene)) :
    resolve r v tests read ↔ crosses tests (count r v (some r.scene)) (count r v none) := by
  obtain ⟨active,below,_⟩ := credited r v beloved answer
  have back := restored r v beloved answer
  change count r v (some r.scene) < count r v none at below
  have both := Nat.lt_of_lt_of_le below back
  constructor
  · exact fun yes => (yes.2 _ rfl).1.2 below
  intro test
  have more : crosses tests (count r v (some r.scene))
      (count r v ((picture u).without (some r.scene) u.spectator)) := by
    obtain ⟨k,key,lt,le⟩ := test
    exact ⟨k,key,lt,Nat.le_trans le back⟩
  constructor
  · intro s same
    have data := kept s same
    simp only [record,Prod.mk.injEq] at data
    apply propext
    refine iff_of_true ⟨false,active,below,both⟩ ⟨false,data.1.mp active,?_,?_⟩
    · exact data.2.1 ▸ below
    change count r v s < count r v ((picture u).without s u.spectator)
    rw [← data.2.1,← data.2.2]
    exact both
  intro s same
  have data := kept s same
  simp only [record,Prod.mk.injEq] at data
  change separates tests (count r v none) (count r v s) ∧
    separates tests (count r v ((picture u).without s u.spectator)) (count r v s)
  rw [← data.2.1,← data.2.2]
  exact ⟨⟨fun lt => (Nat.lt_asymm below lt).elim,fun _ => test⟩,
    ⟨fun lt => (Nat.lt_asymm both lt).elim,fun _ => more⟩⟩

variable {Z : Type} {mind : Nat → Z → Prop} {token : Z} {image : Nat → Prop} {n l : Nat}
    (tests : List Nat) {trial : SceneFor u → Nat → Nat}

theorem sadness (yes : image n) (no : ¬ image l) (change : new (mind l) (mind n) token)
    (reports : ∀ s, Graded image n l tests (moves r v s) (trial s)) (read : SceneFor u → M) :
    ((picture u).context (fun s => exercised mind token tests (trial s)) read).sadness
      (some r.scene) ↔ crosses tests (count r v (some r.scene)) (count r v none) := by
  change exercised mind token tests (trial (some r.scene)) < exercised mind token tests (trial none) ↔ _
  rw [counted yes no change (capacity r v _) (reports _),
    counted yes no change (capacity r v _) (reports _),slotOrder (by decide : 0 < 1)]

/-- Translate a pictured agent back into the lover's vocabulary. -/
def translate {X : Type} (assign : u.Y → X)
    (c : V.Context (SceneFor u) M u.Y) : V.Context (SceneFor u) M X where
  joy := c.joy
  sadness := c.sadness
  withIdea := c.withIdea
  presents idea x := ∃ y, assign y = x ∧ c.presents idea y

theorem unique {X : Type} (assign : u.Y → X)
    (one : ∀ y, assign y = assign u.spectator → y = u.spectator)
    (c : V.Context (SceneFor u) M u.Y) (s : SceneFor u) :
    (translate (u := u) assign c).hate (assign u.spectator) s ↔ c.hate u.spectator s := by
  constructor
  · rintro ⟨sad,p,seen,y,eq,source⟩
    exact ⟨sad,p,seen,one y eq ▸ source⟩
  rintro ⟨sad,p,seen,source⟩
  exact ⟨sad,p,seen,_,rfl,source⟩

end HatredByAffection

variable {X A W O S N Act K R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K R} {out : Output X K R}
  {d : Trials o Nat} {before : Trials o S} {n j l : Nat} {a e x z : X}
  {excludes : X → X → Prop}

open HatredByAffection

/-- III.45. Model the lover's image of the encounter, including
the beloved's point of view. The identification map assigns the
beloved and sender distinct roles in the lover's setting. -/
theorem p45 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (love : (encounter d before r panel j e).love x ())
    (replayed : SharedTransition.ReplayEvidence (d := d) (r := r) (panel := panel) (before := before)
      (j := j) (n := n) (e := e) (x := x) (excludes := excludes))
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (contrast : SharedTransition.ExclusionEvidence (d := d) (r := r) (panel := panel) (before := before)
      (members := members) (q := q) (j := j) (n := n) (l := l) (x := x) (excludes := excludes))
    {F Y C M : Type} {w : Y} {u : Audience F w} (story : Reading u)
    (memory : Reading.Memory u) (viewer : Constitution F)
    (sender : viewer.alike u.pictured) (beloved : viewer.alike u.own)
    (assign : u.Y → X) (roles : assign u.observer.subject = x)
    (one : ∀ y, assign y = assign u.spectator → y = u.spectator)
    {notes : u.Y → Prop} (hostile : (witnessed u viewer notes).hate u.observer.subject ())
    {code : u.Y → C} (known : Profiles.Settled code notes u.observer.subject)
    (free : story.unearned memory false) {acts : List u.Y}
    (prior : ∀ a ∈ acts, ∃ t, memory.earlier a t)
    (cover : story.covers acts) (meet : story.refines acts)
    (tests : List Nat) (read : SceneFor u → M) {trial : SceneFor u → Nat → Nat}
    (reports : ∀ s, Graded (fun k => presents d o.subject (signature i) excludes j e k x)
      n l tests (moves story viewer s) (trial s)) :
    assign u.spectator ≠ x ∧ story.reply.hate u.spectator () ∧ pursuit d q t m out (signature i) e n ∧
    ∃ a, new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      let power := fun s => exercised (fun k => thinking (atTime d k) r panel)
        (i.idea a) tests (trial s)
      let feels := translate (u := u) assign ((picture u).context power read)
      (feels.sadness (some story.scene) ↔
        crosses tests (count story viewer (some story.scene)) (count story viewer none)) ∧
      (feels.hate (assign u.spectator) (some story.scene) ↔
         resolve story viewer tests read) := by
  obtain ⟨inside,minimal,against,tight,other⟩ := contrast
  obtain ⟨need,base,first,later,shared,affirm,clear,play,now,controlled⟩ := replayed
  have received := (target viewer sender hostile code).mpr known
  obtain ⟨_,_,returned⟩ := III.p40 story memory received free prior cover meet
  have blame := credited story viewer beloved returned
  obtain ⟨work,a,_,_,_,_,_,_,_,change,yes,no,_⟩ :=
    III.p21 h op reg love need base first later shared affirm clear play now controlled
      view dates law within inside minimal against tight other
  have test := thirdPartyReports (mind := fun k => thinking (atTime d k) r panel)
    yes no change (picture u) (count story viewer) tests read (capacity story viewer) reports blame
  exact ⟨fun eq => u.distinct (one _ (roles.trans eq.symm)),returned,work,a,change,
    sadness story viewer tests yes no change reports read,
    (HatredByAffection.unique (u := u) assign one _ _).trans test⟩

end Ethica.Proofs.III
