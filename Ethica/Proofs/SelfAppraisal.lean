import Ethica.Proofs.FellowFeeling
import Ethica.Proofs.KnowingIdeas

namespace Ethica.Proofs.III

open I II PartII PartIII Affect Imagery ImaginedAffection BodilyDispositions FellowFeeling

variable {X A W O F : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {r : CausalAccount f} {d : Trials o Nat} {t j n : Nat} {a x y u e : X}
  {excludes : X → X → Prop} {mark : F → X} {inhibit : F → Prop}

namespace SelfAppraisal

/-- A deed is a registered movement to which the agent's body
contributed. Its date can precede the current impression. The
history map retrieves the earlier occasion in each alternative. -/
def owns (r : CausalAccount f) (view : Form.Display o) (back : W → W) (w : W) (a : X) :=
  SelfAccess.knowsSelf i o.subject (view.atLevel 1) w ∧
  Knows (fun s v => view.atLevel 1 s = view.atLevel 1 v)
    (fun v => f.holds (back v) (i.idea o.subject) ∧
      IdeaEvents.input r (back v) o.subject a) w

/-- Use the positive directions of II.19 and II.23 twice.
Retention concerns information about the earlier occasion, with
no requirement about the effect of the deed on anyone else. -/
theorem remember (reg : d.Registered r o.subject) (deed : d.event t o.subject a)
    (now : d.event n o.subject e) (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (back : W → W) (past : back (d.date n) = d.date t)
    (retain : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      view.atLevel 1 (back (d.date n)) = view.atLevel 1 (back v)) :
    owns r view back (d.date n) a := by
  have self := fun {s z} (ev : d.event s o.subject z) =>
    (SelfAccess.transfer i o.subject _ _ _ dates (view.same 1 (d.date s))).mpr
      (BodilyKnowledge.byEvent d reg o.includes ev)
  refine ⟨self now,?_⟩
  intro v same
  have old := retain v same
  rw [past] at old
  obtain ⟨req,law,body,all⟩ := (reg.laws t).active _ _ o.includes deed
  exact ⟨self deed _ old,req,law,body,fun z mem =>
    (reg.laws t).stable _ _ o.includes deed z (all _ mem) _ ((view.same 1 _ _).mp old)⟩

/-- A weak factive test. Did this movement lie on a causal
path to the other person's present affection? No sufficiency
or exclusive agency is required. -/
def knowsLink (r : CausalAccount f) (view : Form.Display o) (back : W → W) (w : W) (a u : X) :=
  Knows (fun s v => view.atLevel 1 s = view.atLevel 1 v)
    (fun v => IdeaEvents.input r (back v) o.subject a ∧ Path f.cause a u ∧ f.holds v u) w

/-- For a current contact registration settles even the presence
of the other's affection. In a fixed causal frame the remaining
condition is exactly the path. -/
theorem linkIff {view : Form.Display o} {back : W → W}
    (reg : d.Registered r o.subject) (hit : contact d.event r d.date n o.subject u e)
    (own : owns r view back (d.date n) a) :
    knowsLink r view back (d.date n) a u ↔ Path f.cause a u := by
  refine ⟨fun know => (know _ rfl).2.1,?_⟩
  intro path v same
  obtain ⟨ev,_,req,_,_,source,all⟩ := hit
  exact ⟨(own.2 v same).2,path,
    r.present _ _ _ ((reg.laws n).stable _ _ o.includes ev _ (all u source) _
      ((view.same 1 _ _).mp same))⟩

/-- The observer's imagined explanations of signs. Each sign
can have several sufficient sets of antecedents. These rules
need not be physical laws of either participant. -/
abbrev Story (X F : Type) := F → (X → Prop) → Prop

def predicts (story : Story X F) (scene : X → Prop) (k : F) :=
  ∃ req, story k req ∧ ∀ z, req z → scene z

def omitAct (scene : X → Prop) (a : X) := fun z => scene z ∧ z ≠ a

/-- Exact condition for suppression of an individual sign.
Deleting one sufficient explanation leaves any backups intact. -/
theorem erased (story : Story X F) (scene : X → Prop) (k : F) (a : X) :
    ¬ predicts story (omitAct scene a) k ↔
    ∀ req, story k req → (∀ z, req z → scene z) → req a := by
  refine ⟨fun no req law on => Classical.byContradiction fun absent =>
    no ⟨req,law,fun z mem => ⟨on z mem,fun eq => absent (eq ▸ mem)⟩⟩,?_⟩
  rintro need ⟨req,law,on⟩
  exact (on _ (need req law (fun z mem => (on z mem).1))).2 rfl

/-- On the selected interpretation, imagining myself as cause
compares the affect felt with the affect the same disposition
would have on the remaining imagined signs. -/
def credits (sign : Affect → Prop) (own : Prop) (felt : Affect)
    (p : Constitution F) (without : F → Prop) :=
  own ∧ sign felt ∧ ¬ sign (p.body.change without)

/-- Exact test for either direction, including stories with
alternative causes. Neither direction demands that all signs
disappear, or that the attribution be correct. -/
theorem contrast {p q : Constitution F} {felt pictured : Affect} {own : Prop}
    (like : p.alike q) (same : echoes felt pictured) (me : own) (without : F → Prop) :
    (credits seeks own felt p without ↔ seeks pictured ∧ ¬ seeks (q.body.change without)) ∧
    (credits avoids own felt p without ↔ avoids pictured ∧ ¬ avoids (q.body.change without)) := by
  have control := echo like (input := without) (source := without) (fun _ _ => Iff.rfl)
  simp only [credits,me,true_and,same.1,same.2.1,control.1,control.2.1]

end SelfAppraisal

open SelfAppraisal

/-- III.30. A sufficient explanation of the pictured reaction
uses the remembered deed in every active route to a consulted
sign. Its omission restores the baseline on those tests alone.
The reversal in the scholium concerns the other's real response. -/
theorem p30 {q : X} (h : Ground f) (reg : d.Registered r o.subject)
    (deed : d.event t o.subject a) (prior : t < j)
    (other : contact d.event r d.date j x y u)
    (hit : contact d.event r d.date j o.subject u e)
    (identify : (q = e ∧ f.needs e x) ∨ (q = u ∧ d.event j o.subject u))
    (later : j ≤ n) (clear : ¬ veto d o.subject excludes n u)
    (unopposed : ¬ veto d o.subject excludes n x)
    (cover : j < n → covered d o.subject (signature i) e n ∧
      covered d o.subject (signature i) q n)
    (detect : j < n → DetectsEarlier d o.subject n)
    (bodies : X → Constitution F) (pictured : Constitution F)
    (like : (bodies o.subject).alike pictured)
    (safe : separate d n (bodies o.subject) mark u) (neutral : ∀ k, (bodies o.subject).tests k → shown f mark u k → ¬ inhibit k)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (back : W → W) (past : back (d.date n) = d.date t)
    (retain : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      view.atLevel 1 (back (d.date n)) = view.atLevel 1 (back v))
    (story : Story X F) (scene : X → Prop)
    (fits : ∀ k, pictured.tests k → (predicts story scene k ↔ shown f mark u k))
    (depends : ∀ k, pictured.tests k → shown f mark u k →
      ∀ req, story k req → (∀ z, req z → scene z) → req a) :
    let own := owns r view back (d.date n) a
    let felt := (bodies o.subject).body.change (FellowFeeling.received d n mark inhibit)
    let picturedChange := pictured.body.change (shown f mark u)
    let without := predicts story (omitAct scene a)
    own ∧ presents d o.subject (signature i) excludes j q n x ∧
      (credits seeks own felt (bodies o.subject) without ↔ seeks picturedChange) ∧
      (credits avoids own felt (bodies o.subject) without ↔ avoids picturedChange) ∧
      (seeks picturedChange ∨ avoids picturedChange → scene a ∧
        ∃ k, pictured.tests k ∧ predicts story scene k ∧ ¬ without k) ∧
      t < n ∧ (d.during t).sees (i.idea a) := by
  obtain ⟨person,_,z,act,_,_,_,_,copy,_⟩ :=
    III.p27 h reg other hit identify later clear unopposed cover detect
      bodies pictured like safe neutral
  have mine := remember reg deed act.event view dates back past retain
  have test := contrast like copy mine (predicts story (omitAct scene a))
  have none (k) (used : pictured.tests k) : ¬ predicts story (omitAct scene a) k := by
    apply (erased _ _ _ _).mpr
    intro req law on
    exact depends k used ((fits k used).mp ⟨req,law,on⟩) req law on
  have base := pictured.limited (b := fun _ => False)
    (fun k used => iff_false_intro (none k used))
  obtain ⟨up,down,_⟩ := pictured.body.direction (predicts story (omitAct scene a))
  rw [base] at up down
  refine ⟨mine,person,test.1.trans (and_iff_left (mt up.mp (Nat.lt_irrefl _))),
    test.2.trans (and_iff_left (mt down.mp (Nat.lt_irrefl _))),?_,
    Nat.lt_of_lt_of_le prior later,d.represented h reg t a deed⟩
  intro sign
  have active : ∃ k, pictured.tests k ∧ shown f mark u k := by
    apply Classical.byContradiction
    intro missing
    have unchanged := pictured.limited (a := shown f mark u) (b := fun _ => False)
      (fun k used => iff_false_intro (fun yes => missing ⟨k,used,yes⟩))
    obtain ⟨gain,loss,_⟩ := pictured.body.direction (shown f mark u)
    rw [unchanged] at gain loss
    exact sign.elim (mt gain.mp (Nat.lt_irrefl _)) (mt loss.mp (Nat.lt_irrefl _))
  obtain ⟨k,used,yes⟩ := active
  obtain ⟨req,law,on⟩ := (fits k used).mpr yes
  exact ⟨on a (depends k used yes req law on),k,used,⟨req,law,on⟩,none k used⟩

end Ethica.Proofs.III
