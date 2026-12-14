import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.SelfAppraisal

namespace Ethica.Proofs.III

open I II PartII PartIII Affect Imagery ImaginedAffection FellowFeeling
open FavouredBelief ApprovalEffort PromotingAction PowerVariation HelpfulImage
open PreservingLove PursuingImages SelfAppraisal

variable {F X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X}

namespace RequitedLove

/-- The episode of loving the spectator and the trial of
performing for them can use different bodily measurements.
Identify the two participants in the audience scene. -/
structure Bond (u : Audience F x) where
  B : Type
  Attribute : Type
  State : Type
  Report : Type
  frame : Frame B Attribute State
  ideas : Ideas frame
  viewer : Observer ideas Report
  trials : Trials viewer Nat
  account : CausalAccount frame
  ground : Ground frame
  registered : trials.Registered account viewer.subject
  checks : B → Prop
  person : B
  movement : B
  names : B → u.Y
  lover : names viewer.subject = u.observer.subject
  beloved : names person = u.spectator
  reflection : Occasion trials account checks person movement true

variable {u : Audience F x}

namespace Bond

variable (b : Bond u)

abbrev occasion (n : Nat) := atTime b.trials n
def loves := (encounter b.trials (b.occasion b.reflection.base) b.account b.checks
  b.reflection.start b.reflection.e).love b.person ()

def attends := ∃ z, b.trials.event b.reflection.date b.viewer.subject z ∧
  IncludesNature b.frame z b.person ∧
  PursuingImages.toward b.reflection.q b.reflection.t b.reflection.m b.reflection.out
    (b.ideas.idea b.viewer.subject) (b.ideas.idea z) (b.trials.date b.reflection.date)

structure Replayable : Prop where
  need : requiresBody b.account b.viewer.subject b.checks
  base : TrialsOfPower (b.occasion b.reflection.base) b.account b.checks
  first : TrialsOfPower (b.occasion b.reflection.start) b.account b.checks
  now : TrialsOfPower (b.occasion b.reflection.date) b.account b.checks
  play : Replay b.trials b.account b.checks b.person b.reflection.e b.reflection.start b.reflection.date
  controlled : ∀ z, b.trials.event b.reflection.date b.viewer.subject z →
    IncludesNature b.frame z b.person →
      control (b.occasion b.reflection.base) (b.occasion b.reflection.date) b.account b.checks z

/-- III.12 gives a directed exercise toward a carrier of the
beloved's image. It supplies no comparison with other objects. -/
theorem attention (love : b.loves) (replay : b.Replayable) :
    b.reflection.aim ∧ b.attends := by
  have first := (loveIff b.ground replay.need replay.base replay.first).mp love
  obtain ⟨_,gain⟩ := SupportForImages.witness first.increase
  obtain ⟨small,shared,_,inside,minimal⟩ := b.reflection.positive rfl
  obtain ⟨_,_,_,effort,⟨z,act,source,turn,_⟩,_⟩ :=
    III.p12 b.ground b.reflection.op b.registered b.reflection.depicted small shared
      replay.need first.contact gain first.other replay.play replay.base replay.now
      replay.controlled b.reflection.view b.reflection.dates b.reflection.law b.reflection.within inside minimal
  exact ⟨effort,z,act.event,source,turn⟩

end Bond

/-- Consider the spectator as pictured in III.29. Forecast that
the very performance chosen by the agent reproduces its displayed
signs. Other sources of these signs are excluded in this model. -/
def story (u : Audience F x) (plan : PromotingAction.Plan X) : Story X F :=
  fun k req => shown u.frame u.mark u.feeling k ∧ plan.rule x req

open Classical in
def scene (plan : PromotingAction.Plan X) (op : X) (on : Bool) (v : X) :=
  if v = plan.key op then on = true else plan.background op v

variable (u : Audience F x) (plan : PromotingAction.Plan X) (op : X)

def reaction (on : Bool) :=
  u.pictured.body.change (predicts (story u plan) (scene plan op on))

/-- The recipient's forecast idea identifies a condition which
accounts for the pleasure under the omission test of III.30.
The name associated with that condition can also be absent. -/
def reply (name : X → Option u.Y) : V.Context Bool X u.Y where
  joy on := seeks (reaction u plan op on)
  sadness on := avoids (reaction u plan op on)
  withIdea on v := scene plan op on v ∧ ¬ seeks
    (u.pictured.body.change (predicts (story u plan) (omitAct (scene plan op on) v)))
  presents v y := name v = some y

theorem sign (on : Bool) (k : F) :
    predicts (story u plan) (scene plan op on) k ↔
      shown u.frame u.mark u.feeling k ∧ plan.forecast x op on :=
  ⟨fun ⟨req,⟨yes,law⟩,all⟩ => ⟨yes,req,law,all⟩,
    fun ⟨yes,req,law,all⟩ => ⟨req,⟨yes,law⟩,all⟩⟩

private theorem glad (regard : seeks u.depicted) (s : X → Prop) :
    seeks (u.pictured.body.change (predicts (story u plan) s)) ↔
      ∃ req, plan.rule x req ∧ ∀ v, req v → s v := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    have none : predicts (story u plan) s = (fun _ => False) := by
      funext k
      exact propext (iff_false_intro fun ⟨req,law,all⟩ => no ⟨req,law.2,all⟩)
    rw [none] at yes
    exact Nat.lt_irrefl _ ((u.pictured.body.direction _).1.mp yes)
  rintro ⟨req,law,all⟩
  have eq : predicts (story u plan) s = shown u.frame u.mark u.feeling := by
    funext k
    exact propext ⟨fun ⟨_,pair,_⟩ => pair.1,fun yes => ⟨req,⟨yes,law⟩,all⟩⟩
  rw [eq]
  exact regard

/-- The performance's actual means, tested on and off, change
the anticipated joy of the spectator. -/
theorem joyIff (regard : seeks u.depicted) (on : Bool) :
    seeks (reaction u plan op on) ↔ plan.forecast x op on :=
  glad u plan regard _

/-- A condition can be credited even when several different
causes are credited together. It must occur in every available
explanation of the performance, however. -/
theorem creditIff (regard : seeks u.depicted) (turn : plan.turns x true op)
    (name : X → Option u.Y) (y : u.Y) :
    (reply u plan op name).love y true ↔
      ∃ v, name v = some y ∧ ∀ req, plan.rule x req → plan.enough op req → req v := by
  have yes : plan.forecast x op true := turn.1
  have active (req) : plan.enough op req ↔ ∀ v, req v → scene plan op true v := by
    constructor
    · intro all v mem
      unfold scene
      split
      · rfl
      exact all _ mem (by assumption)
    intro all v mem ne
    simpa [scene,ne] using all v mem
  have lacks (v) :
      ¬ seeks (u.pictured.body.change (predicts (story u plan) (omitAct (scene plan op true) v))) ↔
      ∀ req, plan.rule x req → plan.enough op req → req v := by
    rw [glad u plan regard]
    let showAct : Story X Unit := fun _ => plan.rule x
    exact (erased showAct (scene plan op true) () v).trans (forall_congr' fun req =>
      forall_congr' fun _ => imp_congr (active req).symm Iff.rfl)
  constructor
  · rintro ⟨_,v,⟨_,loss⟩,named⟩
    exact ⟨v,named,(lacks v).mp loss⟩
  rintro ⟨v,named,need⟩
  obtain ⟨req,rule,all⟩ := yes
  exact ⟨(joyIff u plan op regard true).mpr turn.1,v,
    ⟨all v (need req rule ((active _).mpr all)),(lacks v).mpr need⟩,named⟩

/-- The operation is actually started. It changes the forecast
from absence of the recipient's love to its presence. -/
def seeksReturn (c : Occasion d r panel x a true) (label : X → X → Option u.Y) :=
  ∃ v, Starts c plan v ∧ plan.turns x true v ∧
    (reply u plan v (label v)).love u.observer.subject true ∧
    ¬ (reply u plan v (label v)).love u.observer.subject false

end RequitedLove

open RequitedLove

/-- III.33 for one beloved and one available performance. The
bridge to approval tests the input when the agent is attending
to this spectator. Signing the controlled condition suffices
even when other contributors are named too. -/
theorem p33 (u : Audience F x) (b : Bond u)
    (c : Occasion d r panel x a true) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (love : b.loves) (play : b.Replayable)
    (regard : seeks u.depicted) {site : u.own.body.a.Entity}
    (only : ApprovalEffort.isolated u.own u.signs site)
    (base : r.exerts (d.date c.base) z (i.idea a) ↔ u.own.body.available (fun _ => False) site)
    (link : r.exerts (d.date c.date) z (i.idea a) ↔
      b.attends ∧ u.own.body.available u.signs site)
    (check : panel a) (path : ApprovalEffort.ready d r a z c.date)
    (closed : ¬ bypass d r a z c.base) (support : PromotingAction.Ready c plan)
    (label : X → X → Option u.Y)
    (signed : ∀ v, plan.operations v → label v (plan.key v) = some (b.names b.viewer.subject)) :
    b.reflection.aim ∧ b.attends ∧ seeks u.response ∧ c.aim ∧ seeksReturn u plan c label := by
  obtain ⟨aim,focus⟩ := b.attention love play
  obtain ⟨felt,_,act,v,start,turn⟩ :=
    III.p29 u c plan h reg regard only ⟨base,link.trans (and_iff_right focus)⟩
      check path closed support
  refine ⟨aim,focus,felt,act,v,start,turn,(creditIff u plan v regard turn _ _).mpr
    ⟨plan.key v,?_,((plan.turnsIff _ _ true).mp turn).2⟩,?_⟩
  · rw [signed _ start.1,b.lover]
  exact fun yes => turn.2 ((joyIff u plan v regard false).mp yes.1)

end Ethica.Proofs.III
