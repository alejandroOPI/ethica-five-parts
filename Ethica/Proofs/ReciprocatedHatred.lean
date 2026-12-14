import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.SelfAppraisal
import Ethica.Proofs.Attribution

namespace Ethica.Proofs.III

open I II PartII PartIII Affect Imagery ImaginedAffection FellowFeeling
open ApprovalEffort ApprovalEffort.Audience SelfAppraisal

variable {F X : Type} {x : X}

namespace ReciprocatedHatred

/-- Two attributions. The name the other person has in mind
may have nothing to do with my explanation of the signs I see. -/
def incoming (u : Audience F x) (names : u.Y → Prop) : V.Context Unit u.Y u.Y where
  joy _ := seeks u.depicted
  sadness _ := avoids u.depicted
  withIdea _ := names
  presents := Eq

structure Reading (u : Audience F x) where
  story : Story u.Y F
  scene : u.Y → Prop
  fits : ∀ k, u.pictured.tests k →
    (predicts story scene k ↔ shown u.frame u.mark u.feeling k)

namespace Reading

variable {u : Audience F x} (r : Reading u)

def without (y : u.Y) := predicts r.story (omitAct r.scene y)

def image (u : Audience F x) (y : u.Y) :=
  presents u.trials u.observer.subject (signature u.ideas) u.excludes u.start u.impact u.date y

/-- The omission test used for III.30 applied to a pictured
external cause. Identify a person only if also presented to me. -/
def reply : V.Context Unit u.Y u.Y where
  joy _ := seeks u.response
  sadness _ := avoids u.response
  withIdea _ y := image u y ∧
    (seeks u.response → ¬ seeks (u.own.body.change (r.without y))) ∧
    (avoids u.response → ¬ avoids (u.own.body.change (r.without y)))
  presents := Eq

/-- The feeling can still be produced in the pictured disposition
by signs which have explanations independent of the person. -/
def survives (b : Bool) := reacts b (u.pictured.body.change (r.without u.spectator))

def active (req : u.Y → Prop) :=
  ∃ k, u.pictured.tests k ∧ r.story k req ∧ ∀ z, req z → r.scene z

/-- Finite candidates for the sources in a person's account.
A common refinement need only agree on this list and the person.
The working explanation obtained can concern a different sign. -/
def covers (acts : List u.Y) :=
  ∀ req, r.active req → req u.spectator ∨ ∃ a ∈ acts, req a

def refines (acts : List u.Y) :=
  ∀ p q, r.active p → r.active q → ∃ s, r.active s ∧
    ∀ a ∈ u.spectator :: acts, s a → p a ∧ q a

/-- Which bodily movements are actually remembered? The act
and its date have to be recoverable from a registered event. -/
structure Memory (u : Audience F x) where
  view : Form.Display u.observer
  dates : IdeaEvents.agrees u.ideas u.observer.subject
  back : Nat → u.State → u.State

variable (m : Memory u)

def Memory.earlier (a : u.Y) (t : Nat) :=
  u.trials.event t u.observer.subject a ∧ t < u.start ∧
  m.back t (u.trials.date u.date) = u.trials.date t ∧
  ∀ v, m.view.atLevel 1 (u.trials.date u.date) = m.view.atLevel 1 v →
    m.view.atLevel 1 (m.back t (u.trials.date u.date)) = m.view.atLevel 1 (m.back t v)

def unearned (b : Bool) :=
  ∀ a t, m.earlier a t →
    ¬ credits (reacts b) (owns u.account m.view (m.back t) (u.trials.date u.date) a)
      u.response u.own (r.without a)

variable {b : Bool} {names : u.Y → Prop}

theorem felt (seen : (incoming u names).attachment u.observer.subject b ()) :
    reacts b u.depicted ∧ reacts b u.response ∧ image u u.spectator := by
  have sign : reacts b u.depicted := by cases b <;> exact seen.1
  obtain ⟨person,_⟩ := u.imitation
  exact ⟨sign,u.copy sign,person⟩

theorem exactTest (seen : (incoming u names).attachment u.observer.subject b ()) :
    r.reply.attachment u.spectator b () ↔ ¬ r.survives b := by
  obtain ⟨_,sign,person⟩ := felt seen
  have copy := FellowFeeling.echo u.like (input := r.without u.spectator)
    (source := r.without u.spectator) (fun _ _ => Iff.rfl)
  obtain ⟨up,down,_⟩ := u.own.body.direction u.signs
  rw [V.Context.attachmentIff]
  have feeling : r.reply.feeling b () := by cases b <;> exact sign
  rw [and_iff_right feeling]
  cases b
  · have no : ¬ seeks u.response := fun yes => Nat.lt_asymm (up.mp yes) (down.mp sign)
    exact ⟨fun ⟨_,⟨_,_,stop⟩,eq⟩ => by
      change _ = u.spectator at eq
      subst_vars
      exact mt copy.2.1.mpr (stop sign),
      fun off => ⟨_,⟨person,fun yes => (no yes).elim,fun _ => mt copy.2.1.mp off⟩,rfl⟩⟩
  have no : ¬ avoids u.response := fun yes => Nat.lt_asymm (down.mp yes) (up.mp sign)
  exact ⟨fun ⟨_,⟨_,stop,_⟩,eq⟩ => by
    change _ = u.spectator at eq
    subst_vars
    exact mt copy.1.mpr (stop sign),
    fun off => ⟨_,⟨person,fun _ => mt copy.1.mp off,fun yes => (no yes).elim⟩,rfl⟩⟩

theorem absent (live : r.survives b) :
    ∃ req, r.active req ∧ ¬ req u.spectator := by
  apply Classical.byContradiction
  intro no
  have none (k) (test : u.pictured.tests k) : ¬ r.without u.spectator k := by
    apply (erased _ _ _ _).mpr
    exact fun row law all => Classical.byContradiction fun missing =>
      no ⟨row,⟨k,test,law,all⟩,missing⟩
  have eq := u.pictured.limited (a := r.without u.spectator) (b := fun _ => False)
    (fun k test => iff_false_intro (none k test))
  obtain ⟨up,down,_⟩ := u.pictured.body.direction (r.without u.spectator)
  rw [eq] at up down
  cases b
  · exact Nat.lt_irrefl _ (down.mp live)
  exact Nat.lt_irrefl _ (up.mp live)

/-- A working explanation common to all the observed signs
would force self-credit by III.30 if it required my earlier deed. -/
theorem spare (sign : reacts b u.depicted) (free : r.unearned m b)
    {a : u.Y} {t : Nat} (prior : m.earlier a t) :
    ∃ req, r.active req ∧ ¬ req a := by
  apply Classical.byContradiction
  intro no
  have all : ∀ k, u.pictured.tests k → shown u.frame u.mark u.feeling k →
      ∀ req, r.story k req → (∀ z, req z → r.scene z) → req a :=
    fun k test _ req law on => Classical.byContradiction fun miss =>
      no ⟨req,⟨k,test,law,on⟩,miss⟩
  obtain ⟨_,_,up,down,_⟩ := III.p30 u.ground u.registered prior.1 prior.2.1 u.other
    u.hit (.inl ⟨rfl,u.recognition⟩) u.later u.clear u.unopposed
    (fun lt => ⟨u.cover lt,u.cover lt⟩) u.detect
    u.bodies u.pictured u.like u.safe u.neutral m.view m.dates (m.back t) prior.2.2.1
    prior.2.2.2 r.story r.scene r.fits all
  apply free a t prior
  cases b
  · exact down.mpr sign
  exact up.mpr sign

/-- Combine the individual omissions into one omission of every
candidate. There need be no least rule in the whole story. -/
theorem joint {acts : List u.Y} (meet : r.refines acts)
    (xs : List u.Y) (sub : ∀ y ∈ xs, y ∈ u.spectator :: acts)
    (each : ∀ y ∈ xs, ∃ req, r.active req ∧ ¬ req y)
    (some : ∃ req, r.active req) : ∃ req, r.active req ∧ ∀ y ∈ xs, ¬ req y := by
  induction xs with
  | nil => exact ⟨_,some.choose_spec,by simp⟩
  | cons a xs ih =>
    obtain ⟨p,hp,off⟩ := each a (.head _)
    obtain ⟨q,hq,rest⟩ := ih (fun y mem => sub y (.tail _ mem))
      (fun y mem => each y (.tail _ mem))
    obtain ⟨s,hs,both⟩ := meet p q hp hq
    refine ⟨s,hs,?_⟩
    intro y key on
    obtain ⟨left,right⟩ := both _ (sub _ key) on
    rcases List.mem_cons.mp key with rfl|mem
    · exact off left
    exact rest y mem right

/-- A sufficient test in terms of sign explanations alone. Failure
of the return requires either an outside route or two explanations
that cannot be refined together. -/
theorem exchange (seen : (incoming u names).attachment u.observer.subject b ())
    (free : r.unearned m b) {acts : List u.Y}
    (dated : ∀ a ∈ acts, ∃ t, m.earlier a t) (cover : r.covers acts) (meet : r.refines acts) :
    image u u.spectator ∧ reacts b u.response ∧ r.reply.attachment u.spectator b () := by
  obtain ⟨sign,copy,person⟩ := felt seen
  refine ⟨person,copy,(r.exactTest seen).mpr ?_⟩
  intro live
  have others := r.absent live
  obtain ⟨req,ok,none⟩ := r.joint meet (u.spectator :: acts) (fun _ => id) (by
    intro a mem
    rcases List.mem_cons.mp mem with rfl|key
    · exact others
    obtain ⟨t,past⟩ := dated _ key
    exact r.spare m sign free past) ⟨_,others.choose_spec.1⟩
  rcases cover req ok with on|⟨a,key,on⟩
  · exact none _ (.head _) on
  exact none _ (.tail _ key) on

end Reading
end ReciprocatedHatred

open ReciprocatedHatred

/-- III.40. The felt sadness follows from the image. Blame
requires a separate test of my explanation of that sadness. -/
theorem p40 {u : Audience F x} (r : Reading u) (m : Reading.Memory u)
    {names : u.Y → Prop} (hated : (incoming u names).hate u.observer.subject ())
    (free : r.unearned m false) {acts : List u.Y}
    (dated : ∀ a ∈ acts, ∃ t, m.earlier a t) (cover : r.covers acts) (meet : r.refines acts) :
    Reading.image u u.spectator ∧ avoids u.response ∧ r.reply.hate u.spectator () :=
  r.exchange m (b := false) hated free dated cover meet

end Ethica.Proofs.III
