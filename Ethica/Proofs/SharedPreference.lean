import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.Emulation

namespace Ethica.Proofs.III

open II Coactivation BodilyDispositions ApprovalEffort PartIII Affect

namespace SharedPreference

variable {X F T K : Type} {x : X} {b : Bool}

section Cause

variable (u : Audience F x) (label : u.Y → Option X)

/-- Require the observer to identify the object behind the
spectator's response. Among external partners in active rules of
this contact, every candidate must receive the same name. -/
def identifies (y : X) :=
  ∀ v, contact u.trials.event u.account u.trials.date u.start u.spectator v u.feeling →
    label v = some y

/-- A perceived carrier of the spectator's response accompanies
the copied affect. Attribution to the same object as in the
picture is a further question about the observer's reading. -/
def episode : V.Context Unit u.Y X where
  joy _ := 0 < u.response.joy
  sadness _ := 0 < u.response.pain
  withIdea _ p := (u.trials.during u.date).sees p
  presents p y := (∃ z, u.trials.event u.date u.observer.subject z ∧
    p = u.ideas.idea z ∧ IncludesNature u.frame z u.feeling) ∧ identifies u label y

theorem attached (regard : Audience.reacts b u.depicted) :
    (episode u label).attachment x b () ↔ identifies u label x := by
  obtain ⟨_,_,echo,z,act,source⟩ := u.imitation
  have felt : (episode u label).feeling b () := by
    have dir := u.pictured.body.direction (FellowFeeling.shown u.frame u.mark u.feeling)
    cases b
    · exact echo.2.2.2.mpr (dir.2.2.2.mpr regard)
    exact echo.2.2.1.mpr (dir.2.2.1.mpr regard)
  rw [V.Context.attachmentIff]
  exact ⟨fun ⟨_,_,_,_,named⟩ => named,fun named =>
    ⟨felt,_,act.seen,⟨z,act.event,rfl,source⟩,named⟩⟩

/-- The same picture does not by itself supply the contrary
attachment. This uses the particular two differences measuring
one response, without denying incompatible feelings elsewhere. -/
theorem oneWay (regard : Audience.reacts b u.depicted) :
    ¬ (episode u label).attachment x (!b) () := by
  have yes := u.copy regard
  intro other
  have no := ((episode u label).attachmentIff _ _ _).mp other |>.1
  cases b <;>
    simp only [Audience.reacts,Audience.response,V.Context.feeling,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_true,ite_false,episode,avoids,seeks,
      Disposition.change] at yes no <;> omega

end Cause

/-- Each occasion has a cue. Its mark requirements can overlap
those of other occasions. The date of reading need not be the
date at which a report was first received. -/
structure Memory (T K : Type) where
  archive : Archive T K
  cue : Nat → T
  now : Nat

namespace Memory

variable (m : Memory T K) (t : Nat) (lost : K → Prop)

/-- Erase a physical mark from all impressions at the reading. -/
def damaged : Archive T K :=
  { m.archive with erased := fun s j k => m.archive.erased s j k ∨ j = m.now ∧ lost k }

def intact := m.archive.responds m.now (m.cue t) t
def needs := m.archive.code (m.cue t)

theorem available :
    (m.damaged lost).responds m.now (m.cue t) t ↔
      m.intact t ∧ ∀ k, m.needs t k → ¬ lost k := by
  constructor
  · intro hit
    have trace (k) (mem : m.needs t k) := ((m.damaged lost).retainedIff t k m.now).mp (hit k mem)
    constructor
    · intro k mem
      obtain ⟨past,mark,depth,kept⟩ := trace k mem
      exact (m.archive.retainedIff _ _ _).mpr ⟨past,mark,depth,
        fun j gt le erased => kept j gt le (.inl erased)⟩
    intro k mem gone
    obtain ⟨past,_,_,kept⟩ := trace k mem
    exact kept _ past (Nat.le_refl _) (.inr ⟨rfl,gone⟩)
  rintro ⟨all,safe⟩ k mem
  obtain ⟨past,mark,depth,kept⟩ := (m.archive.retainedIff _ _ _).mp (all k mem)
  refine ((m.damaged lost).retainedIff _ _ _).mpr ⟨past,mark,depth,?_⟩
  rintro j gt le (old|⟨_,extra⟩)
  · exact kept j gt le old
  exact safe k mem extra

/-- For one fixed attitude and object, mark the occasions which
can renew it. The model reads all matching cues in parallel and
takes an intact reminder to be sufficient to renew its response. -/
def holds (old : Nat → Prop) (gone : K → Prop) :=
  ∃ s, old s ∧ (m.damaged gone).responds m.now (m.cue s) s

def firmer (old next : Nat → Prop) :=
  (∀ gone, m.holds old gone → m.holds next gone) ∧
    ∃ gone, m.holds next gone ∧ ¬ m.holds old gone

/-- A new trace can do independent work precisely when no
intact old cue can be read from a subset of its marks. -/
def independent (old : Nat → Prop) :=
  ¬ ∃ s, old s ∧ m.intact s ∧ ∀ k, m.needs s k → m.needs t k

/-- The best experiment separating this trace from the previous
grounds is to leave exactly the marks its cue requires. -/
theorem separates (old : Nat → Prop) :
    m.independent t old ↔ ¬ m.holds old (fun k => ¬ m.needs t k) := by
  unfold independent holds
  simp only [available,Classical.not_not]

theorem present (old : Nat → Prop) :
    m.holds old (fun _ => False) ↔ ∃ s, old s ∧ m.intact s := by
  simp [holds,available]

def add (old : Nat → Prop) (t : Nat) (reason : Prop) :=
  fun s => old s ∨ s = t ∧ reason

theorem survives (old : Nat → Prop) (reason : Prop) :
    m.holds (add old t reason) lost ↔ m.holds old lost ∨
      reason ∧ m.intact t ∧ ∀ k, m.needs t k → ¬ lost k := by
  constructor
  · rintro ⟨s,prior|⟨rfl,new⟩,hit⟩
    · exact .inl ⟨s,prior,hit⟩
    exact .inr ⟨new,(m.available _ _).mp hit⟩
  rintro (old|⟨new,all⟩)
  · obtain ⟨s,prior,hit⟩ := old
    exact ⟨s,.inl prior,hit⟩
  exact ⟨t,.inr ⟨rfl,new⟩,(m.available _ _).mpr all⟩

theorem gainIff (old : Nat → Prop) (reason : Prop) :
    m.firmer old (add old t reason) ↔ reason ∧ m.intact t ∧ m.independent t old := by
  constructor
  · rintro ⟨_,gone,hit,miss⟩
    obtain ⟨new,live,safe⟩ := ((m.survives _ _ _ _).mp hit).resolve_left miss
    refine ⟨new,live,?_⟩
    rintro ⟨s,prior,all,sub⟩
    exact miss ⟨s,prior,(m.available _ _).mpr ⟨all,fun k mem => safe k (sub k mem)⟩⟩
  rintro ⟨new,live,fresh⟩
  exact ⟨fun gone ok => (m.survives _ _ _ _).mpr (.inl ok),_,
    (m.survives _ _ _ _).mpr (.inr ⟨new,live,fun _ mem no => no mem⟩),
    (m.separates _ _).mp fresh⟩

end Memory

open Emulation

/-- The desire case uses III.27S on a particular conscious
response. The two roles have to agree on the object of desire. -/
theorem desire {G : Type} {s v : Study F G} {their mine : Nat → Prop} {g : G}
    (forward : copies s v) (back : copies v s)
    (same : ∀ a, v.subject.tests a → (v.input a ↔ s.input a))
    (left : tracks s their) (right : tracks v mine)
    (aim : Emulation.directed s their g) (keys : v.key = s.key)
    (m : Memory T K) (old : Nat → Prop) (t : Nat) :
    m.firmer old (Memory.add old t (Emulation.directed v mine g)) ↔
      m.intact t ∧ m.independent t old := by
  have copied := III.emulation forward back same left right aim keys
  rw [m.gainIff,and_iff_right copied.1]

end SharedPreference

open SharedPreference

/-- III.31. For agreement test stricter survival on deletion of
marks. For the opposite report read both responses at one time,
with the original attachment retained independently of the report.
Neither conclusion requires a sum of affective intensities. -/
theorem p31 {X F T K : Type} {x : X} {b : Bool}
    (u : Audience F x) (regard : Audience.reacts b u.depicted)
    (label : u.Y → Option X) (m : SharedPreference.Memory T K)
    (old : Bool → Nat → Prop) (t : Nat) :
    let next := fun d => Memory.add (old d) t ((episode u label).attachment x d ())
    (m.firmer (old b) (next b) ↔ identifies u label x ∧ m.intact t ∧
      m.independent t (old b)) ∧
    (∀ lost, identifies u label x → (m.damaged lost).responds m.now (m.cue t) t →
      (m.holds (next true) lost ∧ m.holds (next false) lost ↔ m.holds (old (!b)) lost)) := by
  intro next
  have same := attached u label regard
  refine ⟨(m.gainIff _ _ _).trans (and_congr_left fun _ => same),?_⟩
  intro lost named trace
  constructor
  · intro mixed
    have prior : m.holds (next (!b)) lost := by cases b; exact mixed.1; exact mixed.2
    exact ((m.survives _ _ _ _).mp prior).resolve_right fun extra =>
      oneWay u label regard extra.1
  intro prior
  have stays : m.holds (next (!b)) lost := (m.survives _ _ _ _).mpr (.inl prior)
  have joins : m.holds (next b) lost := ⟨t,.inr ⟨rfl,same.mpr named⟩,trace⟩
  cases b
  · exact ⟨stays,joins⟩
  exact ⟨joins,stays⟩

end Ethica.Proofs.III
