import Ethica.Proofs.PresentCause

namespace Ethica.Proofs.IV

open I II III PartII II.Imagery II.BodilyDispositions III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open PassionStrength PresentCause

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {base t k l : Nat} {x e a : X} {up : Bool}

namespace TemporalDistance

/-- A cue puts the event before or after the interval pictured around now. -/
def outside (offset : Int) (h : Nat) := offset < -(h : Int) ∨ (h : Int) < offset

theorem outsideIff (offset : Int) (h : Nat) : outside offset h ↔ h < offset.natAbs := by
  unfold outside
  omega

/-- 'date' indexes the trials of imagining. The signed 'offset' dates
the thing imagined. Only intervals up to the horizon can be pictured.
Calibration concerns vetoes by actual events, independently of force. -/
structure Pair (c : Circuit d r panel) (t : Nat) (x e : X) where
  date : Bool → Nat
  offset : Bool → Int
  horizon : Nat
  excludes : Nat → Bool → X → X → Prop
  hit : contact d.event r d.date t o.subject x e
  later : ∀ b, t ≤ date b
  marks : ∀ b, covered d o.subject (signature i) e (date b)
  detect : ∀ b, DetectsOmissions d o.subject (date b)
  finite : ∀ b, FiniteAnalysis f (d.event (date b) o.subject)
  trial : ∀ b, c.Trial (date b)
  cue : ∀ b h, h ≤ horizon →
    (veto d o.subject (excludes h b) (date b) x ↔ outside (offset b) h)

variable (p : Pair c t x e)

def distance (b : Bool) := (p.offset b).natAbs

def seen (b : Bool) (h : Nat) :=
  h ≤ p.horizon ∧ presents d o.subject (signature i) (p.excludes h b) t e (p.date b) x

theorem window (b : Bool) (h : Nat) :
    seen p b h ↔ h ≤ p.horizon ∧ distance p b ≤ h := by
  refine and_congr_right fun available => ?_
  rw [distance,← Nat.not_lt,← outsideIff,← p.cue b h available]
  refine ⟨fun yes no => defeated d c.ground c.reg no yes,fun clear => ?_⟩
  exact (marksIff d c.ground c.reg p.hit (p.later b) clear).mpr (p.marks b)

/-- At a fixed resolution the whole profile of a date is determined
by its distance truncated one step beyond the last visible interval. -/
theorem resolution :
    seen p true = seen p false ↔
    min (distance p true) (p.horizon + 1) = min (distance p false) (p.horizon + 1) := by
  constructor
  · intro eq
    have agree (h : Nat) := (window p true h).symm.trans
      ((iff_of_eq (congrFun eq h)).trans (window p false h))
    have := agree (distance p true)
    have := agree (distance p false)
    omega
  intro eq
  funext h
  apply propext
  rw [window,window]
  omega

/-- The IV.9 comparison is made at this resolution alone. Narrower
intervals, in particular the present instant, may be excluded twice. -/
def reports (h : Nat) (ok : h ≤ p.horizon)
    (yes : distance p true ≤ h) (no : h < distance p false) : Reports c t x e where
  date := p.date
  excludes := p.excludes h
  hit := p.hit
  later := p.later
  marks := p.marks
  detect := p.detect
  finite := p.finite
  trial := p.trial
  clear := fun stop => Nat.not_lt.mpr yes ((outsideIff _ _).mp ((p.cue true h ok).mp stop))
  contrary := (p.cue false h ok).mpr ((outsideIff _ _).mpr no)

/-- Each route lists intervals jointly sufficient for a supplier's
answer. An empty list of requirements allows an unchanged background.
Different routes may support the same answer. -/
abbrev Routes (X : Type) := X → (Nat → Prop) → Prop

variable (routes : Routes X)

def ready (a : X) (n : Nat) :=
  ∃ req, routes a req ∧ ∀ h, req h → h ≤ p.horizon ∧ n ≤ h

def reads (base : Nat) (up : Bool) :=
  ∀ a, panel a → answer c base (!up) a → ∀ b,
    answer c (p.date b) up a ↔ ∃ req, routes a req ∧ ∀ h, req h → seen p b h

/-- One route suffices nearby, and *every* route fails further away. -/
def exposed (base : Nat) (up : Bool) :=
  ∃ a, panel a ∧ answer c base (!up) a ∧
    ready p routes a (distance p true) ∧ ¬ ready p routes a (distance p false)

theorem input (law : reads p routes base up) (check : panel a)
    (old : answer c base (!up) a) (b : Bool) :
    answer c (p.date b) up a ↔ ready p routes a (distance p b) := by
  rw [law a check old b]
  unfold ready
  simp only [window]

/-- The scholium only requires dependence on the visible profile.
Even a response sensitive to absence of a cue is allowed. -/
theorem distant
    (before : c.Trial base)
    (same : seen p true = seen p false → ∀ a, panel a → answer c base (!up) a →
      (answer c (p.date true) up a ↔ answer c (p.date false) up a))
    (first : p.horizon < distance p true) (last : p.horizon < distance p false) :
    force c base (p.date true) up = force c base (p.date false) up := by
  have eq := (resolution p).mpr (by omega)
  funext a
  apply propext
  by_cases check : panel a
  · rw [call before (p.trial true) check,call before (p.trial false) check]
    exact and_congr_right (same eq a check)
  exact iff_of_false (fun yes => check yes.1) (fun yes => check yes.1)

theorem tracking (law : reads p routes base up) (h : Nat) (ok : h ≤ p.horizon)
    (yes : distance p true ≤ h) (no : h < distance p false) :
    retained (reports p h ok yes no) base up ∧
    (tracks (reports p h ok yes no) base up ↔ exposed p routes base up) := by
  obtain ⟨near,far,_⟩ := PresentCause.contrast (reports p h ok yes no)
  constructor
  · intro a check old prior
    obtain ⟨req,works,all⟩ := (input p routes law check old false).mp prior
    exact (input p routes law check old true).mpr ⟨req,works,fun j key =>
      ⟨(all j key).1, Nat.le_trans yes (Nat.le_trans (Nat.le_of_lt no) (all j key).2)⟩⟩
  constructor
  · rintro ⟨a,check,old,follows⟩
    exact ⟨a,check,old,(input p routes law check old true).mp ((follows true).mpr near),
      fun works => far ((follows false).mp ((input p routes law check old false).mpr works))⟩
  rintro ⟨a,check,old,works,failed⟩
  refine ⟨a,check,old,?_⟩
  rintro (_|_)
  · exact iff_of_false (mt (input p routes law check old false).mp failed) far
  exact iff_of_true ((input p routes law check old true).mpr works) near

/-- Audit of the extra premise. On just these two trials one can
fit some family of positive routes exactly when there is no
displacement. Such a fit alone gives no independent explanation. -/
theorem fitIff (h : Nat) (ok : h ≤ p.horizon)
    (yes : distance p true ≤ h) (no : h < distance p false) :
    (∃ plans, reads p plans base up) ↔ retained (reports p h ok yes no) base up := by
  constructor
  · rintro ⟨plans,law⟩
    exact (tracking p plans law h ok yes no).1
  intro keep
  refine ⟨fun a req => (answer c (p.date false) up a ∧ req = fun _ => False) ∨
    (answer c (p.date true) up a ∧ req = (· = h)),?_⟩
  intro a check old b
  constructor
  · intro on
    cases b
    · exact ⟨_,.inl ⟨on,rfl⟩,fun _ bad => bad.elim⟩
    exact ⟨_,.inr ⟨on,rfl⟩,by rintro _ rfl; exact (window p true _).mpr ⟨ok,yes⟩⟩
  rintro ⟨req,(⟨prior,_⟩|⟨current,rfl⟩),all⟩
  · cases b
    · exact prior
    exact keep a check old prior
  cases b
  · exact (Nat.not_le.mpr no ((window p false h).mp (all h rfl)).2).elim
  exact current

/-- An independent sufficient condition for a gain. If every
potential gain would compete with a cue excluding the nearer interval,
that cue leaves no such gain in the further trial. This route does
not postulate positive response to temporal profiles. -/
theorem scarcity (before : c.Trial base)
    (order : distance p true < distance p false) (within : distance p true ≤ p.horizon)
    (tight : ∀ z, panel z → ¬ body d r panel base z →
      PreservingLove.conflicts d r (p.excludes (distance p true) false) (p.date false) x z)
    (check : panel a) (off : ¬ body d r panel base a)
    (on : body d r panel (p.date true) a)
    (weak : Capacity (force c base (p.date false) true) k)
    (strong : Capacity (force c base (p.date true) true) l) :
    k < l := by
  let pair := reports p _ within (Nat.le_refl _) order
  have keep : retained pair base true := by
    intro z key old active
    have absent : ¬ body d r panel base z := fun yes =>
      Bool.false_ne_true (old.mp ((supplier before key).mpr yes))
    have blocked := PreservingLove.blocked c.ground c.reg pair.contrary (tight z key absent)
    obtain ⟨_,_,works⟩ := (supplier (p.trial false) key).mp (active.mpr rfl)
    exact (blocked (PowerVariation.occurs works)).elim
  have signal := competition pair before check off
    ((supplier (p.trial true) check).mpr on) (tight a check off)
  exact (p9 c pair before keep weak strong).2.2.2.2.mpr signal

end TemporalDistance

open TemporalDistance

/-- IV.10. Both exact presentations fail. At the nearer distance
IV.9 applies, giving the precise additional condition for strictness.
Positive offsets compare anticipated dates, negative ones memories. -/
theorem p10 (p : Pair c t x e) (routes : Routes X)
    (before : c.Trial base) (law : reads p routes base up)
    (away : 0 < distance p true) (order : distance p true < distance p false)
    (within : distance p true ≤ p.horizon)
    (weak : Capacity (force c base (p.date false) up) k)
    (strong : Capacity (force c base (p.date true) up) l) :
    (∀ b, ¬ seen p b 0) ∧ seen p true (distance p true) ∧ ¬ seen p false (distance p true) ∧
    (∃ z, Actual d r o.subject (p.date false) z ∧ p.excludes (distance p true) false z x) ∧
    k ≤ l ∧ (k < l ↔ exposed p routes base up) := by
  obtain ⟨kept,test⟩ := tracking p routes law _ within (Nat.le_refl _) order
  obtain ⟨_,near,far,sign,strict⟩ := p9 c _ before kept weak strong
  have le := strong.2 k (by
    obtain ⟨family,all,inj⟩ := weak.1
    refine ⟨family,fun j => ?_,inj⟩
    have check := (all j).1
    obtain ⟨old,on⟩ := (call before (p.trial false) check).mp (all j)
    exact (call before (p.trial true) check).mpr ⟨old,kept _ check old on⟩)
  refine ⟨?_,⟨within,near⟩,fun yes => far yes.2,sign,le,strict.trans test⟩
  rintro (_|_) <;> rw [window] <;> omega

end Ethica.Proofs.IV
