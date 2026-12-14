import Ethica.Proofs.PassionStrength
import Ethica.Proofs.PreservingLove
import Ethica.Proofs.SoughtRelief

namespace Ethica.Proofs.IV

open I II III PartII II.Imagery II.BodilyDispositions III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open PassionStrength

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {base t n k l : Nat} {x e a : X} {up : Bool}

namespace PresentCause

/-- Two reports of a single encounter. What counts as a sign of
absence can itself be varied. Both retain every mark. -/
structure Reports (c : Circuit d r panel) (t : Nat) (x e : X) where
  date : Bool → Nat
  excludes : Bool → X → X → Prop
  hit : contact d.event r d.date t o.subject x e
  later : ∀ b, t ≤ date b
  marks : ∀ b, covered d o.subject (signature i) e (date b)
  detect : ∀ b, DetectsOmissions d o.subject (date b)
  finite : ∀ b, FiniteAnalysis f (d.event (date b) o.subject)
  trial : ∀ b, c.Trial (date b)
  clear : ¬ veto d o.subject (excludes true) (date true) x
  contrary : veto d o.subject (excludes false) (date false) x

variable {c} (p : Reports c t x e)

def appears (b : Bool) :=
  presents d o.subject (signature i) (p.excludes b) t e (p.date b) x

/-- Attribute the change to a perceived carrier involving the
source. This survives even where it is no longer taken as present. -/
def credited (base : Nat) (b : Bool) :=
  (SoughtRelief.feeling d (atTime d base) r panel (p.date b)).cause x ()

theorem credit (base : Nat) (b : Bool) : credited p base b := by
  have free : ¬ veto d o.subject (fun _ _ => False) (p.date b) x := by
    rintro ⟨_,_,bad⟩
    exact bad
  have seen := (marksIff d c.ground c.reg p.hit (p.later b) free).mpr (p.marks b)
  obtain ⟨z,_,_,_,now,origin,path⟩ :=
    imaginedAffection d c.ground c.reg seen (p.detect b) (p.finite b)
  exact ⟨_,now.seen,z,rfl,now.event,origin,path⟩

theorem contrast : appears p true ∧ ¬ appears p false ∧
    ∃ z, Actual d r o.subject (p.date false) z ∧ p.excludes false z x := by
  obtain ⟨z,ev,no⟩ := p.contrary
  exact ⟨(marksIff d c.ground c.reg p.hit (p.later true) p.clear).mpr (p.marks true),
    defeated d c.ground c.reg p.contrary,z,ImaginedAffection.actual d c.ground c.reg ev,no⟩

/-- A contribution to the exercise of a thought. Check a gain
for the presence of this contribution, a loss for its absence. -/
def supplies (c : Circuit d r panel) (n : Nat) (a : X) :=
  r.exerts (d.date n) (i.idea (c.source a)) (i.idea a)

def answer (c : Circuit d r panel) (n : Nat) (up : Bool) (a : X) :=
  supplies c n a ↔ up = true

theorem supplier (now : c.Trial n) (check : panel a) :
    supplies c n a ↔ body d r panel n a := by
  have link : supplies c n a ↔ mind d r panel n (i.idea a) := by
    constructor
    · intro works
      obtain ⟨req,law,own,_,rest⟩ := now.standBy a check
      refine ⟨⟨a,check,rfl⟩,(),req,law,own,?_⟩
      intro z hit
      by_cases eq : z = i.idea (c.source a)
      · exact eq.symm ▸ works
      exact rest z hit eq
    rintro ⟨_,_,req,law,own,acts⟩
    exact acts _ (Classical.byContradiction fun no =>
      now.sole a check ⟨req,law,own,no,acts⟩)
  rw [link,mind,PowerVariation.correspondence c.ground c.need now.power]
  constructor
  · rintro ⟨z,here,eq⟩
    have same : z = a := by simpa only [i.faithful] using congrArg i.object eq
    exact same ▸ here
  exact fun here => ⟨a,here,rfl⟩

theorem call (before : c.Trial base) (now : c.Trial n) (check : panel a) :
    force c base n up a ↔ answer c base (!up) a ∧ answer c n up a := by
  rw [force,and_iff_right check,calls,c.response before check,c.response now check,
    answer,answer,supplier before check,supplier now check]

/-- A local test for the missing bridge. One supplier starts on
the other answer and tracks the image across both reports. -/
def tracks (base : Nat) (up : Bool) :=
  ∃ a, panel a ∧ answer c base (!up) a ∧
    ∀ b, answer c (p.date b) up a ↔ appears p b

def retained (base : Nat) (up : Bool) :=
  ∀ a, panel a → answer c base (!up) a →
    answer c (p.date false) up a → answer c (p.date true) up a

/-- One independent reason for a gain to track presentation.
The excluding event consumes a resource needed by every route
to this exercise. The initial absence of the exercise matters. -/
theorem competition (before : c.Trial base) (check : panel a)
    (off : ¬ body d r panel base a)
    (live : supplies c (p.date true) a)
    (scarce : PreservingLove.conflicts d r (p.excludes false) (p.date false) x a) :
    tracks p base true := by
  have blocked := PreservingLove.blocked c.ground c.reg p.contrary scarce
  have no : ¬ supplies c (p.date false) a := by
    intro yes
    obtain ⟨_,_,active⟩ := (supplier (p.trial false) check).mp yes
    exact blocked (PowerVariation.occurs active)
  refine ⟨a,check,iff_of_false (mt (supplier before check).mp off) Bool.false_ne_true,?_⟩
  rintro (_|_)
  · exact iff_of_false (fun on => no (on.mpr rfl)) (contrast p).2.1
  exact iff_of_true (iff_of_true live rfl) (contrast p).1

end PresentCause

open PresentCause

/-- IV.9. Given no displacement of relevant inputs, strength on
a finite panel increases exactly when at least one input tracks
presentation in the appropriate direction. Neither the retention
nor the existence of such an input follows from II.17 alone. -/
theorem p9 (p : Reports c t x e) (before : c.Trial base)
    (keep : retained p base up)
    (weak : Capacity (force c base (p.date false) up) k)
    (strong : Capacity (force c base (p.date true) up) l) :
    (∀ b, credited p base b) ∧ appears p true ∧ ¬ appears p false ∧
    (∃ z, Actual d r o.subject (p.date false) z ∧ p.excludes false z x) ∧
    (k < l ↔ tracks p base up) := by
  obtain ⟨seen,gone,contrary⟩ := PresentCause.contrast p
  refine ⟨credit p base,seen,gone,contrary,?_⟩
  have kept : ∀ a, force c base (p.date false) up a → force c base (p.date true) up a := by
    intro a prior
    obtain ⟨first,old⟩ := (call before (p.trial false) prior.1).mp prior
    exact (call before (p.trial true) prior.1).mpr ⟨first,keep a prior.1 first old⟩
  rw [freshMovement weak strong kept]
  constructor
  · rintro ⟨a,hit,no⟩
    obtain ⟨first,last⟩ := (call before (p.trial true) hit.1).mp hit
    refine ⟨a,hit.1,first,?_⟩
    rintro (_|_)
    · exact iff_of_false (fun yes => no ((call before (p.trial false) hit.1).mpr
        ⟨first,yes⟩)) gone
    exact iff_of_true last seen
  rintro ⟨a,check,first,test⟩
  exact ⟨a,(call before (p.trial true) check).mpr ⟨first,(test true).mpr seen⟩,
    fun hit => gone ((test false).mp ((call before (p.trial false) check).mp hit).2)⟩

end Ethica.Proofs.IV
