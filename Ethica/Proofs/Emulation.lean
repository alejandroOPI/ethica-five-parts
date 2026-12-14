import Ethica.Proofs.FellowFeeling
import Ethica.Proofs.IncidentalDesire

namespace Ethica.Proofs.III

open I II PartII PartIII FellowFeeling AwareEffort ActualEssence Sustaining
open IncidentalDesire HelpfulImage PowerVariation

namespace Emulation

variable {F G X A W O Act K N : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {z e : X} {k : K}

/-- One possible movement of a body in III.27. The trial for
none keeps all signs. The trial for some g suppresses just the
designated sign of object g. The interpretation of signs as
identifying objects is independent of the response rules. -/
structure Study (F G : Type) where
  subject : Constitution F
  move : subject.body.a.Entity
  input : F → Prop
  key : G → F
  trial : Option G → Nat

variable (s : Study F G)

def signs (cut : Option G) (a : F) := s.input a ∧ ∀ g, cut = some g → a ≠ s.key g

def tracks (wish : Nat → Prop) :=
  ∀ cut, wish (s.trial cut) ↔ s.subject.body.available (signs s cut) s.move

/-- Operational reading of *ejusdem rei cupiditas*. The
affirmative response is present. Of all the object signs, removing
just this one prevents it. This test of dependence cannot decide
by itself whether the subject understands an object as an end. -/
def directed (wish : Nat → Prop) (g : G) :=
  wish (s.trial none) ∧ ∀ h, ¬ wish (s.trial (some h)) ↔ h = g

/-- Calibrate the movement to the monitored contribution, never
to an assumed desire. Only a trial with a positive contribution
needs to fall within the conscious episode. -/
theorem monitor (h : Ground f) (op : Operation p t m)
    (reg : d.Registered r o.subject) (law : Laws q nature world out (i.idea o.subject) members)
    (via : route q out (i.idea o.subject) z k)
    (probe : Probe d r q t m z (i.idea e) k)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (fit : ∀ cut, r.exerts (d.date (s.trial cut)) z (i.idea e) ↔
      s.subject.body.available (signs s cut) s.move)
    (episode : ∀ cut, r.exerts (d.date (s.trial cut)) z (i.idea e) →
      (∃ u, d.event (s.trial cut) o.subject u) ∧
      ∀ v, view.atLevel 1 (d.date (s.trial cut)) = view.atLevel 1 v →
        f.holds v (i.idea o.subject) →
        q.present (i.idea o.subject) v 0 ∧ r.exerts v z (i.idea e)) :
    tracks s (fun n => IncidentalDesire.Desire q nature t m out
      (i.idea o.subject) z k view (d.date n)) := by
  intro cut
  rw [← fit]
  constructor
  · intro yes
    obtain ⟨_,_,req,rule,own,acts⟩ := necessary probe (panel := (· = e)) rfl view yes
    exact acts _ (probe.uses req rule own)
  intro acts
  obtain ⟨⟨u,ev⟩,on⟩ := episode cut acts
  have aware := SupportForImages.awareness h op reg ev view dates law
    (fun v same alive => (on v same alive).1)
  have knows := (SelfAccess.transfer i o.subject _ _ _ dates
    (view.same 1 (d.date (s.trial cut)))).mpr (BodilyKnowledge.byEvent d reg o.includes ev)
  apply (criterion h op law via probe (panel := (· = e)) rfl view aware
    (fun v same _ => (on v same (knows v same)).2)).mpr
  obtain ⟨req,rule,own,other⟩ := probe.ready (s.trial cut)
  refine ⟨⟨e,rfl,rfl⟩,(),req,rule,own,fun a mem => ?_⟩
  by_cases eq : a = z
  · exact eq.symm ▸ acts
  exact other a mem eq

variable {s} {v : Study F G} {their mine : Nat → Prop} {g : G}

/-- Pair a particular movement in the picture with a particular
movement in the observer. A match in counts alone supplies no
such pairing valid under interventions. -/
def copies (s v : Study F G) :=
  ∀ pos neg, s.subject.rule s.move pos neg → ∃ yes no, v.subject.rule v.move yes no ∧
    (∀ a, yes a → pos a) ∧ (∀ a, no a → neg a)

/-- Every positive or negative condition of the copied rule
also occurs in the source rule. Only signs tested by both
constitutions have to agree for this step. -/
theorem pass (rules : copies s v)
    (same : ∀ a, v.subject.tests a → s.subject.tests a → (v.input a ↔ s.input a))
    (left : tracks s their) (right : tracks v mine)
    {j l : Option G} (identifies : ∀ a, v.subject.tests a →
      ((∀ b, l = some b → a ≠ v.key b) ↔ (∀ b, j = some b → a ≠ s.key b))) :
    their (s.trial j) → mine (v.trial l) := by
  have agrees (a) (used : v.subject.tests a) (old : s.subject.tests a) : signs v l a ↔ signs s j a :=
    and_congr (same a used old) (identifies a used)
  intro wish
  obtain ⟨pos,neg,law,on,off⟩ := (s.subject.realizes _ _).mp ((left j).mp wish)
  obtain ⟨yes,no,rule,need,stop⟩ := rules _ _ law
  exact (right l).mpr ((v.subject.realizes _ _).mpr ⟨yes,no,rule,
    fun a mem => (agrees a ⟨_,_,_,rule,.inl mem⟩
      ⟨_,_,_,law,.inl (need a mem)⟩).mpr (on a (need _ mem)),
    fun a mem => mt (agrees a ⟨_,_,_,rule,.inr mem⟩
      ⟨_,_,_,law,.inr (stop a mem)⟩).mp (off a (stop _ mem))⟩)

/-- The two bodies can use the same signal for different
objects. The comparison determines the observer's object exactly
up to this relabelling, including cases with aliases. -/
theorem translated (forward : copies s v) (back : copies v s)
    (same : ∀ a, v.subject.tests a → (v.input a ↔ s.input a))
    (left : tracks s their) (right : tracks v mine)
    (aim : directed s their g) (rename : G → G)
    (keys : ∀ b, v.key b = s.key (rename b)) :
    mine (v.trial none) ∧
    (∀ b, ¬ mine (v.trial (some b)) ↔ rename b = g) ∧
    (∀ a, directed v mine a ↔ ∀ b, rename b = g ↔ b = a) := by
  have first := pass forward (fun k u _ => same k u) left right (l := none)
    (by simp) aim.1
  have drop (b) : ¬ mine (v.trial (some b)) ↔ rename b = g := by
    rw [← aim.2]
    apply not_congr
    exact ⟨pass back (fun k _ u => (same k u).symm) right left (by simp [keys]),
      pass forward (fun k u _ => same k u) left right (by simp [keys])⟩
  exact ⟨first,drop,fun a => by simp only [directed,first,true_and,drop]⟩

end Emulation

open Emulation

/-- III.27S, emulation on the selected route. The new desire
depends on one designated object sign. Its removal is the control
for acquisition. Other reasons for already wanting that object
through another route remain open. -/
theorem emulation {F G : Type} {s v : Study F G} {their mine : Nat → Prop} {g : G}
    (forward : copies s v) (back : copies v s)
    (same : ∀ a, v.subject.tests a → (v.input a ↔ s.input a))
    (left : tracks s their) (right : tracks v mine)
    (aim : Emulation.directed s their g) (keys : v.key = s.key) :
    Emulation.directed v mine g ∧ ¬ mine (v.trial (some g)) := by
  have answer := translated forward back same left right aim id (fun b => congrFun keys b)
  exact ⟨(answer.2.2 g).mpr (fun _ => Iff.rfl),(answer.2.1 g).mpr rfl⟩

end Ethica.Proofs.III
