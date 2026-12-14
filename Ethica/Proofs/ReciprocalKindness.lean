import Ethica.Proofs.ReciprocatedHatred
import Ethica.Proofs.ResemblingAffect
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ReciprocatedHatred
open PowerVariation HelpfulImage RecalledAffect AccidentalAffect SelfAppraisal

variable {F Y : Type} {x : Y} {u : Audience F x}

/-- III.41. Apply the same argument as III.40 to joy. -/
theorem p41 (r : Reading u) (m : Reading.Memory u)
    {names : u.Y → Prop} (loved : (incoming u names).love u.observer.subject ())
    (free : r.unearned m true) {acts : List u.Y}
    (dated : ∀ a ∈ acts, ∃ t, m.earlier a t) (cover : r.covers acts) (meet : r.refines acts) :
    Reading.image u u.spectator ∧ seeks u.response ∧ r.reply.love u.spectator () :=
  r.exchange m (b := true) loved free dated cover meet

namespace ReciprocalKindness

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {base bare solo t n : Nat} {a : Topic X} {y e : X}

abbrev thoughts (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) :=
  thinking (atTime d n) r panel

/-- Identify the roles across the two descriptions. My picture of
the other's attribution can count an indirect cause, or be limited
to immediate contributors. -/
def named (u : Audience F x) (code : u.Y → X)
    (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (base n : Nat)
    (effect : X) (allow : X → Prop) (person : u.Y) :=
  code u.spectator = o.subject ∧
    (ResemblingAffect.context d r panel base n effect allow).cause (code person) ()

/-- Use the acquired change of III.15–16. Two bounds align
the imagined movements with the thoughts the other can produce.
Only a retained family as large as the starting count is needed. -/
theorem byResemblance (u : Audience F x) (code : u.Y → X)
    (other : code u.spectator = o.subject) (self : code u.observer.subject = y)
    (h : Ground f) (reg : d.Registered r o.subject)
    (learned : Incidental d r panel marks excludes base bare solo t n y e a)
    (up : a.helps = true)
    (start : Fits (fun z => thoughts d r panel base z ∧ thoughts d r panel n z)
      (u.pictured.body.number (fun _ => False)))
    (bound : ∀ k, Fits (thoughts d r panel n) k →
      k ≤ u.pictured.body.number (shown u.frame u.mark u.feeling)) :
    seeks u.depicted ∧
    ∀ allow, (incoming u (named u code d r panel base n a.effect allow)).love
      u.observer.subject () ↔ allow y := by
  have change := learned.change.2.2
  rw [up] at change
  have growth := adjoinMovement (next := thoughts d r panel n) start
    (fun _ hit => hit.2) change.1 (fun prior => change.2 prior.1)
  have glad : seeks u.depicted := (u.pictured.body.direction _).1.mpr (bound _ growth)
  refine ⟨glad,?_⟩
  intro allow
  have evidence := (ResemblingAffect.attachmentIff d h reg learned.controls.off learned).2 allow
  rw [up] at evidence
  constructor
  · rintro ⟨_,_,⟨_,cause⟩,rfl⟩
    rw [self] at cause
    exact evidence.mp ⟨change,cause⟩
  intro ok
  exact ⟨glad,_,⟨other,by rw [self]; exact (evidence.mpr ok).2⟩,rfl⟩

variable (s : Reading u) (m : Reading.Memory u)

/-- On this reading every personal deed used to explain a sign
would have required a prior encounter. The restriction concerns
the observer's story, even when that story is mistaken. -/
def opportunity (d : Trials o Nat) (r : CausalAccount f) (n : Nat) (y : X) :=
  ∀ act j, m.earlier act j → ∀ req, s.active req → req act →
    ∃ l < n, ∃ z, BodilyDispositions.contact d.event r d.date l o.subject y z

/-- Absence on earlier trials excludes all such explanations.
A current gain still survives omission of each remembered deed. -/
theorem noOccasion (glad : seeks u.depicted)
    (first : ∀ l < n, ¬ f.holds (d.date l) y)
    (access : opportunity s m d r n y) : s.unearned m true := by
  intro act j prior scored
  have absent (req) (active : s.active req) : ¬ req act := by
    intro use
    obtain ⟨l,lt,_,_,_,_,_,_,part,all⟩ := access act j prior req active use
    exact first l lt (r.present _ _ _ (all _ part))
  have same (k) (test : u.pictured.tests k) :
      s.without act k ↔ shown u.frame u.mark u.feeling k := by
    rw [← s.fits k test]
    constructor
    · exact fun ⟨req,law,on⟩ => ⟨req,law,fun z hit => (on z hit).1⟩
    rintro ⟨req,law,on⟩
    exact ⟨req,law,fun z hit => ⟨on _ hit,fun eq =>
      absent req ⟨k,test,law,on⟩ (eq ▸ hit)⟩⟩
  apply scored.2.2
  apply (FellowFeeling.echo u.like (input := s.without act)
    (source := s.without act) (fun _ _ => Iff.rfl)).1.mpr
  apply (u.pictured.body.direction _).1.mpr
  rw [u.pictured.limited same]
  exact (u.pictured.body.direction _).1.mp glad

end ReciprocalKindness
end Ethica.Proofs.III
