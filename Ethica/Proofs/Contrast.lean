import Ethica.Proofs.Association

namespace Ethica.Proofs.III.Encounter

open PartIII Affect
variable {X F : Type} (e : Encounter X F)

/-- An alternative to supplying an attribution rule from outside the
model. Compare the image against the other cues concurrently available.
Test only the response by association, apart from direct sensations. -/
def contrast (bg : F → Prop) : Encounter X F := { e with
  credits := fun n y a =>
    stirred e.history n (fun f => bg f ∨ e.feature y f) a ∧
    ¬ stirred e.history n bg a }

theorem combined (bg : F → Prop) (n : Nat) (y : X) (a : Affect) :
    stirred e.history n (fun f => bg f ∨ e.feature y f) a ↔
      stirred e.history n bg a ∨ e.evokes n y a := by
  rw [evokes, (featureHistory _ _ _ _).1, (featureHistory _ _ _ _).1, (featureHistory _ _ _ _).1]
  constructor
  · rintro ⟨f,t,left | right,pair⟩
    · exact Or.inl ⟨f,t,left,pair⟩
    · exact Or.inr ⟨f,t,right,pair⟩
  · rintro (⟨f,t,h,pair⟩ | ⟨f,t,h,pair⟩)
    · exact ⟨f,t,Or.inl h,pair⟩
    · exact ⟨f,t,Or.inr h,pair⟩

theorem difference (bg : F → Prop) (n : Nat) (y : X) (a : Affect) :
    (e.contrast bg).credits n y a ↔ e.evokes n y a ∧ ¬ stirred e.history n bg a := by
  change stirred _ _ _ _ ∧ _ ↔ _
  rw [combined]
  exact ⟨fun ⟨h,no⟩ => ⟨h.resolve_left no,no⟩, fun ⟨h,no⟩ => ⟨Or.inr h,no⟩⟩

/-- Reading III.16 by perceived difference. Any history works,
including histories in which the original cue is redundant. -/
theorem isolated {x y : X} {f : F} {t n : Nat} {a : Affect}
    (earlier : t < n) (original : e.seen t x) (experienced : e.felt t a)
    (similar : e.feature x f ∧ e.feature y f) :
    (e.contrast (fun _ => False)).attachment n y a := by
  apply (featureAttachment (e.contrast (fun _ => False)) earlier original experienced similar ?_).2
  intro hit
  exact (e.difference _ n y a).mpr ⟨hit, (featureHistory e.history n (e.feature y) a).2.1⟩

/-- When the background already contains every feature of the
image, this comparison denies credit even for an effective cue. -/
theorem redundant (bg : F → Prop) (n : Nat) (y : X)
    (included : ∀ f, e.feature y f → bg f) :
    ¬ (e.contrast bg).love n y ∧ ¬ (e.contrast bg).hate n y := by
  have none (a) : ¬ (e.contrast bg).credits n y a := by
    intro credit
    obtain ⟨hit, no⟩ := (e.difference bg n y a).mp credit
    obtain ⟨f,t,noticed,pair⟩ := (featureHistory e.history n (e.feature y) a).1.mp hit
    exact no ((featureHistory _ _ _ _).1.mpr ⟨f,t,included _ noticed,pair⟩)
  exact ⟨fun ⟨a,_,credit,_⟩ => none a credit, fun ⟨a,_,credit,_⟩ => none a credit⟩

end Ethica.Proofs.III.Encounter
