import Ethica.Proofs.Association

namespace Ethica.Proofs.III.AssociationTests

open PartIII Affect

inductive Subject where
  | visitor | colleague | unknown | classImage
  deriving DecidableEq

open Subject

/-- The stranger, the colleague and an unrecognized member belong
to the same group. Only the first two are conceived under it. -/
abbrev member (x : Subject) := x ≠ classImage

def scene (a : Affect) (transfer : Bool) : Encounter Subject Unit where
  seen t x := t = 0 ∧ x = visitor
  feature x _ := x ≠ unknown
  felt t b := t = 0 ∧ b = a
  credits t x b := b = a ∧ ((t = 0 ∧ x = visitor) ∨ (t = 1 ∧ transfer = true))

theorem recovered (a b : Affect) (transfer : Bool) (x : Subject) :
    (scene a transfer).evokes 1 x b ↔ x ≠ unknown ∧ b = a := by
  rw [Encounter.evokesIff]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨_, eq⟩, _, noticed⟩
    exact ⟨noticed, eq⟩
  · rintro ⟨seen, rfl⟩
    exact ⟨visitor, (), 0, by decide, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, (by decide : visitor ≠ unknown), seen⟩

theorem attributed (a : Affect) : (scene a true).assigns 1 :=
  fun x b hit => ⟨((recovered a b true x).mp hit).2, Or.inr ⟨rfl,rfl⟩⟩

theorem generalizes (a : Affect) :
    (scene a true).attachment 0 visitor a ∧
    (scene a true).attachment 1 classImage a ∧
    (scene a true).attachment 1 colleague a := by
  obtain ⟨original, group, all⟩ :=
    recognizedGroup (scene a true) (stranger := visitor) (category := classImage)
      (t := 0) (a := a) (group := ()) (by decide : 0 < 1)
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl, Or.inl ⟨rfl,rfl⟩⟩
      (by decide : visitor ≠ unknown) (by decide : classImage ≠ unknown) (fun y _ => attributed a y a)
  exact ⟨original, group, all _ (by decide : colleague ≠ unknown)⟩

theorem unnoticed :
    let e := scene (negative 1) true
    member visitor ∧ member colleague ∧ member unknown ∧
      e.hate 0 visitor ∧ e.hate 1 classImage ∧ e.hate 1 colleague ∧
      ¬ e.hate 1 unknown := by
  obtain ⟨original, group, other⟩ := generalizes (negative 1)
  refine ⟨by decide, by decide, by decide, original.2 Nat.zero_lt_one,
    group.2 Nat.zero_lt_one, other.2 Nat.zero_lt_one, ?_⟩
  rintro ⟨b, immediate | recalled, _⟩
  · cases immediate.1.1
  · exact ((recovered _ b true unknown).mp recalled).1 rfl

theorem withoutAttribution :
    let e := scene (negative 1) false
    e.credits 0 visitor (negative 1) ∧ e.evokes 1 classImage (negative 1) ∧
      ¬ e.assigns 1 ∧ ¬ e.hate 1 classImage := by
  have hit := (recovered (negative 1) (negative 1) false classImage).mpr ⟨by decide,rfl⟩
  have no (b) : ¬ (scene (negative 1) false).credits 1 classImage b := by
    rintro ⟨_, ⟨h,_⟩ | ⟨_,h⟩⟩ <;> cases h
  exact ⟨⟨rfl, Or.inl ⟨rfl,rfl⟩⟩, hit, fun law => no _ (law _ _ hit),
    fun ⟨b, _, cause, _⟩ => no b cause⟩

end Ethica.Proofs.III.AssociationTests
