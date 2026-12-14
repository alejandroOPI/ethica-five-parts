import Ethica.Proofs.Contrast
import Ethica.Proofs.Detachment

namespace Ethica.Proofs

open PartIII Affect

namespace III.AmbivalenceTests

/-- The same feature occurs twice. The earlier image brings joy,
the current one pain. Transfer changes only the causal idea. -/
def pair (transfer : Bool) : Encounter Bool Unit where
  seen t x := (t = 0 ∧ x = false) ∨ (t = 1 ∧ x = true)
  feature _ _ := True
  felt t a := (t = 0 ∧ a = positive 1) ∨ (t = 1 ∧ a = negative 1)
  credits t x a := t = 1 ∧ x = true ∧ (a = negative 1 ∨ (transfer = true ∧ a = positive 1))

theorem localOnly :
    let e := pair true
    e.hate 1 true ∧ e.love 1 true ∧ ¬ e.assigns 1 := by
  obtain ⟨hate, love, _⟩ := featureConflict (pair true) (x := false) (y := true) (f := ())
    Nat.zero_lt_one (by decide : 0 < 1) (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩)
    ⟨trivial,trivial⟩ (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) ⟨rfl,rfl,Or.inl rfl⟩
    (fun _ => ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩)
  have hit := ((pair true).evokesIff 1 false (positive 1)).mpr
    ⟨false, (), 0, by decide, Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩, trivial, trivial⟩
  exact ⟨hate, love, fun law => Bool.false_ne_true (law _ _ hit).2.1⟩

theorem noTransfer :
    let e := pair false
    e.evokes 1 true (positive 1) ∧ e.hate 1 true ∧ ¬ e.love 1 true := by
  refine ⟨((pair false).evokesIff 1 true (positive 1)).mpr
    ⟨false, (), 0, by decide, Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩, trivial, trivial⟩,
    ⟨negative 1, Or.inl ⟨Or.inr ⟨rfl,rfl⟩, Or.inr ⟨rfl,rfl⟩⟩,
      ⟨rfl,rfl,Or.inl rfl⟩, Nat.zero_lt_one⟩, ?_⟩
  rintro ⟨a, _, ⟨_, _, rfl | ⟨h,_⟩⟩, joy⟩
  · exact Nat.lt_irrefl 0 joy
  · cases h

/-- Both cues accompany the first joy. The second image has only
one of them. The disjoint background evokes the same joy on its own. -/
def duet : Encounter Bool Bool where
  seen t x := t = 0 ∧ x = false
  feature x f := x = false ∨ f = true
  felt t a := t = 0 ∧ a = positive 1
  credits _ _ _ := False

theorem disjointCues :
    let bg := fun f => f = false
    (∀ f, duet.feature true f → ¬ bg f) ∧
    (duet.contrast (fun _ => False)).love 1 true ∧
    (duet.contrast bg).evokes 1 true (positive 1) ∧
    ¬ (duet.contrast bg).love 1 true := by
  have pair : duet.feature false true ∧ duet.feature true true :=
    ⟨Or.inl rfl, Or.inr rfl⟩
  have hit := (duet.evokesIff 1 true (positive 1)).mpr
    ⟨false,true,0,Nat.zero_lt_one,⟨rfl,rfl⟩,⟨rfl,rfl⟩,pair⟩
  have alone := duet.isolated (x := false) (a := positive 1) Nat.zero_lt_one
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ pair
  refine ⟨?_, alone.1 Nat.zero_lt_one, hit, ?_⟩
  · rintro f (h | rfl) eq
    · cases h
    · cases eq
  · rintro ⟨a,_,credited,_⟩
    obtain ⟨evoked,no⟩ := (duet.difference _ _ _ _).mp credited
    obtain ⟨_,_,t,earlier,_,felt,_⟩ := (duet.evokesIff _ _ _).mp evoked
    exact no ((featureHistory _ _ _ _).1.mpr
      ⟨false,t,rfl,earlier,⟨false,⟨felt.1,rfl⟩,Or.inl rfl⟩,felt⟩)

end III.AmbivalenceTests

namespace V.DetachmentTests

inductive Thought where
  | name | title | music
open Thought

/-- Two joyful occasions and one painful one. A person's name and
title both identify that person. Music presents no external cause. -/
def evenings : Context Nat Thought Unit where
  joy a := a = 0 ∨ a = 1
  sadness a := a = 2
  withIdea _ p := p = name
  presents p _ := p ≠ music

def first (a : Nat) := a = 0

theorem independent :
    let d := evenings.rejoin () first (fun _ p => p = music)
    evenings.fluctuation () first ∧ ¬ d.fluctuation () first ∧
      d.joy 0 ∧ d.withIdea 0 music ∧ ¬ d.love () 0 ∧ d.fluctuation () (fun _ => True) := by
  have same : evenings.cause () 0 := ⟨name, rfl, by intro h; cases h⟩
  have loss : evenings.hate () 2 := ⟨rfl, same⟩
  obtain ⟨love, hate, gone⟩ := p2 evenings () first (fun _ p => p = music)
    (fun _ _ _ eq refers => refers eq)
  exact ⟨⟨0, 2, ⟨Or.inl rfl, same⟩, loss, Or.inl rfl⟩, gone, Or.inl rfl,
    Or.inr ⟨rfl,rfl⟩, fun h => ((love 0).mp h).2 rfl,
    1, 2, (love 1).mpr ⟨⟨Or.inr rfl, same⟩, by unfold first; decide⟩,
    (hate 2).mpr ⟨loss, by unfold first; decide⟩, Or.inl trivial⟩

theorem alias :
    let d := evenings.rejoin () first (fun _ p => p = title)
    ¬ d.withIdea 0 name ∧ d.love () 0 ∧ d.fluctuation () first := by
  let d := evenings.rejoin () first (fun _ p => p = title)
  have love : d.love () 0 :=
    ⟨Or.inl rfl, title, Or.inr ⟨rfl,rfl⟩, by intro h; cases h⟩
  have loss : d.hate () 2 := by
    refine ⟨rfl, name, Or.inl ⟨rfl, fun h => ?_⟩, by intro h; cases h⟩
    exact (by decide : 2 ≠ 0) h.1
  refine ⟨?_, love, 0, 2, love, loss, Or.inl rfl⟩
  rintro (⟨_,keep⟩ | ⟨_,eq⟩)
  · exact keep ⟨rfl, by intro h; cases h⟩
  · cases eq

end V.DetachmentTests

end Ethica.Proofs
