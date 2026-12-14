import Ethica.Proofs.Endeavour
import Ethica.Proofs.Sympathy

namespace Ethica.Proofs.III

open PartIII Affect

variable {K Y X : Type}

/-- Occasions for one attitude toward one fixed object. A single
occasion may give grounds for both love and aversion. -/
abbrev Backing (K : Type) := K → Bool → Prop

namespace Backing

variable (old next : Backing K) (b : Bool)

def survives (lost : K → Prop) := ∃ i, old i b ∧ ¬ lost i

def firmer :=
  (∀ lost, survives old b lost → survives next b lost) ∧
  ∃ lost, survives next b lost ∧ ¬ survives old b lost

theorem firmerIff :
    firmer old next b ↔ (∀ i, old i b → next i b) ∧ ∃ i, next i b ∧ ¬ old i b := by
  constructor
  · rintro ⟨keeps,lost,⟨j,yes,here⟩,gone⟩
    refine ⟨fun i was => ?_,j,yes,fun h => gone ⟨j,h,here⟩⟩
    obtain ⟨k,new,eq⟩ := keeps (fun k => k ≠ i) ⟨i,was,fun h => h rfl⟩
    exact Classical.byContradiction fun no => eq fun same => no (same ▸ new)
  · rintro ⟨kept,i,new,fresh⟩
    refine ⟨fun lost ⟨j,h,live⟩ => ⟨j,kept j h,live⟩,
      fun j => old j b,⟨i,new,fresh⟩,?_⟩
    exact fun ⟨_,h,no⟩ => no h

def add (key : K) (reaction : Bool → Prop) : Backing K :=
  fun j sign => old j sign ∨ (j = key ∧ reaction sign)

theorem addIff (key : K) (reaction : Bool → Prop) :
    firmer old (add old key reaction) b ↔ reaction b ∧ ¬ old key b := by
  rw [firmerIff]
  constructor
  · rintro ⟨_,i,was|⟨rfl,yes⟩,fresh⟩
    · exact (fresh was).elim
    · exact ⟨yes,fresh⟩
  · exact fun ⟨yes,fresh⟩ => ⟨fun _ h => Or.inl h,key,Or.inr ⟨rfl,yes⟩,fresh⟩

def divided := survives old true (fun _ => False) ∧ survives old false (fun _ => False)

end Backing

/-- The observer may keep the bodily response but lose track of
what it was about. The explanation names the represented object. -/
structure Opinion (Y : Type) where
  image : Rehearsal
  reason : Explanation Y

namespace Opinion

variable (o : Opinion Y) (x : Y)

def pictured (b : Bool) := approves b o.image.observed ∧ o.reason.pictured x

def feels (b : Bool) :=
  let c := o.reason.accompanies o.image.response
  if b then c.love x () else c.hate x ()

theorem feelsIff (b : Bool) :
    o.feels x b ↔ approves b o.image.observed ∧ ¬ o.reason.lost x := by
  let d := o.image
  have same := imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
  have direction := d.own.direction d.received
  have credit := o.reason.identified x d.response
  cases b
  · exact credit.2.trans (and_congr_left fun _ => direction.2.2.2.trans same.2.1)
  · exact credit.1.trans (and_congr_left fun _ => direction.2.2.1.trans same.1)

def moves {c : Scene X} (r : Means c) (b : Bool) := o.feels x b ∧ r.tries b

end Opinion

/-- III.31. Agreement supplies another occasion for an attitude.
Contrary responses can remain effective at once. For a desire to
act, also check that the imitated change can reach an operation. -/
theorem renewedBacking (o : Opinion Y) (x : Y) (b : Bool) (pictured : o.pictured x b)
    (old : Backing K) (key : K) :
    let next := Backing.add old key (o.feels x)
    (Backing.firmer old next b ↔ ¬ o.reason.lost x ∧ ¬ old key b) ∧
    (Backing.survives old (!b) (fun _ => False) → ¬ o.reason.lost x →
      Backing.divided next) ∧
    ∀ {Z : Type} {c : Scene Z} (r : Means c), r.analyzed →
      (o.feels x b → c.motive b) →
      (Backing.firmer old (Backing.add old key (o.moves x r)) b ↔
        ¬ o.reason.lost x ∧ r.imagined b ∧ ¬ old key b) := by
  intro next
  have same : o.feels x b ↔ ¬ o.reason.lost x :=
    (o.feelsIff x b).trans (and_iff_right pictured.1)
  refine ⟨(Backing.addIff old b key _).trans (and_congr_left fun _ => same),?_,?_⟩
  · rintro ⟨i,was,here⟩ kept
    have stays : Backing.survives next (!b) (fun _ => False) := ⟨i,Or.inl was,here⟩
    have joins : Backing.survives next b (fun _ => False) :=
      ⟨key,Or.inr ⟨rfl,same.mpr kept⟩,id⟩
    cases b
    · exact ⟨stays,joins⟩
    · exact ⟨joins,stays⟩
  · intro Z c r back register
    rw [Backing.addIff]
    exact ⟨fun ⟨⟨feeling,_,start⟩,fresh⟩ =>
      ⟨same.mp feeling,(r.routeIff back b).mpr start,fresh⟩,
      fun ⟨kept,route,fresh⟩ =>
        ⟨⟨same.mpr kept,(representedMeans r back b (register (same.mpr kept)) route).2⟩,fresh⟩⟩

end Ethica.Proofs.III
