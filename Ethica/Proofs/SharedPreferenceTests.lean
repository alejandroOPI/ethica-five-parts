import Ethica.Proofs.SharedPreference
import Ethica.Proofs.ApprovalEffortTests
import Ethica.Proofs.EmulationTests

namespace Ethica.Proofs.III.SharedPreferenceTests

open II Coactivation SharedPreference
open ApprovalEffortTests (audience regard)

noncomputable section

/-- Both traces need the room. The first also needs the tune,
the second the face of the listener. In the dependent case
remembering her reaction also requires recalling the tune. -/
inductive Mark where
  | room
  | tune
  | face
  deriving DecidableEq

open Mark

def record (dependent : Bool) : Memory Nat Mark where
  archive := {
    met := fun s y => y = s
    code := fun y k => k = room ∨
      ((y = 0 ∨ dependent = true) ∧ k = tune) ∨ (y ≠ 0 ∧ k = face)
    nonempty := fun _ => ⟨room,.inl rfl⟩
    impacts := fun _ _ => 2
    depth := fun _ => 2
    erased := fun _ _ _ => False }
  cue := id
  now := 2

theorem preserved (dep : Bool) (s : Nat) (early : s < 2) : (record dep).intact s := by
  intro k mem
  exact ((record dep).archive.retainedIff _ _ _).mpr
    ⟨early,⟨s,rfl,mem⟩,Nat.le_refl _,fun _ _ _ => id⟩

/-- The active contact for the pictured response has exactly
one external contributor. -/
theorem named (b : Bool) : identifies (audience b) (audience b).names 2 := by
  rintro v ⟨_,diff,req,law,_,key,_⟩
  change req = DispositionTests.inputs 4 at law
  change (1 : Nat) ≠ v at diff
  rw [law] at key
  simp [DispositionTests.inputs] at key
  have eq : v = (2 : Nat) := key.resolve_left (Ne.symm diff)
  subst v
  exact (audience b).refers

def first (b d : Bool) (s : Nat) := d = b ∧ s = 0

def after (original report d : Bool) :=
  Memory.add (first original d) 1
    ((episode (audience report) (audience report).names).attachment 2 d ())

theorem initial (dep b : Bool) : (record dep).holds (first b b) (fun _ => False) :=
  ((record dep).present _).mpr ⟨0,⟨rfl,rfl⟩,preserved dep 0 (by decide)⟩

theorem separate (old : Nat → Prop) (exactly : ∀ s, old s ↔ s = 0) :
    (record false).independent 1 old := by
  rintro ⟨s,prior,_,sub⟩
  have eq := (exactly s).mp prior
  subst s
  have bad := sub tune (.inr (.inl ⟨.inl rfl,rfl⟩))
  simp [Memory.needs,record] at bad

/-- Strictly greater resilience for love and for hatred. Losing
the room still removes both reasons together. -/
theorem together (b : Bool) :
    (record false).firmer (first b b) (after b b b) ∧
    (record false).holds (after b b b) (· = tune) ∧
    ¬ (record false).holds (first b b) (· = tune) ∧
    ¬ (record false).holds (after b b b) (· = room) := by
  have fresh := separate (first b b) (fun s => by simp [first])
  have live := preserved false 1 (by decide)
  have cause := named b
  have valence := (attached _ _ (regard b)).mpr cause
  have add := (III.p31 (audience b) (regard b) (audience b).names
    (record false) (first b) 1).1.mpr ⟨cause,live,fresh⟩
  refine ⟨add,⟨1,.inr ⟨rfl,valence⟩,((record false).available _ _).mpr ⟨live,?_⟩⟩,?_,?_⟩
  · rintro _ key rfl
    simp [Memory.needs,record] at key
  · rintro ⟨_,⟨_,rfl⟩,hit⟩
    exact (((record false).available _ _).mp hit).2 tune (.inr (.inl ⟨.inl rfl,rfl⟩)) rfl
  rintro ⟨s,_,hit⟩
  exact (((record false).available s _).mp hit).2 room (.inl rfl) rfl

/-- Distinct date, an extra face and a fully matching attitude
still fail when the newer memory needs all the earlier marks. -/
theorem redundant (b : Bool) :
    (record true).intact 1 ∧ (record true).needs 1 face ∧ ¬ (record true).needs 0 face ∧
    (episode (audience b) (audience b).names).attachment 2 b () ∧
    ¬ (record true).firmer (first b b) (after b b b) := by
  refine ⟨preserved true 1 (by decide),.inr (.inr ⟨by decide,rfl⟩),
    by simp [Memory.needs,record],(attached _ _ (regard b)).mpr (named b),?_⟩
  intro firm
  have none := ((record true).gainIff 1 _ _).mp firm
  refine none.2.2 ⟨0,⟨rfl,rfl⟩,preserved true 0 (by decide),?_⟩
  intro k
  simp [Memory.needs,record]
  grind

theorem opposed (b : Bool) :
    (record false).holds (after (!b) b true) (fun _ => False) ∧
    (record false).holds (after (!b) b false) (fun _ => False) :=
  ((III.p31 (audience b) (regard b) (audience b).names
    (record false) (first (!b)) 1).2 _ (named b)
    (((record false).available _ _).mpr ⟨preserved false 1 (by decide),fun _ _ => id⟩)).mpr
    (initial false (!b))

/-- Erase just the tune. The newer trace still responds. The old
opposite attitude was once present but the division has gone. -/
theorem fades (b : Bool) :
    (record false).holds (first (!b) (!b)) (fun _ => False) ∧
    (record false).holds (after (!b) b b) (· = tune) ∧
    ¬ ((record false).holds (after (!b) b true) (· = tune) ∧
      (record false).holds (after (!b) b false) (· = tune)) := by
  have responds : ((record false).damaged (· = tune)).responds 2 1 1 := by
    apply ((record false).available 1 _).mpr
    refine ⟨preserved false 1 (by decide),?_⟩
    rintro _ mem rfl
    simp [Memory.needs,record] at mem
  refine ⟨initial false (!b),⟨1,.inr ⟨rfl,(attached _ _ (regard b)).mpr (named b)⟩,responds⟩,?_⟩
  intro mixed
  have old := ((III.p31 (audience b) (regard b) (audience b).names
    (record false) (first (!b)) 1).2 _ (named b) responds).mp mixed
  exact (together (!b)).2.2.1 old

/-- The other person's joy reaches the observer even when the
name of its cause is lost. -/
theorem anonymous :
    ApprovalEffort.Audience.reacts true (audience true).response ∧
    ¬ (record false).firmer (first true true) (Memory.add (first true true) 1
      ((episode (audience true) (fun _ => none)).love 2 ())) := by
  refine ⟨(audience true).copy (regard true),?_⟩
  intro firm
  have credit := (III.p31 (audience true) (regard true) (fun _ => none)
    (record false) (first true) 1).1.mp firm
  have impossible : (none : Option Nat) = some 2 := credit.1 _ (audience true).other
  contradiction

open Emulation EmulationTests IncidentalDesireTests

/-- Matching conscious desires can reinforce an earlier desire.
Interchanging two names leaves the affirmative response in place
while losing this reinforcement for the same object. -/
theorem sameDesire :
    (record false).firmer (· = 0) (Memory.add (· = 0) 1
      (Emulation.directed (mine id) (wants true) false)) ∧
    wants true 2 ∧ ¬ (record false).firmer (· = 0) (Memory.add (· = 0) 1
      (Emulation.directed (mine Bool.not) (wants true) false)) := by
  refine ⟨((record false).gainIff _ _ _).mpr ⟨shared.2.1,preserved false _ (by decide),
    separate _ (fun _ => Iff.rfl)⟩,exchanged.2.1,?_⟩
  intro firm
  exact exchanged.2.2.2.2 (((record false).gainIff _ _ _).mp firm).1

end
end Ethica.Proofs.III.SharedPreferenceTests
