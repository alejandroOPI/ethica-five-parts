import Ethica.Proofs.CommonSubject
import Ethica.Proofs.ExternalDestructionTests

namespace Ethica.Proofs.III.CommonSubjectTests
open I II PartIII ExternalDestructionTests Sustaining CommonSubject
open DurationKnowledgeTests (ground frame)

abbrev modes (z : Nat) := z ≠ 0

theorem allHere (z) : marked.present z start 0 := by
  simp [marked,start]

theorem work : supplied marked modes := by
  intro a nonzero
  have notSub : ¬ Substance frame a := fun h => nonzero (Witness.only h)
  rcases markedLive start 0 a notSub (allHere a) with direct | ⟨b,edge,_⟩
  · obtain ⟨_,bad⟩ := direct
    cases bad
  exact ⟨b,fun eq => edge.2.1 (eq.symm ▸ Witness.sub),edge⟩

theorem attack : Attack marked profile 2 3 start 0 1 1 :=
  ⟨by decide,mode,present,allHere 2,
    ⟨by decide,fun h => (by decide : (2 : Nat) ≠ 0) (Witness.only h),
      ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,cut,renewsHere⟩

/-- A common assembly 5 includes all modes initially working
together. A mode is also internal to itself. -/
def assembly : World Nat := { world with
  internalTo := fun a b => a = b ∨ b = 5 ∧ modes a }

/-- Every member is present at the destructive encounter. 2
supplies 1, yet they can form a remainder without 3. The weak
notion of membership satisfies III.4 and violates III.5. -/
theorem gathered :
    E3P4 assembly ∧ ¬ E3P5 assembly ∧
    (∀ a, assembly.internalTo a 5 → marked.present a start 0) ∧
    supplied marked modes ∧ ¬ required marked modes 2 3 ∧
    ∃ group, supplied marked group ∧ group 2 ∧ ¬ group 3 := by
  obtain ⟨_,_,_,_,_,_,all⟩ := CommonSubject.split ground ExternalDestructionTests.dated markedLive attack
  obtain ⟨group,_,stable,two,three⟩ := all modes work (by decide)
  refine ⟨?_,?_,fun a _ => allHere a,work,
    incompatible ground ExternalDestructionTests.dated markedLive attack work (by decide),group,stable,two,three⟩
  · rintro _ _ ⟨rfl,rfl⟩ (bad|⟨bad,_⟩) <;> cases bad
  · exact fun law => law 2 3 ⟨rfl,rfl⟩
      ⟨5,.inr ⟨rfl,by decide⟩,.inr ⟨rfl,by decide⟩⟩

/-- By contrast, 2 cannot remain in any supplied group
without 1. Still 1 is dispensable for the assembly as a whole. -/
theorem localOnly :
    required marked modes 2 1 ∧ ¬ indispensable marked modes 1 := by
  constructor
  · intro group _ stable two
    obtain ⟨a,inside,edge⟩ := stable 2 two
    have eq : a = 1 := edge.2.2.1.2
    exact eq ▸ inside
  intro must
  have stable : supplied marked (fun a => 3 ≤ a) := by
    intro b large
    obtain ⟨a,_,edge⟩ := work b (by unfold modes; omega)
    have eq : a = b+1 := by
      have key := edge.2.2.1.2
      simpa [show ¬ b ≤ 2 by omega] using key
    exact ⟨a,by omega,edge⟩
  exact (by decide : ¬ (3 : Nat) ≤ 1)
    (must _ (fun _ le => by unfold modes; omega) ⟨3,by decide⟩ stable)

/-- Keep the same actual encounter. Make 1 and 2 constituents
of one individual, but allow the assembly to function without 3.
The supply law itself gives the pairwise test in both directions. -/
def pair : World Nat := { world with
  internalTo := fun a z => z = 5 ∧ (a = 1 ∨ a = 2) }

theorem coupled :
    E3P5 pair ∧ Compatible pair 1 2 ∧ pair.canDestroy 2 3 ∧
      ¬ ExternalDestruction.Exercise marked profile pair := by
  have both (a b : Nat) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) :
      required marked modes a b := by
    intro group _ stable active
    obtain ⟨c,inside,edge⟩ := stable a active
    have other : c = 3 - a := by
      have same := edge.2.2.1.2
      simpa [show a ≤ 2 by omega] using same
    rcases (show b = a ∨ b = c by omega) with rfl | rfl <;> assumption
  refine ⟨CommonSubject.separation (nature := profile) ground ExternalDestructionTests.dated
    markedLive pair (fun _ => modes) (fun _ => work)
    (fun a _ h => by have := h.2; unfold modes; omega)
    (fun a b _ ha hb => both a b ha.2 hb.2) ?_,
    ⟨5,⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩⟩,⟨rfl,rfl⟩,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨_,_,_,_,attack⟩
  intro uniform
  obtain ⟨_,j,_,_,_,_,_,_,_,_,_,same⟩ := uniform.witness 2 3 ⟨rfl,rfl⟩
  have always := (same 1 5 ⟨rfl,.inl rfl⟩ (true,j+1)).mpr
    (show marked.present 5 (true,j+1) j from .inr ⟨rfl,Nat.le_succ _⟩)
  simp [marked] at always

end Ethica.Proofs.III.CommonSubjectTests
