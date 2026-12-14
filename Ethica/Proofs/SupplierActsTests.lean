import Ethica.Proofs.SupplierActs
import Ethica.Proofs.SustainingTests

namespace Ethica.Proofs.III.SupplierActsTests

open I II PartII Sustaining ExternalDestruction ExternalDestructionTests SustainingTests
open DurationKnowledgeTests (frame ground powers)

/-- The causal graph already allows 6 to act on 3. Let this also
be a standing supply, retaining the dates and the threat from 2. -/
def joint : Scope frame Nat :=
  { assisted with via := fun z x => assisted.via z x ∨ (z = 6 ∧ x = 3) }

theorem dates : DatedLaws joint := by
  refine ⟨schedule.absolute,?_⟩
  rintro z x (old|⟨rfl,rfl⟩)
  · exact schedule.transmits _ _ old
  · intro v n hit
    exact .inr ⟨(hit.resolve_left (by decide)).1,(hit.resolve_left (by decide)).2⟩

private theorem keep {a b : Nat} (edge : Link assisted a b) : Link joint a b :=
  ⟨edge.1,edge.2.1,.inl edge.2.2.1,edge.2.2.2⟩

private theorem sources {z : Nat} (edge : Link joint z 3) : z = 4 ∨ z = 6 := by
  rcases edge.2.2.1 with ((old|bad)|added)
  · exact .inl old.2
  · cases bad.2
  · exact .inr added.1

theorem encounter : ExternalDestruction.Exercise joint profile world := by
  constructor
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
    keep (lift ⟨by decide,fun s => Nat.succ_ne_zero 1 (Witness.only s),
      ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩),?_,?_,?_⟩
  · apply byReserve (fun v _ => v.2) (fun _ => 1) 0
    · exact fun v yes => Nat.le_of_eq (yes.resolve_left (by decide)).2
    · intro z edge v on
      rcases sources edge with rfl|rfl <;> exact (on.resolve_left (by decide)).2
    · exact fun _ _ => Nat.lt_succ_self _
  · intro v z edge _
    rcases sources edge with rfl|rfl <;>
      exact fun _ n _ _ _ _ _ =>
        ⟨(true,n+1),rfl,rfl,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩
  · rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [joint,assisted,marked]

def team (z : Nat) := pair z ∨ 6 ≤ z

private theorem tail (n : Nat) (big : 4 ≤ n) : supplied joint (fun z => n ≤ z) := by
  intro z hz
  exact ⟨z+1,by omega,keep (lift ⟨by omega,fun s => Nat.succ_ne_zero z (Witness.only s),
    ⟨by omega,ite_eq_right (by omega) |>.symm⟩,.inr ⟨by omega,.inl rfl⟩⟩)⟩

theorem internalSupply : supplied joint team := by
  rintro z (mem|big)
  · obtain ⟨u,inside,edge⟩ := together.1 z mem
    exact ⟨u,.inl inside,keep edge⟩
  obtain ⟨u,inside,edge⟩ := tail 6 (by decide) z big
  exact ⟨u,.inr inside,edge⟩

private theorem four : Link joint 4 3 := by
  obtain ⟨z,hz,edge⟩ := together.1 3 (.inl rfl)
  exact (hz.resolve_left edge.1) ▸ keep edge

private theorem six : Link joint 6 3 :=
  ⟨by decide,fun s => (by decide : (6 : Nat) ≠ 0) (Witness.only s),
    .inr ⟨rfl,rfl⟩,.inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩⟩

/-- The chain from 6 never needs 3. In contrast, every chain
from 4 has to use 3 at its first step within this team. -/
theorem twoSources :
    Link joint 4 3 ∧ Link joint 6 3 ∧
    fixes powers joint team 3 4 ∧ ¬ fixes powers joint team 3 6 ∧
    ¬ indispensable joint team 3 := by
  have cost (u : Nat) := coverageIff ground powers (internal joint team)
    (fun _ _ edge => edge.2.2.2.2.2) (fun i => i.1 = 3) u
  have need : CommonSubject.required joint team 4 3 := by
    intro g sub work on
    obtain ⟨u,inside,link⟩ := work _ on
    rcases link.2.2.1 with ((old|added)|bad)
    · have eq : u = 5 := old.2
      have mem := sub u inside
      subst u
      exact ((by unfold team pair; decide : ¬ team 5) mem).elim
    · exact added.1 ▸ inside
    · cases bad.2
  have other : ∀ z, 6 ≤ z → team z := fun _ hz => .inr hz
  refine ⟨four,six,(cost 4).mp (requiredIff.mp need),?_,?_⟩
  · intro fixesSix
    have required := requiredIff.mpr ((cost 6).mpr fixesSix)
    exact (by decide : ¬ 6 ≤ 3) (required _ other (tail 6 (by decide)) (by decide))
  · intro needed
    exact (by decide : ¬ 6 ≤ 3) (needed _ other ⟨6,by decide⟩ (tail 6 (by decide)))

/-- The operational test supplies the premise of III.6 even
though the subject can be dispensed with by another supplier. -/
theorem challenged :
    ¬ indispensable joint team 3 ∧ contributes joint 3 ∧
    ∃ z w v n t, Link joint 3 z ∧ Path (Link joint) z 3 ∧ n < t ∧
      joint.present 2 w n ∧ ¬ joint.present 2 v n ∧ profile 3 w = profile 3 v ∧
      Loss joint 3 w n t ∧ Loss joint z w n t ∧
      joint.present z v n ∧ joint.present z v t ∧ joint.present 3 v t := by
  obtain ⟨edge,_,fixed,_,dispensable⟩ := twoSources
  have test : Sustaining.withdrawal joint team 3 :=
    (withdrawalByActs ground powers).mpr ⟨4,.inl (.inr rfl),edge,fixed⟩
  obtain ⟨_,⟨z,give,_,back,_⟩,danger⟩ := III.p6 ground powers dates encounter internalSupply test
  exact ⟨dispensable,⟨z,give,back⟩,(danger 2 ⟨rfl,rfl⟩).2.2⟩

/-- Admit 5 as well. The chain from 4 can now bypass 3 too.
The contribution still returns, so the test is only sufficient. -/
theorem enlarged :
    supplied joint (fun z => 3 ≤ z) ∧
    ¬ Sustaining.withdrawal joint (fun z => 3 ≤ z) 3 ∧ contributes joint 3 := by
  have work := tail 4 (by decide)
  refine ⟨?_,?_,challenged.2.1⟩
  · intro z hz
    by_cases eq : z = 3
    · subst z; exact ⟨4,by decide,four⟩
    obtain ⟨u,hu,link⟩ := work z (by omega)
    exact ⟨u,by omega,link⟩
  · intro test
    apply (by decide : ¬ 4 ≤ 3)
    apply test _ (fun _ _ => by omega) work
    intro z _ link
    rcases sources link with rfl|rfl <;> decide

end Ethica.Proofs.III.SupplierActsTests
