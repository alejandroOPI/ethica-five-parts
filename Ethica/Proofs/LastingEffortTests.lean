import Ethica.Proofs.LastingEffort
import Ethica.Proofs.SustainingTests

namespace Ethica.Proofs.III.LastingEffortTests

open I II PartII ExternalDestruction ExternalDestructionTests SustainingTests
open DurationKnowledgeTests ExternalDurationTests IndefiniteDuration

theorem supplier (u : Nat) (back : Link assisted u 3) : u = 4 :=
  (back.2.2.1.resolve_right (by rintro ⟨_,bad⟩; cases bad)).2

theorem earlier (v : W) (n k : Nat) (le : n ≤ k) (last : assisted.present 3 v k) :
    assisted.present 3 v n := by
  obtain ⟨on,limit⟩ := last.resolve_left (by decide)
  exact .inr ⟨on,Nat.le_trans le limit⟩

theorem renewsPair (z : Nat) (edge : Link assisted z 3) (_ : assisted.present z start 0) :
    renews assisted profile 3 z start 0 := by
  rw [supplier z edge]
  exact renewsHere start 4
    ⟨by decide,fun s => (by decide : 4 ≠ (0 : Nat)) (Witness.only s),
      ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩ (.inr ⟨rfl,Nat.zero_le _⟩)

/-- Keep 3, its contribution to 4 and the two natures. There
is no history in this calendar with an endless exercise of it. -/
theorem finite :
    Path (Link assisted) 3 4 ∧ Link assisted 4 3 ∧
    (∀ k, ∃ v, profile 3 start = profile 3 v ∧ profile 4 start = profile 4 v ∧
      ∀ t, t ≤ k → assisted.present 3 v t ∧ assisted.present 4 v t) ∧
    (¬ ∃ v, ∀ t, assisted.present 3 v t) ∧ ¬ replacements assisted 3 start := by
  obtain ⟨u,path,edge,every,iff⟩ := III.p8 schedule together.1
    (together.2.withdrawal together.1 (.inl rfl)) present (fun z _ => renewsPair z) (fun v n k le _ => earlier v n k le)
  have eq := supplier u edge
  subst u
  have stop (v : W) : ¬ assisted.present 3 v (v.2+1) :=
    fun yes => Nat.not_succ_le_self _ (yes.resolve_left (by decide)).2
  exact ⟨path,edge,every,fun ⟨v,all⟩ => stop v (all _),fun ok => stop _ ((iff.mp ok) _).1⟩

/-- Keep every original link. Retain just the first and last
dates in each finite life. All links still transmit presence. -/
def interrupted : Scope frame Nat :=
  { assisted with present := fun x v n =>
      assisted.present x v n ∧ (n = 0 ∨ n = v.2) }

/-- With the very same indispensable pair, joint renewal can
reach every end date while no life covers even dates 0, 1, 2. -/
theorem gaps :
    DatedLaws interrupted ∧ Sustaining.supplied interrupted pair ∧
    Sustaining.indispensable interrupted pair 3 ∧ interrupted.present 3 start 0 ∧
    (∀ z, Link interrupted z 3 → interrupted.present z start 0 →
      renews interrupted profile 3 z start 0) ∧
    (∀ k, ∃ v, profile 3 start = profile 3 v ∧ profile 4 start = profile 4 v ∧
      interrupted.present 4 v 0 ∧ interrupted.present 4 v k) ∧
    ¬ ∃ v, ∀ t, t ≤ 2 → interrupted.present 3 v t := by
  have again : renews interrupted profile 3 4 start 0 := by
    intro _ n _ _ _ _ _
    exact ⟨(true,n+1),rfl,rfl,⟨.inr ⟨rfl,Nat.zero_le _⟩,.inl rfl⟩,
      .inr ⟨rfl,Nat.le_refl _⟩,.inr rfl⟩
  refine ⟨⟨?_,?_⟩,together.1,together.2,⟨present,.inl rfl⟩,?_,?_,?_⟩
  · exact fun _ _ _ _ impossible => False.elim impossible
  · exact fun y x via v n yes => ⟨schedule.transmits y x via v n yes.1,yes.2⟩
  · intro z edge _
    rw [supplier z edge]
    exact again
  · exact fun k => again.endpoints ⟨.inr ⟨rfl,Nat.zero_le _⟩,.inl rfl⟩ (Nat.zero_le k)
  · rintro ⟨v,life⟩
    have one := (life 1 (by decide)).2.resolve_left (by decide)
    have two := (life 2 (by decide)).2.resolve_left (by decide)
    exact (by decide : (1 : Nat) ≠ 2) (one.trans two.symm)

end Ethica.Proofs.III.LastingEffortTests
