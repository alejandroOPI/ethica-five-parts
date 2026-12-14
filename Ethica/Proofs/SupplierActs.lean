import Ethica.Proofs.Sustaining
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.III.Sustaining

open I

variable {X A W : Type} {f : Frame X A W} {q : Scope f Nat} {members : X → Prop} {x y : X}

/-- Give each member one channel. A permitted input is precisely
an internal supply link. No propagation rule has been chosen. -/
def internal (q : Scope f Nat) (members : X → Prop) (a b : X × Unit) :=
  members a.1 ∧ members b.1 ∧ Link q a.1 b.1

/-- A group avoiding x and retaining y yields an indefinite
regress from y outside x. The range of any such regress works
as a group, with repetitions allowed. -/
theorem requiredIff :
    CommonSubject.required q members y x ↔
      I.Covers (internal q members) (fun i => i.1 = x) y := by
  constructor
  · intro need c start chain
    let range := fun a => ∃ n, (c n).1 = a
    have sub : ∀ a, range a → members a := by
      rintro _ ⟨n,rfl⟩
      exact (chain n).2.1
    have supply : supplied q range := by
      rintro _ ⟨n,rfl⟩
      exact ⟨_,⟨n+1,rfl⟩,(chain n).2.2⟩
    exact need range sub supply ⟨0,start⟩
  · intro hit group sub supply here
    let next (a : {z // group z}) : {z // group z} :=
      ⟨Classical.choose (supply a a.property),(Classical.choose_spec (supply a a.property)).1⟩
    let c : Nat → {z // group z} := Nat.rec ⟨y,here⟩ (fun _ => next)
    obtain ⟨n,eq⟩ := hit (fun n => ((c n).val,())) rfl
      (fun n => ⟨sub _ (c (n+1)).property,sub _ (c n).property,
        (Classical.choose_spec (supply _ (c n).property)).2⟩)
    exact (show (c n).val = x from eq) ▸ (c n).property

/-- An operational test across all laws, not a forecast from
one lucky correlation. The graph and the member read are fixed. -/
def fixes (p : Production f) (q : Scope f Nat) (members : X → Prop) (x y : X) :=
  ∀ {S B D : Type} (t : History f S B) (m : Mechanism f B Unit D),
    m.uses = internal q members → Operation p t m →
    ∀ w v, I.record t m (fun i => i.1 = x) w = I.record t m (fun i => i.1 = x) v →
      ∀ a b, t.acts w y a → t.acts v y b → a = b

theorem withdrawalByActs (h : Ground f) (p : Production f) :
    withdrawal q members x ↔ ∃ u, members u ∧ Link q u x ∧ fixes p q members x u := by
  have cost (u : X) : CommonSubject.required q members u x ↔ fixes p q members x u :=
    requiredIff.trans (coverageIff h p (internal q members)
      (fun _ _ link => link.2.2.2.2.2) (fun i => i.1 = x) u)
  exact withdrawalIff.trans ⟨fun ⟨u,mem,link,need⟩ => ⟨u,mem,link,(cost u).mp need⟩,
    fun ⟨u,mem,link,fixed⟩ => ⟨u,mem,link,(cost u).mpr fixed⟩⟩

end Ethica.Proofs.III.Sustaining
