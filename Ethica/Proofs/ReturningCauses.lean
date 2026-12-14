import Ethica.Proofs.Sustaining
import Ethica.Proofs.FullAccount

namespace Ethica.Proofs.III.ReturningCauses

open I II PartII Sustaining II.Referral II.FullAccount

variable {X A W : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y : X} {members : X → Prop}

theorem causal (path : Path (Link q) x y) : Path f.cause x y := by
  induction path with
  | edge link => exact .edge link.2.2.2
  | step link _ ih => exact .step link.2.2.2 ih

/-- The direct contribution and the path back make all indirect
predecessors coincide, including the participants themselves. -/
theorem samePast (give : Link q x y) (back : Path (Link q) y x) :
    formal f y = formal f x := by
  funext z
  exact propext ⟨fun path => joinPath path (causal back),
    fun path => joinPath path (.edge give.2.2.2)⟩

/-- A global principle individuating objects by their predecessors
precludes the III.6 organization even before considering an attack. -/
theorem obstruction (supply : supplied q members)
    (lossOfSupply : Sustaining.withdrawal q members x) :
    ¬ DistinctPasts f ∧ ¬ FullAccount.isolates f (fun _ => False) x := by
  obtain ⟨y,give,back⟩ := contributesOfWithdrawal supply lossOfSupply
  have same := samePast give back
  exact ⟨fun distinct => give.1 (distinct x y fun z => (congrFun same.symm z).to_iff),
    fun unique => give.1 ((emptyPanel x).mp unique y same).symm⟩

/-- II.32 still applies. Even coverage and minimality allow the
partner's own idea to pass as an account of the subject. Tests
that retain only indirect effects would fail for the same reason. -/
theorem ambiguous (h : Ground f) (i : Ideas f)
    (analysis : FiniteAnalysis f (fun _ => True)) (give : Link q x y)
    (back : Path (Link q) y x) :
    Agreement i (i.idea y) x ∧ About i (i.idea y) x ∧ i.object (i.idea y) ≠ x ∧
    ∀ e, Path f.cause x e ↔ Path f.cause y e := by
  obtain ⟨_,_,all⟩ := II.p32 h i analysis
  have eq : Agreement i (i.idea y) x :=
    (all (i.idea y)).2.1.trans (by rw [i.faithful]; exact samePast give back)
  exact ⟨eq,((all (i.idea y)).2.2 _).mpr eq,by rw [i.faithful]; exact Ne.symm give.1,
    fun _ => ⟨joinPath (causal back),joinPath (.edge give.2.2.2)⟩⟩

/-- Under transitivity even direct effects cannot make the
distinction. Recovering the name needs a finer account of action. -/
theorem transitive (closure : ∀ a b c, f.cause a b → f.cause b c → f.cause a c)
    (give : Link q x y) (back : Path (Link q) y x)
    {panel : X → Prop} (hit : FullAccount.produces f panel x) :
    ¬ FullAccount.isolates f panel x := by
  have direct {a b : X} (path : Path f.cause a b) : f.cause a b := by
    induction path with
    | edge edge => exact edge
    | step edge _ ih => exact closure _ _ _ edge ih
  exact fun unique => give.1 (unique y (samePast give back)
    (fun e mem => closure _ _ _ (direct (causal back)) (hit e mem))).symm

end Ethica.Proofs.III.ReturningCauses
