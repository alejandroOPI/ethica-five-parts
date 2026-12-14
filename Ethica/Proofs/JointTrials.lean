import Ethica.Proofs.PassiveAgreement

namespace Ethica.Proofs.IV.JointTrials

open I II III III.ActualEssence III.OriginOfAction III.AwareEffort PassiveAgreement

variable {W U S : Type} {r : W → U → Prop} {w v : W}

/-- A trial admits some pairs of histories. Two left histories
can be compared if they admit a common history on the right. -/
inductive Reach (r : W → U → Prop) (w : W) : W → Prop where
  | start : Reach r w w
  | step {u v : W} {z : U} : Reach r w u → r u z → r v z → Reach r w v

def matchOn (r : W → U → Prop) (a : W → S) (b : U → S) :=
  ∀ v z, r v z → a v = b z

theorem invariant {a : W → S} {b : U → S} (same : matchOn r a b)
    (path : Reach r w v) : a w = a v := by
  induction path with
  | start => rfl
  | step _ left right ih => exact ih.trans ((same _ _ left).trans (same _ _ right).symm)

/-- The class of a history is itself a possible yes-or-no question.
The partner can recognize that class on every feasible pair. -/
theorem question (r : W → U → Prop) (w : W) :
    matchOn r (Reach r w) (fun z => ∃ u, Reach r w u ∧ r u z) := by
  intro v z joint
  exact propext ⟨fun path => ⟨v,path,joint⟩,fun ⟨_,path,edge⟩ => .step path edge joint⟩

/-- Necessary as well as sufficient for the inference for arbitrary
questions. The relation may already restrict both views. -/
theorem exactTest (r : W → U → Prop) (w : W) (keep : W → Prop) :
    (∀ v, keep v → Reach r w v) ↔
      ∀ (a : W → Prop) (b : U → Prop), matchOn r a b → ∀ v, keep v → a w = a v := by
  constructor
  · exact fun cover _ _ same v kept => invariant same (cover v kept)
  intro fixed v kept
  exact Eq.mp (fixed _ _ (question r w) v kept) Reach.start

variable {X A O Act L : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L Prop}
  {x : X} {k : L} {q : Scope f Nat} {out : Output X L Prop}

/-- Locate the obstruction at an actual supplier of the passive
response, even if both powers coincide on every joint trial. -/
theorem separation (h : Ground f) (op : Operation p t m)
    (back : channels q m out x k) (loss : passion o t m x k)
    {b : U → {j // m.uses j (x,k)} → Prop}
    (same : matchOn r (supports q t m out x k) b) :
    ∃ z l, m.uses (z,l) (x,k) ∧ f.cause z x ∧ ¬ clear o t m z l ∧
      ∃ v, view o o.now = view o v ∧ ¬ Reach r o.now v ∧
        (SelfPreservation.effort q t m out z o.now l ↔
          ¬ SelfPreservation.effort q t m out z v l) := by
  obtain ⟨z,l,used,cause,unclear,v,held,flip⟩ := missing h op back loss
  refine ⟨z,l,used,cause,unclear,v,held,?_,flip⟩
  intro path
  have eq := (congrFun (invariant same path) ⟨(z,l),used⟩).to_iff
  have no := fun yes => flip.mp yes (eq.mp yes)
  exact no (flip.mpr (fun yes => no (eq.mpr yes)))

theorem rulesOut (h : Ground f) (op : Operation p t m)
    (back : channels q m out x k) (loss : passion o t m x k)
    (cover : ∀ v, view o o.now = view o v → Reach r o.now v)
    (b : U → {j // m.uses j (x,k)} → Prop) :
    ¬ matchOn r (supports q t m out x k) b := by
  intro agree
  obtain ⟨_,_,_,_,_,v,held,gap,_⟩ := separation h op back loss agree
  exact gap (cover v held)

end Ethica.Proofs.IV.JointTrials
