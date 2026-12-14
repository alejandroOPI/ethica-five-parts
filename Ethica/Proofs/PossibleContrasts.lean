import Ethica.Proofs.VariablePassionsTests

namespace Ethica.Proofs.IV

open I II III PartII PartIII BodilyDispositions FellowFeeling DifferentResponses
open VariablePassions

/-- IV.33, joint realizability. One registered history exhibits both contrasts
under the same causal account and constitution. Each actual reply passes the
bodily passivity test. The conditional derivation for arbitrary data is IV.p33. -/
theorem possibleContrasts33 :
    ∃ (X A W V : Type) (f : Frame X A W) (i : Ideas f)
      (r : CausalAccount f) (p : Constitution Bool) (site : p.body.a.Entity)
      (o v : Observer i V) (d : Trials o Nat) (other : Trials v Nat)
      (x z e a : X),
      Ground f ∧ Interference p site ∧
      d.Registered r o.subject ∧ other.Registered r v.subject ∧
      o.subject ≠ v.subject ∧ d.event = other.event ∧ d.date 0 = other.date 0 ∧
      contact d.event r d.date 0 o.subject x e ∧
      contact other.event r other.date 0 v.subject x a ∧
      witnessed d r z x 0 e ∧ witnessed other r z x 0 a ∧
      (reply p d r z x 0 e).hate x () ∧ passive p r o.subject z x e (d.date 0) ∧
      (reply p other r z x 0 a).love x () ∧ passive p r v.subject z x a (other.date 0) ∧
      initial p r z e (d.date 0) ≠ initial p r z a (other.date 0) ∧
      ∃ t b, 0 < t ∧ d.date 0 ≠ d.date t ∧
        contact d.event r d.date t o.subject x b ∧ witnessed d r z x t b ∧
        (reply p d r z x t b).love x () ∧ passive p r o.subject z x b (d.date t) ∧
        initial p r z e (d.date 0) ≠ initial p r z b (d.date t) := by
  open III.DifferentResponsesTests VariablePassionsTests in
    have left := (hitIff 0 3 1 6 (by decide)).mpr
      (firstHit 0 6 ((ImageTrials.eventIff _ _).mpr rfl))
    have right := (hitIff 0 2 1 4 (by decide)).mpr (secondHit 0 4 rfl)
    obtain ⟨hate,pass₁,love,pass₂,diff,t,b,after,hit,later,pass₃,changed⟩ := twoContrasts
    refine ⟨_,_,_,_,DispositionTests.frame,DispositionTests.ideas,switched,book true,
      (2 : Nat),ImageTrials.observer,listener,first,second,1,10,6,4,
      DispositionTests.ground,opposed,
      transfer (s := first) rfl (fun _ => rfl) one,
      transfer (s := second) rfl (fun _ => rfl) two,
      by decide,rfl,rfl,left,right,checks _ _ left,listenerCheck,
      hate,pass₁,love,pass₂,diff,t,b,after,?_,hit,checks _ _ hit,later,pass₃,changed⟩
    cases t with
    | zero => exact (Nat.lt_irrefl 0 after).elim
    | succ _ => exact fun eq => Bool.false_ne_true (congrArg Prod.fst (Option.some.inj eq))

end Ethica.Proofs.IV
