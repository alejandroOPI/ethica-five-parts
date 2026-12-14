import Ethica.Proofs.DifferentResponsesTests

namespace Ethica.Proofs.III

open I II PartII PartIII BodilyDispositions FellowFeeling DifferentResponses

namespace DifferentResponses

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}

/-- The external body participates in the exercised rule. The recipient
perceives the affection and through it pictures this very body as present. -/
def registeredContact (d : Trials o Nat) (r : CausalAccount f) (x : X) (n : Nat) (e : X) :=
  contact d.event r d.date n o.subject x e ∧ f.holds (d.date n) x ∧
  (d.during n).sees (i.idea e) ∧ shownHere d n e x

private theorem registeredContactOf {d : Trials o Nat} {r : CausalAccount f}
    {x e : X} {n : Nat} (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date n o.subject x e) :
    registeredContact d r x n e :=
  ⟨hit,(BodilyDispositions.actual _ _ _ hit).2.1,
    d.represented h reg n e hit.1,(DifferentResponses.present h reg hit).2.2⟩

end DifferentResponses

open DispositionTests DifferentResponsesTests in
/-- III.51, read existentially. One history realizes both possibilities.
The initial hatred contrasted with another person's love is itself
reversed at a strictly later trial with a different date. -/
theorem possibleResponses51 :
    ∃ (X A W O : Type) (f : Frame X A W) (i : Ideas f) (r : CausalAccount f)
      (o v : Observer i O) (d : Trials o Nat) (other : Trials v Nat)
      (p : Constitution Bool) (x z e a : X),
    Ground f ∧ d.Registered r o.subject ∧ other.Registered r v.subject ∧
    Fits d.able 2 ∧ Fits other.able 2 ∧
    o.subject ≠ v.subject ∧ d.date = other.date ∧ d.event = other.event ∧
    d.date 0 = other.date 0 ∧ e ≠ a ∧
    registeredContact d r x 0 e ∧ registeredContact other r x 0 a ∧
    ((reply p d r z x 0 e).hate x () ∧ ¬ (reply p d r z x 0 e).love x ()) ∧
    ((reply p other r z x 0 a).love x () ∧ ¬ (reply p other r z x 0 a).hate x ()) ∧
    ∃ t b, 0 < t ∧ d.date 0 ≠ d.date t ∧ e ≠ b ∧ registeredContact d r x t b ∧
      (reply p d r z x t b).love x () ∧ ¬ (reply p d r z x t b).hate x () := by
  have left := firstHit 0 6 ((ImageTrials.eventIff _ _).mpr rfl)
  have right := secondHit 0 4 rfl
  obtain ⟨capacity,⟨distinct,same,different,hate,love⟩,t,b,later,fresh,hit,rev⟩ :=
    III.p51 opposed ground one two (by decide) rfl varied left right prepared.1 prepared.2
  have dates : first.date 0 ≠ first.date t := by
    cases t with
    | zero => exact (Nat.lt_irrefl 0 later).elim
    | succ n => exact ne_of_beq_false rfl
  exact ⟨Nat,Nat,Option Trial,Option Trial,frame,ideas,account,ImageTrials.observer,listener,
    first,second,book true,1,10,6,4,ground,one,two,capacity,(II.byRegisteredTrials second ground two also).1,
    distinct,rfl,rfl,same,different,registeredContactOf ground one left,
    registeredContactOf ground two right,⟨hate,fun h => Nat.lt_asymm hate.1 h.1⟩,
    ⟨love,fun h => Nat.lt_asymm love.1 h.1⟩,t,b,later,dates,fresh,
    registeredContactOf ground one hit,rev,fun h => Nat.lt_asymm rev.1 h.1⟩

end Ethica.Proofs.III
