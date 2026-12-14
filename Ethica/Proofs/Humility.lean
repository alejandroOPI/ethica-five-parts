import Ethica.Proofs.ActiveLimit
import Ethica.Proofs.FeltIncapacity
import Ethica.Proofs.ReasonEnd

namespace Ethica.Proofs.IV

open I II III III.KindsOfAffect III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.OriginOfAction III.ActiveJoy III.FeltIncapacity II.ConsequentIdeas

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {s t : Nat} {e : X}

namespace Humility

/-- A true negative judgment can itself be perfectly clear
while the causal account of that answer remains incomplete. -/
theorem source (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e) (ways : ActiveLimit.alternatives c t e) :
    inability c t e ∧ passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧
    ¬ active c t e ∧ clear (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧
    ¬ OwnLaws.byNature c.t c.m (view (d.during t)) (d.date t) (i.idea o.subject) (c.wire e) := by
  obtain ⟨call,passive,off⟩ := ActiveLimit.declined c first last loss ways
  rw [parallelChange c.ground c.need first.power last.power] at loss
  exact ⟨(inabilityIff c last loss.1.1).mpr loss.2,passive,off,ActiveLimit.settled c call,
    fun own => off ((OwnLaws.iffAction c.ground c.op (d.during t) _ (fun _ => Iff.rfl) _ _).mp own)⟩

open III.SustainingPower III.ActualEssence

abbrev power := striving c.q c.t c.m c.out (i.idea o.subject)

/-- In the sense of III.7 the missing affirmative answer is not
an absence of all striving. The same route carries a different
contribution by the unique present act. -/
theorem measured (seen : inability c t e) :
    let x := i.idea o.subject
    ∃ act, c.t.acts (d.date t) x act ∧ (∀ b, c.t.acts (d.date t) x b → b = act) ∧
      power c (d.date t) = marks c.m c.out (feeds c.q x) x act ∧
      power c (d.date t) (c.partner e) (c.wire e) (false = true) ∧
      ¬ value c.t c.m x (c.wire e) (d.date t) := by
  obtain ⟨exercise,answer⟩ := seen.1 _ rfl
  obtain ⟨_,a,act,only,same,_⟩ := III.p7 c.ground c.op c.law.dates
    c.law.supply (c.law.needed.withdrawal c.law.supply c.law.own) c.out (fun y via => c.law.register y via.1) exercise.1.1
  refine ⟨a,act,only,same,answer,?_⟩
  obtain ⟨_,rfl,_,_,out⟩ := answer
  exact fun yes => Bool.false_ne_true (((readIff c.ground c.op _ _ _ _).mp out).mp yes)

/-- If a description is understood, failure to settle a used
input also excludes derivation of the answer from that description.
Test the entire power of III.7 separately from a single answer. -/
theorem reason {B : Type} (off : ¬ active c t e) (facts : W → B)
    (clearFacts : II.Profiles.Settled (view (d.during t)) facts (d.date t)) :
    ¬ OwnLaws.byNature c.t c.m facts (d.date t) (i.idea o.subject) (c.wire e) ∧
    ¬ GuidedLife.guides facts c.t c.m (i.idea o.subject) (c.wire e) (d.date t) := by
  have no : ¬ OwnLaws.byNature c.t c.m facts (d.date t) (i.idea o.subject) (c.wire e) :=
    fun own => off (OwnLaws.toAction c.ground c.op clearFacts own)
  exact ⟨no,fun guided => no ((OwnLaws.criterion c.ground c.op).mpr
    ((GuidedLife.inputsIff c.ground c.op).mp guided))⟩

/-- IV.26. Understanding an external contributor may be an
exercise of reason. A benefit witnessed by that comparison must
occur on a different test from the one registering incapacity. -/
theorem distinct {B T : Type} (seen : inability c t e)
    {facts : W → B} {self : W → T} {keys : c.K → Prop}
    {verdict : Prop → (c.K → Prop) → Prop} {end₁ end₂ : Prop} {z : X}
    (known : Reason (d.during t) facts)
    (tests : ReasonEnd.Panel (d.during t) c.q c.t c.m c.out self facts keys)
    (more : ReasonEnd.monotone keys verdict)
    (yes : verdict end₁ (fun k => value c.t c.m (i.idea o.subject) k (d.date t)))
    (no : ¬ verdict end₂ (ReasonEnd.without c.t c.m (i.idea o.subject) (d.date t) z))
    (same : verdict end₂ (fun k => value c.t c.m (i.idea o.subject) k (d.date t))) :
    ∃ k, k ≠ c.wire e ∧ keys k ∧ Reason (d.during t) (account c.t c.m (i.idea o.subject) k) ∧
      SelfPreservation.effort c.q c.t c.m c.out (i.idea o.subject) (d.date t) k ∧
      f.cause z (i.idea o.subject) := by
  have here := (seen.1 _ rfl).1.1.1
  obtain ⟨k,key,on,_,clarity,effort,link,_⟩ :=
    (IV.p26 (o := d.during t) c.ground c.op c.law here known tests more yes no (fun _ => same)).2
  obtain ⟨_,_,_,_,_,negative⟩ := measured c seen
  exact ⟨k,fun eq => negative (eq ▸ on),key,clarity,effort,link⟩

end Humility
open Humility III.SustainingPower III.PursuingImages

/-- IV.53 under III.55's interpretation of the restraint. III.59's
indistinguishable failed configurations concern the very exercise
that ceases. No condition on the size of the rational stock is
required. The criterion for the whole power is stated separately. -/
theorem humblePassion {M : Type} {tests : X → M → Prop} {key : M} {z : X} {k : Nat}
    (first : c.Trial s) (last : c.Trial t) (check : panel e)
    (aim : pursuit d c.q c.t c.m c.out tests z s)
    (marked : tests z key) (link : engaged c tests key s e)
    (seen : inability c t e) (finite : Capacity (body d r panel t) k)
    (noNew : ∀ y, body d r panel t y → body d r panel s y)
    (ways : ActiveLimit.alternatives c t e) :
    let x := i.idea o.subject
    moreWays (mind d r panel t) (mind d r panel s) ∧
    replies c s (c.partner e) (c.wire e) True ∧
    ¬ replies c t (c.partner e) (c.wire e) True ∧
    power c (d.date t) (c.partner e) (c.wire e) (false = true) ∧
    clear (d.during t) c.t c.m x (c.wire e) ∧
    passion (d.during t) c.t c.m x (c.wire e) ∧
    ¬ OwnLaws.byNature c.t c.m (view (d.during t)) (d.date t) x (c.wire e) ∧
    ¬ Reason (d.during t) (account c.t c.m x (c.wire e)) ∧
    (∀ {B : Type} (facts : W → B), Reason (d.during t) facts →
      ¬ GuidedLife.guides facts c.t c.m x (c.wire e) (d.date t)) ∧
    (II.Profiles.Settled (view (d.during t)) (power c) (d.date t) →
      ¬ OwnLaws.byNature c.t c.m (power c) (d.date t) x (c.wire e)) := by
  obtain ⟨_,yes,no,lost,sad⟩ := III.p55 c first last check aim marked link seen finite noNew
  obtain ⟨_,passive,off,visible,notOwn⟩ := source c first last (e := e) lost ways
  obtain ⟨_,_,_,_,actual,_⟩ := measured c seen
  exact ⟨sad,yes,no,actual,visible,passive,notOwn,fun proof => off proof.settled,
    fun facts proof => (reason c off facts proof.settled).2,
    fun understood => (reason c off _ understood).1⟩

end Ethica.Proofs.IV
