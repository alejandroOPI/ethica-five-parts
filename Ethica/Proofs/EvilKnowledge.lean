import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.WithdrawalCauses
import Ethica.Proofs.MissingPremises
import Ethica.Proofs.WithdrawalCausesTests

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.HelpfulImage III.KindsOfAffect III.OriginOfAction III.EssentialInputs
open III.Withdrawal ConsciousValue

section
variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {s t : Nat} {e x : X}

namespace EvilKnowledge

/-- Use the same two ways of failing as in III.59. -/
abbrev separateFaults (s t : Nat) (e : X) := independentFailures c s t e

/-- Any sufficient list of premises for the law, including the
least list when it exists. Reflection must recover their answers. -/
def premises (links : X × c.K → X × c.K → Prop) (e : X) (w : W)
    (key : {a // links a (i.idea o.subject,c.wire e)}) :=
  value c.t c.m key.val.1 key.val.2 w

def adequate (links : X × c.K → X × c.K → Prop) (t : Nat) (e : X) :=
  Profiles.Settled (c.view.atLevel 1) (premises c links e) (d.date t)

/-- II.29's information step for these inputs. No number of
re-expressions adds a missing answer. -/
theorem reflection (links : X × c.K → X × c.K → Prop) (n t : Nat) (e : X) :
    Profiles.Settled (c.view.atLevel n) (premises c links e) (d.date t) ↔
      ∀ u j, links (u,j) (i.idea o.subject,c.wire e) →
        clear (d.during t) c.t c.m u j := by
  constructor
  · intro know u j used v eq
    exact congrFun (know v ((c.view.same n _ _).mpr eq)) ⟨(u,j),used⟩
  intro all v eq
  exact funext fun a => all _ _ a.property v ((c.view.same n _ _).mp eq)

theorem adequateIff (t : Nat) (e : X) :
    adequate c c.m.uses t e ↔ ActiveJoy.active c t e :=
  (reflection c _ 1 t e).trans (ActiveJoy.activeIff c t e).symm

/-- A sufficient sublist must distinguish the successful trial from
the other failure. The distinguishing input therefore has *not*
changed here. Knowing all the changed inputs would not suffice. -/
theorem missed (first : c.Trial s) (last : c.Trial t)
    (lost : new (body d r panel t) (body d r panel s) e)
    (fork : separateFaults c s t e)
    {links : X × c.K → X × c.K → Prop}
    (sub : ∀ a b, links a b → c.m.uses a b) (law : supports c.m links) :
    ∃ u j, links (u,j) (i.idea o.subject,c.wire e) ∧
      value c.t c.m u j (d.date s) = value c.t c.m u j (d.date t) ∧
      ¬ clear (d.during t) c.t c.m u j := by
  have loss : thoughts d r panel s t false e := by
    rw [parallelChange c.ground c.need first.power last.power]
    exact lost
  exact retainedInput c first last loss fork sub law

def exposed (s t : Nat) :=
  ∀ e, body d r panel s e → broken d r s t e → separateFaults c s t e

end EvilKnowledge

open EvilKnowledge

/-- IV.64. Dates s and t are the stronger and weaker endpoint,
respectively. Certainty about the loss coexists with passion at
the very exercise whose negative answer the subject knows. -/
theorem evil64 (first : c.Trial s) (last : c.Trial t)
    (fixed : control (atTime d t) (atTime d s) r panel x) (outside : o.subject ≠ x)
    (tests : exposed c s t) (evil : certain c t s) :
    moreWays (mind d r panel t) (mind d r panel s) ∧
    ∃ e, thoughts d r panel s t false e ∧ c.calls s t false e ∧
      replay d r panel s t e ∧ broken d r s t e ∧
      clear (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧
      passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧
      ¬ adequate c c.m.uses t e ∧
      ∀ links, (∀ a b, links a b → c.m.uses a b) → supports c.m links →
        ∀ n, ¬ Profiles.Settled (c.view.atLevel n) (premises c links e) (d.date t) := by
  have drop : moreWays (mind d r panel t) (mind d r panel s) := by
    simpa only [body,mind,moreWays,thresholds c.ground c.need last.power,
      thresholds c.ground c.need first.power] using (comparison c last first).mp evil
  obtain ⟨e,gone⟩ := c.steps (b := false) first last drop
  have lost : new (body d r panel t) (body d r panel s) e := gone
  have pain : thoughts d r panel s t false e :=
    (helped c.ground c.need last.power first.power fixed lost).1
  have call : c.calls s t false e := (c.callsIff first last lost.1.1).mpr gone
  have keep := (replayIff c.need lost.1).mpr (controlled outside fixed e lost.1)
  have cut := interruption c first last pain keep
  have gap := tests e lost.1 cut
  obtain ⟨u,j,edge,_,hidden⟩ := missed c first last lost gap (fun _ _ h => h) (declared c.m)
  have pass := (III.origins c.ground c.op (d.during t) _ _).2.mpr ⟨u,j,edge,hidden⟩
  refine ⟨drop,e,pain,call,keep,cut,ActiveLimit.settled c call,pass,
    fun know => hidden ((reflection c _ 1 t e).mp know u j edge),?_⟩
  intro links sub law n know
  obtain ⟨a,k,uses,_,no⟩ := missed c first last lost gap sub law
  exact no ((reflection c links n t e).mp know a k uses)

namespace EvilKnowledge

/-- The full account of this answer has exactly the same test. -/
theorem accountIff (n t : Nat) (e : X) :
    Profiles.Settled (c.view.atLevel n)
      (OriginOfAction.account c.t c.m (i.idea o.subject) (c.wire e)) (d.date t) ↔
      adequate c c.m.uses t e := by
  rw [adequateIff]
  exact ⟨fun known v eq => known v ((c.view.same n _ _).mpr eq),
    fun act v eq => act v ((c.view.same n _ _).mp eq)⟩

/-- II.29 on these premises. Any proposed interpretation gets at least
one answer wrong somewhere in the actual information state. -/
theorem fallible (first : c.Trial s) (last : c.Trial t)
    (fixed : control (atTime d t) (atTime d s) r panel x) (outside : o.subject ≠ x)
    (tests : exposed c s t) (evil : certain c t s) :
    ∃ e, c.calls s t false e ∧ ∀ n,
      ∀ decode : (X → Prop) → {a // c.m.uses a (i.idea o.subject,c.wire e)} → Prop,
      ∃ v k, c.view.atLevel n (d.date t) = c.view.atLevel n v ∧
        decode (c.view.atLevel n v) k ≠ premises c c.m.uses e v k := by
  obtain ⟨_,e,_,call,_,_,_,_,_,all⟩ := evil64 c first last fixed outside tests evil
  exact ⟨e,call,fun n => Profiles.disagreement (all _ (fun _ _ h => h) (declared c.m) n)⟩

/-- IV.64C needs clarity only at the inputs to restorative calls. -/
theorem onlyAdequate (first : c.Trial s) (last : c.Trial t)
    (fixed : control (atTime d t) (atTime d s) r panel x) (outside : o.subject ≠ x)
    (tests : exposed c s t)
    (all : ∀ e, c.calls s t false e → adequate c c.m.uses t e) :
    ¬ certain c t s := by
  intro evil
  obtain ⟨_,e,_,call,_,_,_,_,no,_⟩ := evil64 c first last fixed outside tests evil
  exact no (all e call)

end EvilKnowledge

end

namespace EvilKnowledgeTests

open EvilKnowledge III.ActiveLimitTests III.ActiveLimitTests.Detail
open III.HelpfulImageTests (Scene World ground)
open III.SupportForImagesTests (other)

theorem interrupted :
    control (atTime d 1) (atTime d 0) account panel 4 :=
  WithdrawalTests.external

theorem evil : certain circuit 1 0 := by
  apply (comparison circuit (good 1) (good 0)).mpr
  simpa only [body,mind,moreWays,thresholds ground need (power 1),
    thresholds ground need (power 0)] using less

theorem faults : exposed circuit 0 1 := by
  intro e was _
  have eq := ((liveIff 0 e).mp was).1
  exact eq.symm ▸ WithdrawalCausesTests.faults

theorem minimal : supports rule (sensitive rule) :=
  sufficient WithdrawalCausesTests.finiteFilter

theorem hidden :
    certain circuit 1 0 ∧ clear (d.during 1) history rule 11 true ∧
    passion (d.during 1) history rule 11 true ∧
    ¬ adequate circuit (sensitive rule) 1 6 ∧
    ∀ n, ¬ Profiles.Settled (display.atLevel n)
      (OriginOfAction.account history rule 11 true) (d.date 1) := by
  obtain ⟨_,e,pain,_,_,_,known,pass,no,all⟩ :=
    evil64 circuit (good 0) (good 1) interrupted (by decide) faults evil
  rw [parallelChange ground need (power 0) (power 1)] at pain
  have eq := ((liveIff 0 e).mp pain.1).1
  subst e
  exact ⟨evil,known,pass,all _ (fun _ _ h => necessary h) minimal 1,
    fun n know => no ((EvilKnowledge.accountIff circuit n 1 6).mp know)⟩

/-- Same dates, rules, outside interruption, and conscious verdict.
Revealing which failure occurred makes even the full account clear. -/
theorem withoutFaults :
    certain precise 1 0 ∧ precise.calls 0 1 false 6 ∧
    replay full account panel 0 1 6 ∧ broken full account 0 1 6 ∧
    (∀ e, adequate precise precise.m.uses 1 e) ∧ ¬ exposed precise 0 1 := by
  have harm : certain precise 1 0 := (comparison precise (ok 1) (ok 0)).mpr
    ((comparison circuit (good 1) (good 0)).mp evil)
  have all (e) : adequate precise precise.m.uses 1 e :=
    (adequateIff precise 1 e).mpr (ActiveJoy.exactView precise 1 e (fun _ eq => eq))
  obtain ⟨_,_,kept,cut,_⟩ := WithdrawalTests.twoQuestions
  exact ⟨harm,paired.2.2.2.1,kept,cut,all,fun tests =>
    onlyAdequate precise (ok 0) (ok 1) WithdrawalTests.external (by decide) tests
      (fun e _ => all e) harm⟩

end EvilKnowledgeTests
end Ethica.Proofs.IV
