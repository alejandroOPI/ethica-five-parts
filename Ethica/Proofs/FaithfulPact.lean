import Ethica.Proofs.MutualReason
import Ethica.Proofs.GuidedLife

namespace Ethica.Proofs.IV

open I II III III.Sustaining III.OriginOfAction III.AwareEffort III.ActualEssence
open II.ConsequentIdeas MutualReason GuidedLife OwnLaws AgreeingPower

variable {X A W O F U K N : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {x y : X} {teams : (X → Prop) → Prop}
  {t : History f W U} {m : Mechanism f U K Prop} {p : Production f}

namespace FaithfulPact

/-- A compact can still function for x if some internally
supplied remainder includes x and intends to honor its terms.
Fidelity concerns intention at agreement, before performance. -/
def available (q : Scope f Nat) (teams : (X → Prop) → Prop) (x : X)
    (keep : X → Prop) (g : X → Prop) :=
  teams g ∧ g x ∧ ∃ h : X → Prop, (∀ a, h a → g a ∧ keep a) ∧ h x ∧ supplied q h

theorem availableIff (good : organized q teams) (keep : X → Prop) (x : X) (g : X → Prop) :
    available q teams x keep g ↔ teams g ∧ g x ∧ ∀ a, g a → keep a := by
  constructor
  · rintro ⟨ok,here,h,sub,on,supply⟩
    obtain ⟨works,key⟩ := good _ ok
    have test := (comparison works here).mpr (fun u incl live ready z member =>
      key z member u incl ⟨_,live⟩ ready)
    refine ⟨ok,here,fun a member => Classical.byContradiction fun no =>
      (test a).mp member ⟨h,fun z yes => ⟨(sub z yes).1,?_⟩,on,supply⟩⟩
    exact fun eq => no (eq ▸ (sub z yes).2)
  rintro ⟨ok,on,all⟩
  exact ⟨ok,on,g,fun a yes => ⟨yes,all a yes⟩,on,(good g ok).1⟩

/-- A life-saving deviation requires a particular willing
counterparty. No such opportunity is built into a bare breach. -/
def survives (danger : Prop) (rescue : X → Prop) (x : X) (keep : X → Prop) :=
  ¬ danger ∨ (¬ keep x ∧ ∃ a, rescue a ∧ keep a)

/-- Immediate survival comes first. Only a tie is settled by
strict inclusion of the remaining opportunities for cooperation. -/
def prefer (q : Scope f Nat) (teams : (X → Prop) → Prop) (x : X)
    (danger : Prop) (rescue old next : X → Prop) :=
  (survives danger rescue x next ∧ ¬ survives danger rescue x old) ∨
    ((survives danger rescue x old ↔ survives danger rescue x next) ∧
      more (available q teams x old) (available q teams x next))

/-- The exact exception in the scholium for this ordering. If
performance by all is a feasible comparator, only a rescue can
protect a breach from defeat by that comparator. -/
theorem exceptionIff (good : organized q teams) (offered : ∃ g, teams g ∧ g x)
    (danger : Prop) (rescue keep : X → Prop) (breaks : ¬ keep x) :
    (¬ prefer q teams x danger rescue keep (fun _ => True)) ↔
      danger ∧ ∃ a, rescue a ∧ keep a := by
  have more : more (available q teams x keep) (available q teams x (fun _ => True)) := by
    obtain ⟨g,ok,here⟩ := offered
    refine ⟨fun h live => (availableIff good _ _ _).mpr ⟨live.1,live.2.1,fun _ _ => trivial⟩,
      g,(availableIff good _ _ _).mpr ⟨ok,here,fun _ _ => trivial⟩,
      fun yes => breaks (((availableIff good _ _ _).mp yes).2.2 x here)⟩
  simp only [prefer,survives,more,breaks]
  classical
  by_cases risk : danger <;> simp [risk]

/-- Apply one agent's decision rule at each participant's
circumstances. A public promise names the response agreed upon. -/
def intends (t : History f W U) (m : Mechanism f U K Prop) (x : X) (k : K)
    (context : X → W) (word : Prop) (a : X) :=
  value t m x k (context a) = word

theorem sameAdvice {facts : W → F} {k : K} (one : uniform facts t m x k)
    (context : X → W) (word : Prop) {a b : X}
    (same : facts (context a) = facts (context b)) :
    intends t m x k context word a ↔ intends t m x k context word b := by
  obtain ⟨explain,all⟩ := one
  have eq := congrArg Prod.fst ((all _).symm.trans ((congrArg explain same).trans (all _)))
  exact iff_of_eq (congrArg (· = word) eq)

end FaithfulPact

open FaithfulPact

/-- IV.72. Only those whose trust can enable this rescue
need to be similarly situated. Neither the availability of
universal fidelity nor the ranking of outcomes follows from
the rational origin of a particular exercise alone. -/
theorem faithfulPact {nature : X → W → N} {world : PartIII.World X}
    {out : Output X K Prop} {members : X → Prop} {k : K}
    (h : Ground f) (op : Operation p t m) (o : Observer i O)
    (facts : W → F) (reason : Reason o facts)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0)
    (via : route q out (i.idea o.subject) y k)
    (guide : guides facts t m (i.idea o.subject) k o.now)
    (good : organized q teams) (offered : ∃ g, teams g ∧ g (i.idea o.subject))
    (context : X → W) (now : context (i.idea o.subject) = o.now)
    (word danger : Prop) (rescue : X → Prop)
    (equal : ∀ a, rescue a → facts o.now = facts (context a))
    (advice : ¬ prefer q teams (i.idea o.subject) danger rescue
      (intends t m (i.idea o.subject) k context word) (fun _ => True)) :
    let z := i.idea o.subject
    let keep := intends t m z k context word
    action o t m z k ∧ (word → SelfPreservation.effort q t m out z o.now k) ∧
    striving q t m out z o.now y k word ∧
    keep z ∧ (∀ a, rescue a → keep a) ∧ value t m z k o.now = word := by
  intro z keep
  have coverage : covers t m (view o) facts o.now z k :=
    fun v eq => ⟨_,rfl,(accountIff h op).mp ((inputsIff h op).mp guide v eq)⟩
  have linked (a) (can : rescue a) : keep z ↔ keep a := by
    have eq := congrArg Prod.fst ((inputsIff h op).mp guide _ (equal a can))
    exact iff_of_eq (congrArg (· = word) ((congrArg (value t m z k) now).trans eq))
  have right : keep z := by
    apply Classical.byContradiction
    intro no
    obtain ⟨_,a,can,trust⟩ := (exceptionIff good offered danger rescue keep no).mp advice
    exact no ((linked a can).mpr trust)
  have agreement := (congrArg (value t m z k) now).symm.trans right
  have emit : striving q t m out z o.now y k word :=
    ⟨_,rfl,via.1,via.2 _,(readIff h op _ _ _ _).mpr agreement⟩
  refine ⟨understanding h op reason guide,?_,emit,right,fun a can => (linked a can).mp right,agreement⟩
  intro positive
  exact ((IV.p24 h op o (view o) facts reason law here via
    (agreement.trans (eq_true positive)) (sameCases (fun _ eq => eq)) coverage).2.1 guide).2.2.1

end Ethica.Proofs.IV
