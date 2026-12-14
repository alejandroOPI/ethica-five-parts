import Ethica.Proofs.SharingUnderstanding
import Ethica.Proofs.Understanding

namespace Ethica.Proofs.IV
open SharingUnderstanding RationalSources

namespace CommonDecree

variable {S B D J F P A : Type}

/-- A common decree regulates the means of conveying a verdict.
The same answer can be delivered in several ways. -/
structure Code (S A : Type) where
  legal : S → A → Prop
  answer : A → Prop

variable (law : Code S A) (view : S → B)

/-- A subject must choose a single permitted act from the available
information. An oracle choosing an act separately in each state would
give the subject powers that the evidence need not support. -/
def can (q : S → Prop) :=
  ∃ act : B → A, ∀ s, law.legal s (act (view s)) ∧ law.answer (act (view s)) = q s

def channels :=
  ∀ s (p : Prop), ∃ a, law.answer a = p ∧ ∀ t, view s = view t → law.legal t a

theorem active {q : S → Prop} (ok : can law view q) : exercises view q := by
  obtain ⟨act,h⟩ := ok
  apply (exerciseIff _ _).mpr
  apply (executable _ _).mpr
  intro s t same
  rw [← (h s).2,← (h t).2,same]

theorem usable (sample : S) (openings : channels law view) {q : S → Prop}
    (known : exercises view q) : can law view q := by
  classical
  have clear := (executable _ _).mp ((exerciseIff _ _).mp known)
  let rep (b : B) := if h : ∃ s, view s = b then Classical.choose h else sample
  have same (s) : view (rep (view s)) = view s := by
    have h : ∃ t, view t = view s := ⟨s,rfl⟩
    simp only [rep,dite_eq_left h]
    exact Classical.choose_spec h
  let options (b : B) := openings (rep b) (q (rep b))
  refine ⟨fun b => Classical.choose (options b),fun s => ?_⟩
  obtain ⟨answer,legal⟩ := Classical.choose_spec (options (view s))
  exact ⟨legal s (same s),answer.trans (clear _ _ (same s))⟩

variable (t : Lesson P J F Prop B D S) (who : P)

def retains :=
  ∀ q, exercises (t.prior who) q → can law (t.received who) q

theorem retention (sample : S) :
    retains law t who ↔ channels law (t.received who) := by
  constructor
  · intro keep s p
    have trivialTest : exercises (t.prior who) (fun _ => p) :=
      (exerciseIff _ _).mpr (.read (fun _ => p))
    obtain ⟨act,h⟩ := keep _ trivialTest
    refine ⟨act (t.received who s),(h s).2,fun u eq => ?_⟩
    rw [eq]
    exact (h u).1
  intro openLaw q prior
  apply usable law _ sample openLaw
  apply (exerciseIff _ _).mpr
  apply (executable _ _).mpr
  exact fun s u eq => (executable _ _).mp ((exerciseIff _ _).mp prior) s u
    (congrArg Prod.fst eq)

def freer := retains law t who ∧
  ∃ q, can law (t.received who) q ∧ ¬ exercises (t.prior who) q

/-- Strict gain needs both the legal channels and a distinction the
person could not make in solitude. No particular lesson is privileged. -/
theorem criterion (s : S) :
    freer law t who ↔ channels law (t.received who) ∧
      ∃ u v, t.prior who u = t.prior who v ∧ t.received who u ≠ t.received who v := by
  rw [freer,retention law t who s]
  apply and_congr_right
  intro routes
  constructor
  · rintro ⟨q,ok,missing⟩
    have clear := (executable _ _).mp ((exerciseIff _ _).mp (active law _ ok))
    apply Classical.byContradiction
    intro no
    apply missing
    exact (exerciseIff _ _).mpr ((executable _ _).mpr fun u v eq =>
      clear u v (Classical.byContradiction fun diff => no ⟨u,v,eq,diff⟩))
  rintro ⟨u,v,eq,ne⟩
  have read : exercises (t.received who) (fun x => t.received who u = t.received who x) :=
    (exerciseIff _ _).mpr (.read (fun packet => t.received who u = packet))
  refine ⟨_,usable _ _ s routes read,fun old => ne ?_⟩
  exact Eq.mp ((executable _ _).mp ((exerciseIff _ _).mp old) u v eq) rfl

end CommonDecree
open CommonDecree

/-- IV.73. A common lesson in the sense of IV.37 supplies a new
rational exercise. The right to act on it is a separate requirement. -/
theorem commonDecree {S B D J F P A : Type}
    (law : Code S A) (t : Lesson P J F Prop B D S) (who : P)
    (outcome : Bool → Prop) (taught : t.teaches who outcome) (s : S) :
    freer law t who ↔ channels law (t.received who) := by
  refine ⟨fun more => (retention law t who s).mp more.1,fun openLaw => ?_⟩
  have reaches := ((t.test s who outcome).mp taught).2
  exact ⟨(retention law t who s).mpr openLaw,t.question,
    usable _ _ s openLaw ((exerciseIff _ _).mpr ((executable _ _).mpr reaches.1)),
    fun alone => reaches.2 ((executable _ _).mp ((exerciseIff _ _).mp alone))⟩

open I II III II.ConsequentIdeas III.PromotingAction
open III.StrengthOfDesire III.StrengthOfDesire.Circuit JudgingDesire ConsciousValue

/-- When the public exercise is initiated for a rationally understood
benefit, IV.37 supplies the lesson test for each recipient. One common
decree applies to all, even if their evidence and messages differ. -/
theorem CommonDecree.publicLesson {X A W O K P J F B D Act : Type} {f : Frame X A W}
    {i : Ideas f} {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f}
    {panel : X → Prop} {c : Circuit d r panel} {x a : X} {u v : Nat}
    (t : Lesson P J F Prop B D W) (code : Code W Act)
    (rational : ∀ j, Reason (d.during v) (t.stock j))
    (proof : From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a))
    {occasion : FavouredBelief.Occasion d r panel x a true} {plan : Plan X}
    (j : JudgingDesire.Appraisal c occasion u v K) (known : certain c u v)
    (ready : Ready occasion plan) (law : reports c occasion plan)
    (prior : ∀ who, t.prior who (d.date v) = t.prior who (d.date u))
    (decode : ∀ who, PartII.Determines (t.received who) (readings t.stock)) :
    Starts occasion plan (c.source a) ∧ command occasion (c.source a) ∧
    ∀ who, freer code t who ↔ channels code (t.received who) := by
  obtain ⟨_,_,_,_,start,issued,all⟩ := IV.p37 t rational proof topic j known ready law
  exact ⟨start,issued,fun who => commonDecree code t who _
    (((all who).2 (prior who)).1 (decode who)) (d.date v)⟩

end Ethica.Proofs.IV
