import Ethica.Proofs.EvilKnowledge
import Ethica.Proofs.GuidedLife
import Ethica.Proofs.HumanLimits

namespace Ethica.Proofs.IV

open I II III PartII PartIII III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImage III.PowerVariation III.KindsOfAffect III.OriginOfAction
open II.ConsequentIdeas ConsciousValue EvilKnowledge

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {s t n : Nat}

namespace BornFree

/-- Date zero is birth. A comparison may be retrospective.
The endpoints need only have occurred by the date of inquiry. -/
def available (ask : Nat → Nat → Prop) (n s t : Nat) :=
  ask s t ∧ s ≤ n ∧ t ≤ n

/-- Close the admitted comparisons under chaining. To form a
concept on this reading requires a conscious strict contrast
at some pair of endpoints, without any condition on retention. -/
def formed (ask : Nat → Nat → Prop) (n : Nat) (good : Bool) :=
  ∃ s t, Path (available ask n) s t ∧
    if good then certain c s t else certain c t s

/-- The precise structural condition for nondecreasing tests
to be constant on comparisons. No value judgment occurs here. -/
def returns (edges : Nat → Nat → Prop) :=
  ∀ s t, edges s t → Path edges t s

variable {edges ask : Nat → Nat → Prop}

theorem transport (q : Nat → Prop) (step : ∀ a b, edges a b → q a → q b)
    (path : Path edges s t) : q s → q t := by
  induction path with
  | edge h => exact step _ _ h
  | step h _ ih => exact fun yes => ih (step _ _ h yes)

theorem correlates :
    returns edges ↔ ∀ q : Nat → Prop, (∀ a b, edges a b → q a → q b) →
      ∀ s t, edges s t → q t → q s := by
  constructor
  · exact fun back q moves s t edge => transport q moves (back s t edge)
  intro every s t edge
  let q := fun a => a = s ∨ Path edges a s
  have backward (a b) (step : edges a b) : q b → q a := by
    rintro (rfl|path)
    · exact .inr (.edge step)
    exact .inr (.step step path)
  have hit : q t := Classical.byContradiction fun none =>
    every (fun a => ¬ q a) (fun a b step => mt (backward a b step)) s t edge none (.inl rfl)
  exact hit.elim (fun eq => eq.symm ▸ (show Path edges s s from .edge (eq ▸ edge))) id

/-- IV.24 gives the adequacy required at each test on the
chosen panel. No common source across all dates is required. -/
def guided (t : Nat) :=
  ∀ e, panel e → ∃ (B : Type) (facts : W → B), Reason (d.during t) facts ∧
    GuidedLife.guides facts c.t c.m (i.idea o.subject) (c.wire e) (d.date t)

def clearAt (t : Nat) := ∀ e, panel e → adequate c c.m.uses t e

theorem fromReason (free : guided c t) : clearAt c t := by
  intro e key
  obtain ⟨_,_,route,inputs⟩ := free e key
  exact (adequateIff c _ _).mpr (GuidedLife.understanding c.ground c.op route inputs)

/-- The physical and informational hypotheses of IV.64 on the
tested contrasts. They make no mention of an actual verdict. -/
def tested (s t : Nat) :=
  (∃ x, o.subject ≠ x ∧ control (atTime d t) (atTime d s) r panel x) ∧ exposed c s t

theorem keeps (first : c.Trial s) (last : c.Trial t) (test : tested c s t)
    (free : clearAt c t) (k : Nat) :
    Fits (body d r panel s) k → Fits (body d r panel t) k := by
  intro yes
  apply Classical.byContradiction
  intro no
  obtain ⟨⟨_,outside,fixed⟩,faults⟩ := test
  have evil := (comparison c last first).mpr ⟨k,yes,no⟩
  obtain ⟨_,e,pain,_,_,_,_,_,gap,_⟩ := IV.evil64 c first last fixed outside faults evil
  rw [parallelChange c.ground c.need first.power last.power] at pain
  exact gap (free _ pain.1.1)

theorem endpoints (path : Path (available ask n) s t) : s ≤ n ∧ t ≤ n := by
  induction path with
  | edge h => exact h.2
  | step h _ ih => exact ⟨h.2.1,ih.2⟩

theorem noEvil (trials : ∀ t, t ≤ n → c.Trial t)
    (all : ∀ t, t ≤ n → clearAt c t)
    (tests : ∀ s t, available ask n s t → tested c s t) :
    ¬ formed c ask n false := by
  rintro ⟨s,t,path,evil⟩
  obtain ⟨start,stop⟩ := endpoints path
  obtain ⟨k,on,off⟩ := (comparison c (trials _ stop) (trials _ start)).mp evil
  exact off (transport (fun a => Fits (body d r panel a) k)
    (fun a b step => keeps c (trials _ step.2.1) (trials _ step.2.2)
      (tests a b step) (all _ step.2.2) k) path on)

open III.ActualEssence III.Sustaining III.ExternalDestruction

/-- IV.68S. The unrestricted premise that even a loss of life
is intelligible from the person's own answers fails under IV.4.
Identical acts cannot suffice to predict this loss. -/
theorem mortality {V K Act : Type} {q : Scope f Nat} {p : Production f}
    {h : History f W Act} {m : Mechanism f Act K V} {person : X}
    {world : World X} {ord : PowerOrder X} {singular members : X → Prop}
    (ground : Ground f) (op : Operation p h m) (laws : DatedLaws q)
    (attack : Exercise q (HumanLimits.answers h m) world)
    (ax : Destructive ord singular world.canDestroy) (here : singular person)
    (supply : supplied q members) (needed : indispensable q members person)
    (own : members person) :
    ∃ n l, n < l ∧ ¬ ∃ predict : Act → Prop, ∀ w a, q.present person w n →
      h.acts w person a → (predict a ↔ q.present person w l) := by
  obtain ⟨_,_,_,w,v,n,l,a,_,_,_,_,lt,_,_,one,two,_,_,loss,_,start,alive,_⟩ :=
    HumanLimits.exposed ground op laws attack ax here supply (needed.withdrawal supply own)
  refine ⟨n,l,lt,?_⟩
  rintro ⟨predict,right⟩
  exact loss.2 ((right w a loss.1 one).mp ((right v a start two).mpr alive))

/-- IV.68. Adequate accounts since birth prevent any loss
of a finite threshold along the available comparisons. Return
paths suffice for the step from evil to good. -/
theorem noConcepts (ask : Nat → Nat → Prop) (n : Nat)
    (trials : ∀ t, t ≤ n → c.Trial t)
    (all : ∀ t, t ≤ n → clearAt c t)
    (tests : ∀ s t, available ask n s t → tested c s t)
    (back : BornFree.returns (available ask n)) :
    (∀ s t, Path (available ask n) s t →
      ∀ k, Fits (body d r panel s) k ↔ Fits (body d r panel t) k) ∧
    ¬ formed c ask n false ∧ ¬ formed c ask n true := by
  have invariant (s t) (path : Path (available ask n) s t) (k : Nat) :
      Fits (body d r panel s) k ↔ Fits (body d r panel t) k := by
    let q := fun u => Fits (body d r panel u) k
    have step (a b) (edge : available ask n a b) : q a → q b :=
      keeps c (trials _ edge.2.1) (trials _ edge.2.2) (tests a b edge) (all _ edge.2.2) k
    exact ⟨transport q step path,fun yes => Classical.byContradiction fun no =>
      transport (fun x => ¬ q x) (fun a b h => mt (correlates.mp back q step a b h)) path no yes⟩
  refine ⟨invariant,noEvil c trials all tests,?_⟩
  rintro ⟨s,t,path,good⟩
  obtain ⟨start,stop⟩ := endpoints path
  obtain ⟨k,on,off⟩ := (comparison c (trials _ start) (trials _ stop)).mp good
  exact off ((invariant s t path k).mpr on)

end BornFree
open BornFree

/-- IV.68. At any horizon, require guidance since birth on
the chosen panel and close the admitted contrasts under return. -/
theorem bornFree (ask : Nat → Nat → Prop) (n : Nat)
    (trials : ∀ t, t ≤ n → c.Trial t)
    (all : ∀ t, t ≤ n → guided c t)
    (tests : ∀ s t, available ask n s t → tested c s t)
    (back : BornFree.returns (available ask n)) :
    (∀ s t, Path (available ask n) s t →
      ∀ k, Fits (body d r panel s) k ↔ Fits (body d r panel t) k) ∧
    ¬ formed c ask n false ∧ ¬ formed c ask n true :=
  noConcepts c ask n trials (fun t past => fromReason c (all t past)) tests back

end Ethica.Proofs.IV
