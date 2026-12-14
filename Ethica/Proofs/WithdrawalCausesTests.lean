import Ethica.Proofs.WithdrawalCauses
import Ethica.Proofs.WithdrawalTests
import Ethica.Proofs.EssentialInputsTests

namespace Ethica.Proofs.III.WithdrawalCausesTests

open I II PartII PartIII StrengthOfDesire StrengthOfDesire.Circuit KindsOfAffect
open ActiveLimit ActiveJoy Withdrawal EssentialInputs
open SupportForImagesTests (group other partner name)
open OriginOfAction (value clear passion readIff)

section Fatigue
open HelpfulImageTests StrengthOfDesireTests

theorem finiteCopy : witnessed rule := by
  apply ofFinite
  intro b
  refine ⟨[(other b.1,b.2)],?_⟩
  rintro ⟨u,j⟩ used
  exact List.mem_singleton.mpr (Prod.ext used.2.1 used.2.2)

/-- Thought 11 really ceases to supply 15. The change passes through
an effective input at 14. Both participants are still present. -/
theorem fatigue :
    active circuit 4 5 ∧ account.exerts (d.date 3) 11 15 ∧ ¬ account.exerts (d.date 4) 11 15 ∧
    (∀ z, group z → scope.present z (d.date 3) 0 ∧ scope.present z (d.date 4) 0) ∧
    ∃ path, Withdrawal.trace history rule (d.date 3) (d.date 4) (11,false) path := by
  obtain ⟨loss,act,_,_,off,_⟩ := WithdrawalTests.activeLoss
  obtain ⟨on,gone,tr⟩ := traceWithdrawal circuit (good 3 (by decide)) (good 4 (by decide))
    (e := 5) loss off finiteCopy
  exact ⟨act,on,gone,fun z mem => ⟨⟨mem,rfl,patternAt 3 (by decide)⟩,
    ⟨mem,rfl,patternAt 4 (by decide)⟩⟩,tr⟩

/-- Every effective trace alternates between 11 and 14 on the
very same question. An entering difference for 11 alone need not
come from outside the returning pair. -/
theorem alternating (path : Nat → Nat × Bool)
    (tr : Withdrawal.trace history rule (d.date 3) (d.date 4) (11,false) path) :
    (∀ n, path (n+1) = (other (path n).1,false) ∧ group (path n).1) ∧
    (∃ y k, Enters (f := frame) (· = 11) 11 y ∧
      Varies history rule (d.date 3) (d.date 4) (y,k) ∧ Path frame.cause y 11) ∧
    ¬ ∃ a b, group b.1 ∧ ¬ group a.1 ∧ switches history rule (d.date 3) (d.date 4) a b := by
  have used (n) := (tr.2 n).2.1 _ (declared rule)
  have wire (n) : (path n).2 = false := by
    induction n with
    | zero => rw [tr.1]
    | succ n ih => exact (used n).2.2.trans ih
  have chain (n) : path (n+1) = (other (path n).1,false) :=
    Prod.ext (used n).2.1 (wire _)
  refine ⟨fun n => ⟨chain n,(used n).1⟩,?_,?_⟩
  · apply (tr.boundary ground (inside := (· = 11)) rfl).resolve_left
    intro all
    have bad := all 1
    rw [show path 1 = (14,false) by rw [chain 0,tr.1]; rfl] at bad
    contradiction
  rintro ⟨a,b,inB,outA,step⟩
  exact outA ((necessary (step.effective ground).1).2.1.symm ▸ (partner inB).1)

/-- III.4's local order holds for the first idea alone. It fails
for the very membership predicate used in the circuit's return laws.
Both conclusions concern the same loss and the same fixed nature. -/
theorem boundaryChoice :
    ¬ LocalDescent name history rule (· = 11) 11 false ∧
    LocalDescent name history rule group 11 false ∧
    ∃ y k, Enters (f := frame) (· = 11) 11 y ∧
      Varies history rule (d.date 3) (d.date 4) (y,k) ∧ Path frame.cause y 11 := by
  obtain ⟨path,tr⟩ := fatigue.2.2.2.2
  have one : ¬ LocalDescent name history rule (· = 11) 11 false := by
    rintro ⟨_,_,_,chain,start,all⟩
    have edge := (all 0).2.1
    rw [start] at edge
    exact (by decide : (14 : Nat) ≠ 11) (edge.2.1.symm.trans (all 1).1)
  have mem := (alternating path tr).1
  exact ⟨one,⟨d.date 3,d.date 4,rfl,path,tr.1,fun n =>
    ⟨(mem n).2,(tr.2 n).2.1 _ (declared rule),(tr.2 n).2.2⟩⟩,
    tr.outside ground (inside := (· = 11)) rfl rfl one⟩

theorem noFork : ¬ independentFailures circuit 3 4 5 := by
  intro fork
  obtain ⟨loss,act,_⟩ := WithdrawalTests.activeLoss
  rcases familiesByFailures circuit (good 3 (by decide)) (good 4 (by decide))
    (e := 5) .pain loss fork act with bad|bad <;> cases bad

end Fatigue

section TwoFailures
open ActiveLimitTests
open HelpfulImageTests (Scene World ground)

/-- Recall succeeds. Idle recall has the enabling answer but also
a veto. Fatigue lacks the enabling answer and has no veto. -/
theorem faults : independentFailures circuit 0 1 6 := by
  refine ⟨fun w => w = d.date 0 ∨ w = d.date 1 ∨ w = (true,Scene.fatigue),
    ?_,(true,Scene.fatigue),.inr (.inr rfl),?_,?_⟩
  · rintro _ (rfl|rfl|rfl) same
    · exact ((by decide : (1 : Nat) ≠ 0)
        ((at6 1).mp (same.mpr ((at6 0).mpr rfl)))).elim
    · rfl
    · rfl
  · simp [HelpfulImageTests.frame,HelpfulImageTests.live]
  intro u j edge
  have pos : u = 14 := edge.2
  subst u
  have read (w : World) (k : Bool) : value history rule 14 k w = answer w 14 k :=
    (readIff ground op w 14 k _).mp ⟨_,rfl,rfl⟩
  change value history rule 14 j (d.date 0) = value history rule 14 j (d.date 1) ∨
    value history rule 14 j (d.date 0) = value history rule 14 j (true,Scene.fatigue)
  change Bool at j
  cases j <;> simp [read,d,answer]

theorem finiteFilter : witnessed rule := by
  apply ofFinite
  intro out
  refine ⟨[(other out.1,false),(other out.1,true)],?_⟩
  rintro ⟨u,j⟩ used
  have eq : u = other out.1 := used.2
  cases j <;> simp [eq]

/-- The actual change is the arrival of the inhibitor. With
fatigue the missing enabling input would give the same verdict. -/
theorem veto :
    switches history rule (d.date 0) (d.date 1) (14,false) (11,true) ∧
    switches history rule (d.date 0) (true,Scene.fatigue) (14,true) (11,true) ∧
    ¬ clear (d.during 1) history rule 14 false ∧ ¬ clear (d.during 1) history rule 14 true ∧
    passion (d.during 1) history rule 11 true ∧ ¬ active circuit 1 6 := by
  obtain ⟨v,a,b,same,ne,left,right,no,hidden,pass,inactive⟩ :=
    twoSwitches circuit (good 0) (good 1) loss faults finiteFilter
  have first : a.1 = 14 := (necessary (left.effective ground).1).2
  have second : b.1 = 14 := (necessary (right.effective ground).1).2
  have changed := (left.effective ground).2
  change Nat × Bool at a b
  obtain ⟨u,k⟩ := a
  obtain ⟨z,j⟩ := b
  change u = 14 at first
  change z = 14 at second
  subst u z
  have stable : ¬ Varies history rule (d.date 0) (d.date 1) (14,true) := by
    intro change
    apply change
    intro y
    rw [readIff ground op,readIff ground op]
    have eq (w) : value history rule 14 true w = answer w 14 true :=
      (readIff ground op _ _ _ _).mp ⟨_,rfl,rfl⟩
    change value history rule 14 true (d.date 0) = y ↔ value history rule 14 true (d.date 1) = y
    simp [eq,answer,d]
  have key : k = false := by cases k; rfl; exact (stable changed).elim
  subst k
  have other : j = true := by cases j; exact (ne rfl).elim; rfl
  subst j
  rcases alternativesAt 1 v same with eq|⟨_,eq⟩
  · subst v
    exact (stable (right.effective ground).2).elim
  subst v
  exact ⟨left,right,no,hidden,pass,inactive⟩

/-- In the other direction the classification admits both positive
families. Its failure comparison is tested only in case of absence. -/
theorem admitted :
    refers circuit 1 0 6 .joy ∧ refers circuit 1 0 6 .desire ∧ active circuit 0 6 ∧
    ∀ family, refers circuit 1 0 6 family → family = .joy ∨ family = .desire := by
  have test : independentFailures circuit 1 0 6 := by
    have off : ¬ HelpfulImageTests.frame.holds (d.date 1) 6 :=
      fun on => (by decide : (1:Nat) ≠ 0) ((at6 1).mp on)
    refine ⟨(· = d.date 1),?_,d.date 1,rfl,off,fun _ _ _ => .inr rfl⟩
    rintro _ rfl same
    exact (off (same.mp ((at6 0).mpr rfl))).elim
  obtain ⟨joy,desire,act⟩ := permitted
  exact ⟨joy,desire,act,fun family felt =>
    familiesByFailures circuit (good 1) (good 0) family felt test act⟩

end TwoFailures
section Infinite

open EssentialInputsTests
open ConstitutiveAnswerTests (observer)

/-- A collective change can have no pivotal single row at all.
The law looking arbitrarily far down the sequence has this property. -/
theorem noSingleSwitch :
    value sequence tailLaw 9 0 observer.now ≠ value sequence tailLaw 9 0 (true,1) ∧
    ¬ ∃ a, switches sequence tailLaw observer.now (true,1) a (9,0) := by
  have eq (w) : value sequence tailLaw 9 0 w = signal w 9 0 :=
    (((tailRuns.law w 9 (signal w 9)).mp rfl).2 0).symm
  constructor
  · rw [eq,eq]
    exact fun same => Nat.one_ne_zero (Eq.mp same ⟨⟨by decide,rfl⟩,rfl⟩).2
  rintro ⟨a,step⟩
  exact infinite.2.2.2.1 _ _ (step.effective DurationKnowledgeTests.ground).1

end Infinite
end Ethica.Proofs.III.WithdrawalCausesTests
