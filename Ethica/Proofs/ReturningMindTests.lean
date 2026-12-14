import Ethica.Proofs.ParallelAnswersTests

namespace Ethica.Proofs.III.ReturningMindTests

open I II PartII CompositeStrivingTests FormalExerciseTests EncounterOriginsTests
open AwareEffort ActualEssence
open OriginOfAction hiding account

def clock : Scope frame Nat :=
  {calendar with via := fun x y => calendar.via x y ∨
    (x = 32 ∧ y = 51) ∨ (x = 51 ∧ y = 32)}

def pair (x : Nat) := x = 32 ∨ x = 51

def sendIdea : Output Nat Key Value := fun x _ _ =>
  if x = 32 then some 51 else if x = 51 then some 32 else none

private theorem forward : Link clock 32 51 :=
  ⟨by decide,fun s => (by decide : (32:Nat) ≠ 0) (onlyRoot s),
    .inr (.inl ⟨rfl,rfl⟩),.inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩

private theorem back : Link clock 51 32 :=
  ⟨by decide,fun s => (by decide : (51:Nat) ≠ 0) (onlyRoot s),
    .inr (.inr ⟨rfl,rfl⟩),.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩

theorem returns : ReturnLaws clock nature sendIdea 32 pair where
  dates := by
    refine ⟨laws.absolute,?_⟩
    rintro x y (edge|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact laws.transmits _ _ edge
    · intro w n; simp [clock,calendar,frame,II.PartKnowledgeTests.frame]
    · intro w n; simp [clock,calendar,frame,II.PartKnowledgeTests.frame]
  supply := by
    rintro _ (rfl|rfl)
    · exact ⟨51,.inr rfl,back⟩
    · exact ⟨32,.inl rfl,forward⟩
  lossOfSupply := by
    intro rest inside work retained
    obtain ⟨z,mem,edge⟩ := work _ (retained 51 (.inr rfl) back)
    exact (show z = 32 from (inside z mem).resolve_right edge.1) ▸ mem
  register := by
    intro y link
    have step := link.1.2.2.1
    simp [clock,calendar,exchange] at step
    subst y
    exact ⟨query false,fun _ => rfl⟩
  step := by
    rintro w _ _ (rfl|rfl) link _
    · exact (link.1 rfl).elim
    intro u n _ _ _ _ _
    exact ⟨{w with base := (true,w.base.2),reserve := n+1},rfl,rfl,
      ⟨.inr rfl,Nat.zero_le _⟩,⟨.inr rfl,Nat.le_refl _⟩⟩
  interval := fun _ _ _ le _ later => ⟨later.1,Nat.le_trans le later.2⟩

def display : Form.Display observer where
  write b x := b = true ∧ x = 32
  read := by
    intro s u eq
    have same := congrFun eq 32
    simpa using same

theorem routeAt (k) : route clock sendIdea 32 51 k :=
  ⟨⟨forward,.edge back⟩,fun _ => rfl⟩

/-- Event 3 is registered. Its idea has no formal predecessor
besides the root. In particular II.22's path is unavailable. -/
theorem noLift : evidence.event 2 3 ∧ ¬ Path frame.cause (ideas.idea 2) (ideas.idea 3) := by
  refine ⟨.inl ⟨.inl rfl,rfl⟩,?_⟩
  have only {z y} (path : Path frame.cause z y) (endAt : y = 33) : z = 0 := by
    induction path with
    | edge step =>
      simp only [frame,added,exchange,II.PartKnowledgeTests.frame,II.PartKnowledgeTests.causes,
        IdeaPartTests.world,IdeaPartTests.extra,OtherObjectTests.occurs,OtherObjectTests.candidates] at step
      omega
    | step step _ ih =>
      have := ih endAt
      simp only [frame,added,exchange,II.PartKnowledgeTests.frame,II.PartKnowledgeTests.causes,
        IdeaPartTests.world,IdeaPartTests.extra,OtherObjectTests.occurs,OtherObjectTests.candidates] at step
      omega
  exact fun path => (by decide : (32:Nat) ≠ 0) (only path rfl)

/-- In the very trial of III.3 there is no higher perception in
the sense of II.22, even with complete dates on the remaining view. -/
theorem noReflection :
    ReflectiveOrder.CompleteAt (trial.during 0) 3 ∧ ¬ Form.witness trial display 2 0 := by
  refine ⟨fun v same _ => .inr same.symm,?_⟩
  rintro ⟨e,hit,_,_,higher⟩
  have eq : e = 3 := (hit.resolve_right (fun h => (by decide : (2:Nat) ≠ 4) h.1)).2
  subst e
  have analysis : FiniteAnalysis frame (· = ideas.idea 3) :=
    analysisCost.mpr fun _ _ _ _ _ edge => .edge edge
  exact noLift.2 (((Form.cost trial display ground powers evidence experiment.reg hit
    analysis).mp higher).1)

def same (u v : State) := display.atLevel 1 u = display.atLevel 1 v

/-- Both the clear and the confused contribution support indefinite
striving. The subject knows of both exercises, though the hidden
answer varies between living histories. -/
theorem awareBoth :
    ¬ Form.witness trial display 2 0 ∧
    SelfAccess.knowsSelf ideas 2 (display.atLevel 1) start ∧
    conscious clock nature both (copy false) sendIdea 32 (display.atLevel 1) start ∧
    action observer both (copy false) 32 (query false) ∧
    passion observer both (copy false) 32 (query true) ∧
    ∀ b, Knows same (indefinite clock nature both (copy false) sendIdea 32 51 (query b)) start ∧
      ((∃ z, Knows same (fun w => striving clock both (copy false) sendIdea 32 w 51 (query b) z)
        start) ↔ b = false) := by
  obtain ⟨_,self,aware,each⟩ := III.p9 display ground (operationBoth false) returns
    (fun _ _ on => ⟨on,Nat.zero_le _⟩) evidence
    (fun _ _ on => .inr (on.resolve_left (by decide)))
  obtain ⟨_,_,act,pass⟩ := ParallelAnswersTests.joint
  refine ⟨noReflection.2,self,aware,act,pass,fun b => ?_⟩
  obtain ⟨knows,answer,_⟩ := each 51 (query b) (routeAt _)
  refine ⟨knows,answer.trans ?_⟩
  cases b
  · exact iff_of_true (fun w eq => congrArg Prod.fst (act w eq)) rfl
  · refine iff_of_false (fun clear => ?_) (by decide)
    have eq := clear changed rfl
    have read (w) : value both (copy false) (ideas.idea 2) (query true) w = result w 32 (query true) :=
      (readIff ground (operationBoth false) _ _ _ _).mp ⟨_,rfl,rfl⟩
    rw [read,read] at eq
    exact (by decide : true ≠ false) (congrArg Prod.snd eq)

end Ethica.Proofs.III.ReturningMindTests
