import Ethica.Proofs.NecessityTests
import Ethica.Proofs.OppositionTests

namespace Ethica.Proofs.V.RemedyTests

open I I.Witness III.StrivingTests PartIII

def bit (_ : Nat) (s : Bool) := s = true
def effect (a : Claim) := a.2.getD 1
def plan := [presentation.idea 2,presentation.idea 3]

theorem orderOfIdeas :
    ordered (II.IdeaOrder frame presentation) (presentation.idea 1) plan :=
  ⟨.edge (Or.inr (by decide : 2 ≠ 0)),.edge (Or.inr (by decide : 3 ≠ 0)),trivial⟩

theorem starts (y : Nat) : IV.Run (available living 1 bit 1) (bit y) := by
  apply (IV.executable _ _).mpr
  intro s t same
  have eq := congrFun same 1
  exact propext ⟨fun yes => (Eq.mp eq ⟨⟨rfl,rfl⟩,yes⟩).2,
    fun yes => (Eq.mpr eq ⟨⟨rfl,rfl⟩,yes⟩).2⟩

theorem executes :
    enact living 1 bit presentation effect bit 1 1 plan ∧
    ¬ enact living 1 bit presentation (fun _ => 1) bit 1 1 plan := by
  have any (n : Nat) : supplied living 1 presentation effect (presentation.idea n) :=
    ⟨(1,some n),1,rfl,rfl,1,rfl,rfl⟩
  have means (z) (mem : z ∈ plan) : supplied living 1 presentation effect z := by
    simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact any 2
    · exact any 3
  refine ⟨((p10 living 1 bit presentation effect bit ground.cognition
    IV.OppositionTests.complete laws.lift plan means 1 1 (fun z _ => starts z)).2
    (III.EndeavourTests.back.onTargets _)).mpr orderOfIdeas,?_⟩
  rintro ⟨_,eq,_⟩
  exact (by decide : 6 ≠ 9) eq

/-- The first requested effect is produced only by a move that
shuts off the test required for the second instruction. -/
theorem interference :
    (∃ bodies : List Nat, bodies.map presentation.idea = plan) ∧
    (∀ n, ∃ a : Claim, a.1 = n) ∧
    (∀ z, IV.Run (available living 1 bit 1) (bit z)) ∧
    ¬ enact living 1 bit presentation Prod.fst bit 1 1 plan := by
  refine ⟨⟨[2,3],rfl⟩,fun n => ⟨(n,none),rfl⟩,starts,?_⟩
  rintro ⟨a,first,_,_,_,_,_,execute,_⟩
  have eq : a.1 = 2 := by
    simpa only [presentation.faithful] using congrArg presentation.object first
  have none (k) : ¬ IV.working living 1 (living.step 1 a) k :=
    fun h => (by decide : 2 ≠ 1) (eq.symm.trans (h.2.trans h.1))
  have same : available living 1 bit (living.step 1 a) true =
      available living 1 bit (living.step 1 a) false := by
    funext k
    exact propext ⟨fun h => (none k h.1).elim,fun h => (none k h.1).elim⟩
  have known := (IV.executable _ _).mp ((IV.exerciseIff _ _).mp execute)
  exact Bool.false_ne_true (Eq.mp (known true false same) rfl)

def session (rich : Bool) (s : Bool × Bool) := (s.1,rich && s.2)
def both (_ : Bool) := True
def firstBit (s : Bool × Bool) := s.1 = true
def secondBit (s : Bool × Bool) := s.2 = true

theorem opportunities :
    let paired := joined session both both
    visits (paired secondBit) [true,false] < visits (paired firstBit) [true,false] ∧
    visits (paired secondBit) [true] = visits (paired firstBit) [true] ∧
    visits (joined session (fun _ => False) both firstBit) [true] <
      visits (paired secondBit) [true] := by
  intro paired
  have shares (d) : IV.Refines (session d) (session false) := by
    intro s t eq
    have same := congrArg Prod.fst eq
    exact Prod.ext same rfl
  have basic : IV.Run (session false) firstBit := .read (fun p : Bool × Bool => p.1 = true)
  have needs : ¬ IV.Run (session false) secondBit := fun run =>
    Bool.false_ne_true (Eq.mp ((IV.executable _ _).mp run (true,true) (true,false) rfl) rfl)
  have result := p12 (session false) session shares both both firstBit secondBit basic needs
    [true,false]
  have rich : IV.Run (session true) secondBit := by
    apply (IV.executable _ _).mpr
    intro a b eq
    have same : a.2 = b.2 := by simpa [session] using congrArg Prod.snd eq
    unfold secondBit
    rw [same]
  have a : paired firstBit true = true := (joinedIff _ _ _ _ _).mpr
    ⟨trivial,trivial,.read (fun p : Bool × Bool => p.1 = true)⟩
  have b : paired secondBit true = true := (joinedIff _ _ _ _ _).mpr ⟨trivial,trivial,rich⟩
  have no : joined session (fun _ => False) both firstBit true = false := by
    cases h : joined session (fun _ => False) both firstBit true
    · rfl
    · exact (((joinedIff _ _ _ _ _).mp h).1).elim
  exact ⟨result.2.2 _ (by simp) trivial trivial (fun _ _ eq => eq),
    by simp [visits,a,b],by simp [visits,no,b]⟩

theorem distinctCues :
    let old := fun k : Bool => k = false
    let extra := fun k : Bool => k = true
    let returns := fun d k : Bool => d = k
    let before := fun d => revived True old (returns d)
    let after := fun d => revived True (fun k => old k ∨ extra k) (returns d)
    visits before [false,true] < visits after [false,true] ∧
    visits before [false] = visits after [false] ∧
    (impact (fun _ : Bool => true) 1 false).sum <
      (impact (fun _ => true) 1 false ++ impact (fun _ => true) 1 false).sum := by
  intro old extra returns before after
  have more := p13 old extra returns [false,true]
  obtain ⟨weak,strict⟩ := p13 old extra returns [false]
  refine ⟨more.2.mpr ⟨true,by simp,?_,true,rfl,rfl⟩,
    Nat.le_antisymm weak (Nat.le_of_not_gt fun lt => ?_),
    (p11 (fun _ => true) (fun _ => true) [false]).2.2 false rfl 1 1 Nat.zero_lt_one⟩
  · rintro ⟨_,rfl,eq⟩
    cases eq
  · obtain ⟨d,mem,missing,_⟩ := strict.mp lt
    have eq : d = false := by simpa using mem
    exact missing ⟨false,rfl,eq⟩

end Ethica.Proofs.V.RemedyTests
