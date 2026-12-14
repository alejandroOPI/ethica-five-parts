import Ethica.Proofs.PreservingForm
import Ethica.Proofs.PartKnowledgeTests
import Ethica.Proofs.PossibilityTests

namespace Ethica.Proofs.IV.PreservingFormTests

open II III PreservingForm WiderCapacity BodilyDispositions

section Replacement
open PartKnowledgeTests Regeneration
open IdeaPartTests (children)

def suppliers (x : Nat) := x = 6 ∨ x = 7

theorem post : Postulate account ideas 2 suppliers := by
  intro req rule
  refine ⟨6,7,by decide,⟨Or.inl rfl,rfl,fun s => (by decide : 6 ≠ 0) (onlyRoot s)⟩,
    ⟨Or.inr rfl,rfl,fun s => (by decide : 7 ≠ 0) (onlyRoot s)⟩,
    assembly.needed req rule false,assembly.needed req rule true⟩

def measure (form : Bool → Bool → Nat × Nat) (j : Bool) :=
  (form j false).1 + (form j true).1

theorem replacement :
    profile.Leaves 8 (true,true) (true,false) ∧
    Ratio (rhythm profile children measure (true,true))
      (rhythm profile children measure (true,false)) ∧
    ManyIdeas account ideas (true,false) 2 suppliers :=
  ⟨leaves,exchange measure ground post exchanged (Or.inr rfl)⟩

end Replacement

open DispositionTests PossibilityTests

def a : Rhythm (Fin 3) := ⟨fun _ => 1,fun _ => by decide⟩
def b : Rhythm (Fin 3) :=
  ⟨fun j => if j = 2 then 2 else 1,by intro j; split <;> decide⟩

theorem changed : ¬ Ratio a b := fun ok => (by decide : 1*1 ≠ 2*1) (ok 2 0)

/-- One link for circulation and one for the second function.
The two links have just one role in common. -/
def need (e : Nat) (j k : Fin 3) :=
  k = 0 ∧ ((e = 4 ∧ j = 1) ∨ (e = 5 ∧ j = 2))

theorem four : repertoire both.event body 4 := ⟨false,Or.inl ⟨rfl,rfl⟩⟩
theorem five : repertoire both.event body 5 := ⟨true,Or.inl ⟨rfl,rfl⟩⟩

theorem linked : covers (repertoire both.event body) need := by
  rintro side ⟨u,yes⟩ ⟨v,no⟩
  apply Classical.byContradiction
  intro none
  have all (j : Fin 3) : side j ↔ side 0 := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
    · exact Iff.rfl
    · exact Classical.byContradiction fun split => none ⟨4,1,0,four,⟨rfl,Or.inl ⟨rfl,rfl⟩⟩,split⟩
    · exact Classical.byContradiction fun split => none ⟨5,2,0,five,⟨rfl,Or.inr ⟨rfl,rfl⟩⟩,split⟩
  exact no ((all v).mpr ((all u).mp yes))

theorem first (e) : repertoire single.event body e ↔ e = 4 := by
  constructor
  · rintro ⟨s,yes⟩
    exact (inputIff (trials false) e).mp yes
  rintro rfl
  exact ⟨(),Or.inl ⟨rfl,rfl⟩⟩

theorem runs : works need a b 4 := by
  rintro j k ⟨rfl,⟨_,rfl⟩|⟨eq,_⟩⟩
  · rfl
  · cases eq

theorem blocked : ¬ works need a b 5 :=
  fun ok => (by decide : 1*1 ≠ 2*1) (ok 2 0 ⟨rfl,Or.inr ⟨rfl,rfl⟩⟩)

theorem law (e) : repertoire single.event body e ↔
    repertoire both.event body e ∧ works need a b e := by
  rw [first]
  constructor
  · rintro rfl
    exact ⟨four,runs⟩
  rintro ⟨⟨s,yes⟩,works⟩
  have eq := (inputIff (trials s) e).mp yes
  subst e
  cases s
  · rfl
  · exact (blocked works).elim

/-- Use the active second stimulus versus a history with no
body. Neither offers event 4. -/
theorem diminished :
    ¬ Ratio a b ∧ single.bodily body 24 ∧
    increase single both body (fun y w => frame.holds w y) := by
  have registeredBoth := registered trials false
  have registeredOne := registered (fun _ : Unit => trials false) ()
  refine ⟨changed,(single.imageIff ground registeredOne _).mpr ⟨4,(first 4).mpr rfl,rfl⟩,
    (p39 both single ground registeredBoth registeredOne.laws a b need law linked
      (fun y w => frame.holds w y) ?_).2.mp changed⟩
  rintro e ⟨s,hit⟩ fail
  have eq := (inputIff (trials s) e).mp hit
  subst e
  cases s
  · exact (fail runs).elim
  refine ⟨date (trials true),none,?_,?_⟩
  · simp [trials,frame,date,live,state,ideas,internal,output]
  · intro z yes
    rw [(first z).mp yes]
    simp [trials,frame,date,live,state,ideas,internal,output]

/-- Observing just one pair leaves the third role entirely free. -/
theorem missed :
    ¬ covers (repertoire single.event body) need ∧
    ¬ Ratio a b ∧ ∀ e, repertoire single.event body e → works need a b e := by
  have all : ∀ e, repertoire single.event body e → works need a b e := by
    intro e hit
    rw [(first e).mp hit]
    exact runs
  exact ⟨fun yes => changed (detect yes all),changed,all⟩

/-- With only live trials as test cases the remaining exercise
already distinguishes every history. No question is lost. -/
def liveTest (y : Nat) (j : Bool) := frame.holds (date (trials j)) y

theorem redundant : ¬ increase single both body liveTest := by
  rintro ⟨_,q,_,no⟩
  apply no
  let y : {z // single.bodily body z} := ⟨24,diminished.2.1⟩
  classical
  apply RationalSources.factor.mpr
  refine ⟨fun packet => if packet y then q false else q true,?_⟩
  intro j
  change (if liveTest 24 j then q false else q true) = q j
  cases j <;> simp [liveTest,trials,frame,date,live,state,internal,output]

/-- On the whole-body reading each exercise requires the
entire pattern. There are no surviving trials to register. -/
abbrev noneLeft := sample (fun e : Empty => e.elim)

def whole (_ : Nat) (_ _ : Fin 3) := True

theorem allPairs {available : Nat → Prop} {e : Nat} (yes : available e) :
    covers available whole := by
  rintro side ⟨j,on⟩ ⟨k,off⟩
  exact ⟨e,j,k,yes,trivial,fun eq => off (eq.mp on)⟩

theorem totalLoss :
    (∀ e, ¬ works whole a b e) ∧
    increase noneLeft both body (fun y w => frame.holds w y) := by
  have gone (e) : ¬ works whole a b e := total (allPairs (e := e) (available := (· = e)) rfl) changed
  refine ⟨gone,(p39 both noneLeft ground (registered trials false)
    (fun s => s.elim) a b whole ?_ (allPairs four) (fun y w => frame.holds w y) ?_).2.mp changed⟩
  · intro e
    exact ⟨fun ⟨s,_⟩ => s.elim,fun yes => (gone e yes.2).elim⟩
  · rintro e ⟨s,yes⟩ _
    have eq := (inputIff (trials s) e).mp yes
    subst e
    refine ⟨date (trials s),none,?_,fun _ ⟨u,_⟩ => u.elim⟩
    cases s <;> simp [trials,frame,date,live,state,ideas,internal,output]

end Ethica.Proofs.IV.PreservingFormTests
