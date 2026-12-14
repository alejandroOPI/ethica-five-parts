import Ethica.Proofs.ParallelAnswers
import Ethica.Proofs.FormalExerciseTests

namespace Ethica.Proofs.III.ParallelAnswersTests

open I II PartII CompositeStrivingTests EncounterOriginsTests FormalExerciseTests
open OriginOfAction hiding account
open ParallelAnswers

private theorem via {a b} (edge : (copy false).uses a b) :
    a.1 = peer b.1 ∧ a.2 = b.2 :=
  ⟨edge.2.1,edge.2.2.resolve_right (fun h => Bool.false_ne_true h.1.1)⟩

private theorem used (x k) (yes : member x) : (copy false).uses (peer x,k) (x,k) :=
  ⟨yes,rfl,.inl rfl⟩

private theorem named (x) (inside : group x) : member x ∧ member (ideas.idea x) ∧
    peer (ideas.idea x) = ideas.idea (peer x) := by
  rcases inside with rfl|rfl <;> simp [member,peer,other,ideas,II.PartKnowledgeTests.ideas]

theorem matched : Matched ideas (copy false).uses group where
  extended := by rintro _ (rfl|rfl) <;> rfl
  closed := by
    intro a b edge inside
    rw [(via edge).1]
    rcases inside with eq|eq <;> rw [eq] <;> simp [group,peer,other]
  formal := by
    intro x inside k u j
    obtain ⟨left,right,same⟩ := named x inside
    constructor
    · intro edge
      have eq : u = peer (ideas.idea x) := (via edge).1
      have key : j = k := (via edge).2
      subst j
      exact ⟨peer x,eq.trans same,used _ _ left⟩
    · rintro ⟨z,rfl,edge⟩
      have eq : z = peer x := (via edge).1
      have key : j = k := (via edge).2
      subst j z
      rw [← same]
      exact used _ _ right

theorem identical : sameRule ideas (copy false) group (fun _ _ => id) := by
  intro g x inside k u v equal
  obtain ⟨left,right,same⟩ := named x inside
  have read := equal _ _ (used x k left)
  simp [copy,extra,left,right,same,read]

def mark (a : Nat × Key) := a.1 = 21

theorem covered (k : Key) : guards (copy false).uses mark 2 k := by
  intro a edge free
  exact Unobserved.hidden _ _ free (show a.1 = 21 from (via edge).1)

noncomputable def comparison : Comparison ideas both (copy false) where
  region := group
  mark := mark
  encode _ _ := id
  matched := matched
  law := identical
  faithful _ _ _ _ eq := eq
  read := by
    rintro w ⟨x,k⟩ _ (hit : x = 21)
    subst x
    have val (z) : value both (copy false) z k w = result w z k :=
      (readIff ground (operationBoth false) _ _ _ _).mp ⟨_,rfl,rfl⟩
    change value both (copy false) 51 k w = value both (copy false) 21 k w
    rw [val,val]
    rfl

/-- Observe the two expressions of the returning component alone.
The comparison at the body is now a conclusion. -/
theorem joint :
    (∀ k, ¬ mark (2,k)) ∧
    EncounterOrigins.corresponding ideas both (copy false) 2 query ∧
    action observer both (copy false) 32 (query false) ∧
    passion observer both (copy false) 32 (query true) := by
  obtain ⟨answers,act,k,ne,_,pass,_⟩ := mentalOrigins ground (operationBoth false) evidence
    assembly.toFormation (fun j => (sub j).toFormation) experiment (link false)
    comparison (.inl rfl) (fun k => covered (query k))
  cases k
  · exact (ne rfl).elim
  · exact ⟨fun _ => (by decide : (2:Nat) ≠ 21),answers,act,pass⟩

/-- The two mental actors now use the same second solution at
position 8. The body, the gate, the observer and both laws stay fixed. -/
def selectWorld (w : State) (x : Nat) :=
  if x = 32 ∨ x = 51 then {w with route := fun _ => false} else w

noncomputable def separate : History frame State Act :=
  { both with
    acts w x := both.acts (selectWorld w x) x
    precedes w := EventOrder frame (fun x _ => x) (fun x => both.acts (selectWorld w x) x) }

theorem valid : Operation powers separate (copy false) := by
  have base := operationBoth false
  refine ⟨?_,base.realizes,base.represent,base.separate,fun _ _ _ => trivial⟩
  intro w x a
  have equal (k) : value separate (copy false) x k w =
      value both (copy false) x k (selectWorld w x) := by
    apply (copy false).localAnswer
    intro z j edge d
    have eq : z = peer x := (via edge).1
    have same : selectWorld w z = selectWorld w x := by
      rw [eq]
      have active : member x := edge.1
      rcases active with rfl|rfl|rfl|rfl <;> rfl
    exact ⟨fun ⟨a,act,test⟩ => ⟨a,show both.acts (selectWorld w x) z a by rw [← same]; exact act,test⟩,
      fun ⟨a,act,test⟩ => ⟨a,show both.acts (selectWorld w z) z a by rw [same]; exact act,test⟩⟩
  change both.acts (selectWorld w x) x a ↔ _
  rw [base.law]
  exact and_congr Iff.rfl ⟨fun fit k => (fit k).trans (equal k).symm,
    fun fit k => (fit k).trans (equal k)⟩

private theorem responseAt (x k w) :
    value separate (copy false) x k w = result (selectWorld w x) x k :=
  (readIff ground valid _ _ _ _).mp ⟨_,rfl,rfl⟩

theorem retained : EncounterOrigins.Reading separate (copy false) panel false feature query where
  inputs := by
    intro z l edge
    have eq : z = 21 := (via edge).1
    have key : l = query false := (via edge).2
    subst z l
    exact ⟨fun bit => (1,bit),fun w => responseAt _ _ w⟩
  answers := by
    intro k
    refine ⟨fun row => II.ResponseProfileTests.output k row.2,fun w => ?_⟩
    rw [responseAt]
    cases k <;> rfl

theorem separated :
    (∀ w k, value separate (copy false) 0 k w = value both (copy false) 0 k start) ∧
    (∀ w, agrees ideas separate (copy false) (fun _ _ => id) w (21,query false)) ∧
    passion observer separate (copy false) 2 (query true) ∧
    action observer separate (copy false) 32 (query true) ∧
    ¬ EncounterOrigins.corresponding ideas separate (copy false) 2 query := by
  obtain ⟨_,_,k,ne,_,_,_,_,pass,_⟩ := EncounterOrigins.exercises ground valid evidence
    assembly.toFormation (fun j => (sub j).toFormation) experiment retained
  cases k
  · exact (ne rfl).elim
  · refine ⟨?_,?_,pass,?_,?_⟩
    · intro w k
      rw [responseAt]
      exact ((readIff ground (operationBoth false) start 0 k (result start 0 k)).mp ⟨_,rfl,rfl⟩).symm
    · intro w
      change value separate (copy false) 51 (query false) w =
        value separate (copy false) 21 (query false) w
      rw [responseAt,responseAt]
      rfl
    · apply (origins ground valid observer _ _).1.mpr
      intro z j edge w _
      have eq : z = 51 := (via edge).1
      have key : j = query true := (via edge).2
      subst z j
      rw [responseAt,responseAt]
      rfl
    · intro same
      have eq := same true start changed
      rw [responseAt,responseAt,responseAt,responseAt] at eq
      exact (by decide : true ≠ false) (congrArg Prod.snd (eq.mp rfl))

/-- Redirect both questions to the hidden input. The chain
between 21 and 2 on that input need never revisit the tested key. -/
def redirect (a b : Nat × Key) := (copy false).uses a (b.1,query true)

private theorem mirrored : Matched ideas redirect group where
  extended := matched.extended
  closed _ b edge inside := matched.closed _ (b.1,query true) edge inside
  formal x inside _ u j := matched.formal x inside (query true) u j

private theorem causal (a b) (edge : redirect a b) : frame.cause a.1 b.1 :=
  (copy false).causal a (b.1,query true) edge

theorem outputAlone :
    let target := (2,query false)
    distinctions powers ideas redirect group (· = target) 2 (query false) ∧
    ¬ uniform powers observer redirect group (· = target) 2 (query false) := by
  intro target
  have distinct : observer.now ≠ changed := fun eq =>
    (by decide : true ≠ false) (congrArg (fun w => w.route 8) eq)
  have eq : view observer observer.now = view observer changed := rfl
  have inside : group 2 := .inl rfl
  refine ⟨(cost (seen := (· = target)) (k := query false) ground powers mirrored causal inside eq distinct).mpr (.inl rfl),?_⟩
  intro all
  have cut := ((uniformIff ground powers mirrored causal inside).mp all).resolve_right
    (fun only => distinct (only _ eq))
  let chain (n : Nat) := (if n % 2 = 0 then 21 else 2, query true)
  apply cut (21,query true) (used 2 _ (.inl rfl))
  refine ⟨chain,rfl,fun n => ⟨?_,fun hit => (by decide : query true ≠ query false)
    (congrArg Prod.snd hit)⟩⟩
  by_cases even : n % 2 = 0
  · have odd : (n+1) % 2 ≠ 0 := by omega
    simp only [chain,even,odd,ite_true,ite_false]
    exact used 21 _ (.inr (.inl rfl))
  · have next : (n+1) % 2 = 0 := by omega
    simp only [chain,even,next,ite_true,ite_false]
    exact used 2 _ (.inl rfl)

end Ethica.Proofs.III.ParallelAnswersTests
