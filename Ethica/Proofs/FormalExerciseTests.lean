import Ethica.Proofs.FormalExercise
import Ethica.Proofs.EncounterOriginsTests

namespace Ethica.Proofs.III.FormalExerciseTests

open I II PartII CompositeStrivingTests EncounterOriginsTests
open OriginOfAction hiding account
open EncounterOrigins EffortOrigins

/-- The existing bodily operation leaves thought's formal links
unused. Even a change at a represented input can then be missed. -/
theorem unpaired :
    passion observer (run true) rule 2 (query true) ∧
    (∀ k, action observer (run true) rule (ideas.idea 2) k) ∧
    ¬ corresponding ideas (run true) rule 2 query := by
  have active (k) : action observer (run true) rule (ideas.idea 2) k := by
    apply (origins ground (lawful true) observer _ _).1.mpr
    intro z j edge
    exact ((by decide : ¬ (32 = (2:Nat) ∨ 32 = 21)) edge.1).elim
  refine ⟨joint.2.1,active,?_⟩
  intro matchAnswers
  obtain ⟨_,_,_,k,_,_,_,v,same,no⟩ := formalExercise ground (lawful true) evidence
    assembly.toFormation (fun j => (sub j).toFormation) experiment linked matchAnswers
  exact no (active _ v same)

def member (x : Nat) := x = 2 ∨ x = 21 ∨ x = 32 ∨ x = 51

def peer (x : Nat) := if x = 32 then 51 else if x = 51 then 32 else other x

abbrev first : Key := (false,true)
abbrev second : Key := (true,false)

def extra (b : Bool) (x : Nat) (k : Key) := b = true ∧ x = 32 ∧ k = query false

/-- Two questions sample the same position 8 under different
components. The extra check requires their answers to agree. -/
noncomputable def copy (b : Bool) : Mechanism frame Act Key Value := by
  classical
  exact {
    test := fun a k => a k
    enabled := fun _ _ => True
    uses := fun u v => member v.1 ∧ u.1 = peer v.1 ∧
      (u.2 = v.2 ∨ (extra b v.1 v.2 ∧ (u.2 = first ∨ u.2 = second)))
    causal := by
      rintro u v ⟨on,eq,_⟩
      rw [eq]
      rcases on with h|h|h|h <;> rw [h] <;> apply Or.inr <;> simp [added,exchange,peer,other]
    answer := fun _ x k u =>
      if member x then
        if extra b x k ∧ u (peer x) first ≠ u (peer x) second then (0,false)
        else Classical.epsilon (u (peer x) k)
      else (0,false)
    localAnswer := by
      intro _ x k u v same
      by_cases on : member x
      · have row (j) (used : j = k ∨ (extra b x k ∧ (j = first ∨ j = second))) :
            u (peer x) j = v (peer x) j :=
          funext fun z => propext (same _ _ ⟨on,rfl,used⟩ z)
        rw [row k (.inl rfl)]
        by_cases check : extra b x k
        · rw [row first (.inr ⟨check,.inl rfl⟩),row second (.inr ⟨check,.inr rfl⟩)]
        · simp [check]
      · simp [on] }

def result (w : State) (x : Nat) :=
  response (wire true w) (if x = 32 then 2 else if x = 51 then 21 else x)

noncomputable def both : History frame State Act :=
  { history with
    acts w x a := a = result w x
    precedes w := EventOrder frame (fun x _ => x) (fun x a => a = result w x) }

private theorem fits (b w x) : I.Fits both (copy b) w x (result w x) := by
  classical
  intro k
  change result w x k = if member x then
    if extra b x k ∧ Readout both (copy b) w (peer x) first ≠
        Readout both (copy b) w (peer x) second then (0,false)
    else Classical.epsilon (Readout both (copy b) w (peer x) k)
    else (0,false)
  split
  · rename_i on
    have same : Readout both (copy b) w (peer x) first = Readout both (copy b) w (peer x) second := by
      funext z
      apply propext
      change (∃ a, a = result w (peer x) ∧ a first = z) ↔
        (∃ a, a = result w (peer x) ∧ a second = z)
      constructor <;> rintro ⟨_,rfl,eq⟩ <;> exact ⟨_,rfl,eq⟩
    rw [ite_eq_right (fun h => h.2 same)]
    have yes : ∃ z, Readout both (copy b) w (peer x) k z := ⟨_,_,rfl,rfl⟩
    obtain ⟨a,act,eq⟩ := Classical.epsilon_spec yes
    change a = result w (peer x) at act
    subst a
    change result w (peer x) k = _ at eq
    rcases on with rfl|rfl|rfl|rfl <;> exact eq
  · rename_i off
    simp only [member,not_or] at off
    simp [result,response,off.1,off.2.1,off.2.2.1,off.2.2.2]

theorem operationBoth (b) : Operation powers both (copy b) where
  law w x a := by
    change a = result w x ↔ _
    exact ⟨by rintro rfl; exact ⟨trivial,fits b w x⟩,
      fun ok => funext fun k => (ok.2 k).trans (fits b w x k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ r := ⟨fun k => (copy b).answer g x k r,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

private theorem read (b w z k) : value both (copy b) z k w = result w z k :=
  (readIff ground (operationBoth b) _ _ _ _).mp ⟨_,rfl,rfl⟩

theorem link (b) : Reading both (copy b) panel false feature query where
  inputs := by
    rintro z l ⟨_,eq,used⟩
    change z = 21 at eq
    have key : l = query false := used.resolve_right (fun h => (by decide : (2:Nat) ≠ 32) h.1.2.1)
    subst z l
    exact ⟨fun bit => (1,bit),fun w => read b w _ _⟩
  answers := by
    intro k
    refine ⟨fun row => II.ResponseProfileTests.output k row.2,fun w => ?_⟩
    rw [read]
    cases k <;> rfl

theorem matchesBoth (b) : corresponding ideas both (copy b) 2 query := by
  intro k w v
  rw [read,read,read,read]
  exact Iff.rfl

theorem paired (k) : Paired ideas both (copy false) 2 k where
  edges := by
    intro u j
    constructor
    · rintro ⟨_,eq,used⟩
      have same : j = k := used.resolve_right (fun h => Bool.false_ne_true h.1.1)
      exact ⟨21,eq,.inl rfl,rfl,.inl same⟩
    · rintro ⟨z,rfl,_,eq,used⟩
      change z = 21 at eq
      subst z
      exact ⟨.inr (.inr (.inl rfl)),rfl,.inl (used.resolve_right (fun h => Bool.false_ne_true h.1.1))⟩
  compare := by
    rintro z j ⟨_,eq,_⟩ w v
    change z = 21 at eq
    subst z
    rw [read,read,read,read]
    exact Iff.rfl

/-- Both laws agree at every answer. Intervene on just one of
the two reports of position 8, using its value from another live
history. The two reports can now disagree. -/
theorem intervention :
    (∀ w x k, value both (copy false) x k w = value both (copy true) x k w) ∧
    EssentialInputs.sensitive (copy true) (51,second) (32,query false) := by
  classical
  let u := Readout both (copy true) start
  let v := fun x j => if (x,j) = (51,second) then Readout both (copy true) changed x j else u x j
  refine ⟨fun w x k => (read false w x k).trans (read true w x k).symm,
    both.source start,?_,u,v,?_,?_⟩
  · exact Classical.choose_spec (I.root ground)
  · intro x k ne
    simp only [v,ne,ite_false]
  · have diff : v 51 first ≠ v 51 second := by
      intro same
      have hit : v 51 first (8,true) := by
        change Readout both (copy true) start 51 first (8,true)
        exact ⟨_,rfl,rfl⟩
      rw [same] at hit
      change Readout both (copy true) changed 51 second (8,true) at hit
      rw [readIff ground (operationBoth true),read] at hit
      exact Bool.false_ne_true (congrArg Prod.snd hit)
    have off : (copy true).answer (both.source start) 32 (query false) v = (0,false) := by
      simp [copy,member,extra,peer,diff]
    change value both (copy true) 32 (query false) start ≠
      (copy true).answer (both.source start) 32 (query false) v
    rw [read,off]
    decide

theorem different (b : Bool) :
    action observer both (copy b) 2 (query false) ∧
    clear observer both (copy b) 32 (query false) ∧
    passion observer both (copy b) 32 (query true) ∧
    (action observer both (copy b) 32 (query false) ↔ b = false) ∧
    (reveals observer both (copy b) 32 (query false) ↔ b = false) ∧
    (passion observer both (copy b) 32 (query false) ↔ b = true) := by
  obtain ⟨act,known,iff,k,ne,_,_,pass⟩ := formalExercise ground (operationBoth b) evidence
    assembly.toFormation (fun j => (sub j).toFormation) experiment (link b) (matchesBoth b)
  cases k
  · exact (ne rfl).elim
  · have test : action observer both (copy b) 32 (query false) ↔ b = false := by
      cases b
      · exact iff_of_true ((pairedOrigins ground (operationBoth false) observer (paired _)).1.mpr act) rfl
      · refine iff_of_false (fun yes => ?_) (by decide)
        have edge : (copy true).uses (51,second) (32,query false) :=
          ⟨.inr (.inr (.inl rfl)),rfl,.inr ⟨⟨rfl,rfl,rfl⟩,.inr rfl⟩⟩
        have eq := (origins ground (operationBoth true) observer 32 _).1.mp yes 51 second edge changed rfl
        rw [read,read] at eq
        exact (by decide : true ≠ false) (congrArg Prod.snd eq)
    refine ⟨act,known,pass,test,iff.symm.trans test,?_⟩
    have passive : passion observer both (copy b) 32 (query false) ↔
        ¬ action observer both (copy b) 32 (query false) := Profiles.unsettled.symm
    rw [passive,test]
    cases b <;> decide

end Ethica.Proofs.III.FormalExerciseTests
