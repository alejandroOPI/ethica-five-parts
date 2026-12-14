import Ethica.Proofs.AppraisalCases
import Ethica.Proofs.SelfErrorTests
import Ethica.Proofs.VirtueKnowledgeTests
import Ethica.Proofs.GapAgency

namespace Ethica.Proofs.IV.ExtremesTests

open I.Witness Ranking VirtueKnowledge VirtueKnowledgeTests FlatteryTests SelfErrorTests

noncomputable section

/-- The selection of a gratifying estimate supplies the cause in
the definition of pride. The actual and chosen ranks exhaust the scale. -/
theorem prideAtOne :
    (capped 1).extreme ((assessment true).reality false)
      ((assessment true).interpret ((assessment true).signal false))
      (Nonempty (Flattery.Favor (assessment true) false (outlook 2))) False := by
  exact AppraisalCases.scope.1

theorem sensitive (y : Nat) :
    revealsTest drill who (some y) (capped 1) (assessment true) false := by
  obtain ⟨q,test⟩ := (p55 _ _ _ prideAtOne).1
  refine ⟨q,test,?_⟩
  intro t _ equal
  cases t
  · rfl
  · exact False.elim ((by decide : some (0 : Nat) ≠ some 1) equal)

/-- The least set of virtuous settings still contains the common
solitary exercise. Giving the practical reports more information
makes the set strictly larger while the assessment stays unchanged. -/
theorem minimumWithActivity :
    least drill who false attempt ∧ Virtuous drill (who false) none (attempt none) ∧
    (∀ y, ¬ Virtuous drill (who false) (some y) (attempt (some y))) ∧
    (∀ k, Virtuous drill (who false) k (VirtueKnowledgeTests.informed k)) ∧
    ¬ least drill who false VirtueKnowledgeTests.informed := by
  obtain ⟨blocks,low,_⟩ := p56 drill embodied who (capped 1) (assessment true) false
    prideAtOne attempt (fun _ _ _ => rfl) answers
  have partnered (y : Nat) := blocks _ (sensitive y)
  have all := separateEvidence.2.2.2.1
  refine ⟨low ?_,unavoidable drill who none embodied false (fun _ _ => rfl) _ (answers none),
    partnered,fun k => (all k).2,?_⟩
  · intro c varies
    cases c with
    | none => exact False.elim (varies fun _ _ => rfl)
    | some y => exact sensitive y
  · exact fun leastAll => partnered 2 (leastAll _ (all (some 2)).2 _ (answers _))

/-- Extend the same favorable selection to the three-level scale. -/
def wider : III.Outlook Nat :=
  ⟨{ image with option := fun b => if b then 2 else 0
                different := (by decide : (2 : Nat) ≠ 0) },[1,2]⟩

def chooseTop : Flattery.Favor (sparse true) 0 wider where
  depicts := rfl
  contemplate := id
  chosen := rfl
  rises := by
    intro n m lt
    change n+4 < m+4
    omega
  tolerable := Nat.le_refl _
  best := by
    intro t _
    change t.val+4 ≤ 2+4
    omega

theorem prideAtTwo :
    (capped 2).extreme ((sparse true).reality 0)
      ((sparse true).interpret ((sparse true).signal 0))
      (Nonempty (Flattery.Favor (sparse true) 0 wider)) False := by
  exact (AppraisalCases.top chooseTop (by decide : 0 < 2)
    (fun t => Nat.le_of_lt_succ t.isLt) rfl).mpr ⟨2,rfl,rfl⟩

/-- Alone only the middle agent claims the position. In company all
agents make their individual claims, so the full profile identifies
the rank, although the solitary exercise cannot separate the endpoints. -/
def response (x : Nat) : Option Nat → Option Nat
  | none => if x = 1 then some 1 else none
  | some _ => some x

def selective : III.Dynamics training order Nat where
  essence := id
  response := response
  perform rule := response (rule-1)
  nature _ _ _ := rfl
  internal := by
    intro w x rule acted c
    change rule = x+1 at acted
    subst rule
    cases c with
    | none =>
      by_cases h : x = 1
      · subst x
        exact Or.inr rfl
      · exact Or.inl (show response x none = none by simp [response,h])
    | some _ => exact Or.inr rfl

abbrev rank (t : Fin 3) := t.val

def practical (k : Option Nat) : II.Judgment (Fin 3) Bool (Option Nat) where
  signal := (sparse true).signal
  reality t := response t.val k
  interpret b := response ((sparse true).interpret b) k
  supported s := by
    obtain ⟨t,same,eq⟩ := (sparse true).supported s
    exact ⟨t,same,congrArg (fun n => response n k) eq⟩

theorem practicalAnswers (k : Option Nat) :
    Answers selective rank k (practical k) :=
  (answersIff selective embodied rank k _).mpr fun _ => rfl

theorem middleOnly (t : Fin 3) :
    (practical none).reality t = if middle t then some 1 else none := by
  simp [practical,response,middle]

/-- All informative increasing questions remain unresolved, and the
practical reports use precisely the same evidence as the self-appraisal.
The variable solitary response nevertheless depends only on whether
the subject is in the middle. Its survival prevents minimality. -/
theorem middleSurvives :
    (∀ q, (capped 2).test q → unresolved (sparse true) 0 q) ∧
    (∀ k, (practical k).signal = (sparse true).signal) ∧
    (∀ k, Answers selective rank k (practical k)) ∧
    Measures selective (sparse true) rank 0 ∧
    ¬ fixed selective rank none ∧
    ¬ revealsTest selective rank none (capped 2) (sparse true) 0 ∧
    Virtuous selective (rank 0) none (practical none) ∧
    (∃ k, ¬ Virtuous selective (rank 0) k (practical k)) ∧
    ¬ least selective rank 0 practical := by
  have measure : Measures selective (sparse true) rank 0 :=
    fun t _ eq => Option.some.inj (congrFun eq (some 2))
  have varies : ¬ fixed selective rank none :=
    fun fixedHere => (by decide : (none : Option Nat) ≠ some 1) (fixedHere 0 1)
  have active : Virtuous selective (rank 0) none (practical none) := by
    refine ⟨(III.reportIff _).1.mpr ?_,Or.inl rfl⟩
    intro u v same
    change middle u = middle v at same
    rw [middleOnly,middleOnly,same]
  obtain ⟨blocks,_,miss⟩ := p56 selective embodied rank (capped 2) (sparse true) 0
    prideAtTwo practical (fun _ _ same => same) practicalAnswers
  exact ⟨(p55 _ _ _ prideAtTwo).2.2.1,fun _ => rfl,practicalAnswers,measure,varies,
    fun reads => blocks none reads active,active,miss measure,
    fun low => varies ((minimumIff selective rank embodied 0 practical).mp low none active)⟩

/-- Keep the response law, rank, opinion and actual case fixed.
Remove just the evidence distinguishing the middle. -/
def blurred : II.Judgment (Fin 3) Unit Nat :=
  ⟨fun _ => (),Fin.val,fun _ => 2,fun _ => ⟨2,rfl,rfl⟩⟩

def chooseAgain : Flattery.Favor blurred 0 wider where
  depicts := rfl
  contemplate := id
  chosen := rfl
  rises := by
    intro n m lt
    change n+4 < m+4
    omega
  tolerable := Nat.le_refl _
  best := by
    intro t _
    change t.val+4 ≤ 2+4
    omega

theorem losingMiddle :
    let less := fun k => VirtueKnowledge.blind selective rank k 2
    (∀ k t, (less k).interpret ((less k).signal t) =
      (practical k).interpret ((practical k).signal 0)) ∧
    ¬ least selective rank 0 practical ∧ least selective rank 0 less ∧
    ¬ Virtuous selective (rank 0) none (less none) := by
  intro less
  have bounded (t) : blurred.reality t ≤ 2 := Nat.le_of_lt_succ t.isLt
  have high := (AppraisalCases.top chooseAgain (by decide : 0 < 2) bounded rfl).mpr
    ⟨2,rfl,rfl⟩
  have minimum := leastWithoutGaps selective embodied rank blurred 0 2 bounded high
    (fun _ _ _ _ t _ _ => ⟨t,rfl,rfl⟩) (fun _ _ eq => congrArg (profile selective) eq)
    less (fun _ _ _ => rfl) (fun k => (answersIff selective embodied rank k _).mpr
      fun _ => rfl)
  have facts := middleSurvives.2.2.2.2
  exact ⟨fun _ _ => rfl,facts.2.2.2.2,minimum,fun active =>
    facts.1 ((minimumIff selective rank embodied 0 less).mp minimum none active)⟩

end
end Ethica.Proofs.IV.ExtremesTests
