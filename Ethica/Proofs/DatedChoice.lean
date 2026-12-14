import Ethica.Proofs.Freedom

namespace Ethica.Proofs.IV

namespace DatedChoice

variable {S O : Type}

/-- A joint report compares taking the present option (false) with
waiting (true). Support must witness both amounts in the same state. -/
abbrev Report (S O : Type) := II.Judgment S O (Bool → Int)

def views (v : Bool → Int) := (access (v false), access (v true))

def prospects (j : Report S O) :
    II.Judgment S O (((Int → Bool) → Int → Bool) × ((Int → Bool) → Int → Bool)) where
  signal := j.signal
  reality s := views (j.reality s)
  interpret o := views (j.interpret o)
  supported s := by
    obtain ⟨t,e,h⟩ := j.supported s
    exact ⟨t,e,congrArg views h⟩

/-- The IV.26 question is whether the later option preserves every
exercise and makes at least one new exercise possible. -/
def comparison (j : Report S O) := appraisal (prospects j) true

/-- One newly feasible active judgment suffices on the nested scale.
No assumption about retaining the other exercises is needed. -/
def newExercise (v : Bool → Int) :=
  ∃ q, exercises (access (v true)) q ∧ ¬ exercises (access (v false)) q

theorem exerciseGain (v : Bool → Int) :
    newExercise v ↔ adds (access (v false)) (access (v true)) := by
  constructor
  · rintro ⟨q,yes,no⟩
    apply (expands _ _).mpr
    apply Int.lt_of_not_ge
    intro le
    have keep := (accessIff _ _).mpr le
    have known := (executable _ _).mp ((exerciseIff _ _).mp yes)
    exact no ((exerciseIff _ _).mpr ((executable _ _).mpr
      (fun s t eq => known s t (keep s t eq))))
  · rintro ⟨_,q,yes,no⟩
    exact ⟨q,(exerciseIff _ _).mpr yes,fun h => no ((exerciseIff _ _).mp h)⟩

def verdict (v : Bool → Int) :=
  ∀ x, (choice v true false x ↔ x = true) ∧
    (choice (fun b => -v b) false true x ↔ x = false)

theorem verdictIff (v : Bool → Int) :
    verdict v ↔ adds (access (v false)) (access (v true)) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have chosen : choice v true false false := by
      refine ⟨Or.inr rfl,?_⟩
      rintro y (rfl | rfl) more
      · exact no more
      · exact Int.lt_irrefl _ ((expands _ _).mp more)
    exact Bool.false_ne_true ((h false).1.mp chosen)
  · exact fun more => p65 v (large := true) (small := false) ((expands _ _).mp more)

/-- Exact epistemic requirement for tracking this strict comparison
across all situations. The amounts themselves need not be recoverable. -/
theorem tracking (j : Report S O) :
    III.Active (comparison j) ↔
      ∀ s, verdict (j.interpret (j.signal s)) ↔
        adds (access (j.reality s false)) (access (j.reality s true)) := by
  simp only [verdictIff]
  constructor
  · intro act s
    exact Iff.of_eq (II.supportedTruth _ ((III.reportIff _).1.mp act) s)
  · intro h
    exact ⟨(comparison j).interpret,fun s => propext (h s)⟩

/-- A common unknown offset can obscure both levels. It cancels
when comparing the two repertoires. -/
theorem offset (j : Report S O)
    (noise : ∀ s t, j.signal s = j.signal t →
      ∃ k, ∀ b, j.reality t b = j.reality s b + k) :
    III.Active (comparison j) := by
  apply (III.reportIff _).1.mpr
  intro s t same
  obtain ⟨k,h⟩ := noise s t same
  change adds (access (j.reality s false)) (access (j.reality s true)) =
    adds (access (j.reality t false)) (access (j.reality t true))
  rw [h true,h false]
  apply propext
  rw [expands, expands]
  omega

/-- Both amounts may be expressed in a different increasing scale at
each delay. Keeping the present amount fixed is a special case. -/
def Reexpressed (j : Report S O) (date : Nat → S) :=
  ∀ n, ∃ f : Int → Int, (∀ a b, a < b → f a < f b) ∧
    ∀ b, j.reality (date n) b = f (j.reality (date 0) b)

theorem unchanged (j : Report S O) (date : Nat → S) (same : Reexpressed j date)
    (n : Nat) : (comparison j).reality (date n) = (comparison j).reality (date 0) := by
  obtain ⟨f,inc,h⟩ := same n
  change adds (access (j.reality (date n) false)) (access (j.reality (date n) true)) =
    adds (access (j.reality (date 0) false)) (access (j.reality (date 0) true))
  rw [h true,h false]
  apply propext
  rw [expands,expands]
  refine ⟨fun lt => ?_,inc _ _⟩
  have weak (a b : Int) (le : a ≤ b) : f a ≤ f b := by
    by_cases eq : a = b
    · rw [eq]; exact Int.le_refl _
    · exact Int.le_of_lt (inc _ _ (by omega))
  exact Int.lt_of_not_ge fun le => Int.not_le_of_gt lt (weak _ _ le)

/-- Taking the means incurs the present cost and brings the later
benefit. Taking the temptation has the opposite effects. In either
case declining leaves both baseline levels unchanged. -/
def net (v : Bool → Int) (base : Bool → Int) (means take : Bool) :=
  base false + base true +
    if take then (if means then v true - v false else v false - v true) else 0

theorem consequences (v : Bool → Int) (h : verdict v) (base : Bool → Int) (x : Bool) :
    (choice (net v base true) true false x ↔ x = true) ∧
    (choice (net v base false) false true x ↔ x = false) := by
  have lt := (expands _ _).mp ((verdictIff v).mp h)
  constructor
  · apply chooseLarger
    simp only [net,ite_true,Bool.false_eq_true,ite_false]
    omega
  · apply chooseLarger
    simp only [net,ite_true,Bool.false_eq_true,ite_false]
    omega

end DatedChoice

open DatedChoice

/-- IV.66 and its corollary. IV.62 applies to the comparative
judgment. IV.65 then acts on the actual amounts reported at delay n. -/
theorem later66 {S O : Type} (j : Report S O) (date : Nat → S)
    (reason : III.Active (comparison j)) (same : Reexpressed j date)
    (gain : newExercise (j.reality (date 0)))
    (n : Nat) :
    let v := Appraises j date n
    verdict v ∧ ∀ base x,
      (choice (net v base true) true false x ↔ x = true) ∧
      (choice (net v base false) false true x ↔ x = false) := by
  intro v
  have clear : Appraises (comparison j) date 0 = (comparison j).reality (date 0) :=
    II.supportedTruth _ ((III.reportIff _).1.mp reason) _
  have yes : Appraises (comparison j) date n := by
    rw [p62 _ reason date (unchanged j date same) n 0,clear]
    exact (exerciseGain _).mp gain
  have h := (verdictIff v).mpr yes
  exact ⟨h,consequences v h⟩

namespace DatedChoiceTests

/-- The future gain grows with delay. The unstated reserve shifts
both reports together. -/
def levels (n : Nat) (reserve : Int) (b : Bool) : Int :=
  (if b then 3 + n else 1) + reserve

def partialAmounts : Report (Nat × Int) Nat where
  signal := Prod.fst
  reality s := levels s.1 s.2
  interpret n := levels n 0
  supported s := ⟨(s.1,0),rfl,rfl⟩

theorem obscured : III.Passive partialAmounts ∧ III.Active (comparison partialAmounts) := by
  constructor
  · exact ⟨(0,0),(0,1),rfl,fun eq => (by decide : levels 0 0 false ≠ levels 0 1 false)
      (congrFun eq false)⟩
  · apply offset
    intro s t eq
    change s.1 = t.1 at eq
    refine ⟨t.2 - s.2,fun b => ?_⟩
    simp only [partialAmounts,levels,eq]
    omega

def dates (n : Nat) : Nat × Int := (n,7)

theorem scale : Reexpressed partialAmounts dates := by
  intro n
  refine ⟨fun x => if x ≤ 8 then x else x + n,?_,?_⟩
  · intro a b lt
    dsimp only
    split <;> split <;> omega
  · intro b
    cases b <;> simp [partialAmounts,levels,dates] <;> omega

/-- At date zero the later option exposes bit 8. The present
option cannot distinguish an isolated change there. -/
theorem bitEight : newExercise (partialAmounts.reality (dates 0)) := by
  refine ⟨fun a => a 8 = true,?_,?_⟩
  · apply (exerciseIff _ _).mpr
    apply (executable _ _).mpr
    intro a b eq
    have bit := congrFun eq 8
    change access 10 a 8 = access 10 b 8 at bit
    simp [access] at bit
    exact congrArg (fun x => x = true) bit
  · intro act
    let one := fun k : Int => decide (k = 8)
    have same : access 8 one = access 8 (fun _ => false) := by
      funext k
      by_cases lt : k < 8
      · simp [access,one,lt,Int.ne_of_lt lt]
      · simp [access,lt]
    have eq := (executable _ _).mp ((exerciseIff _ _).mp act) _ _ same
    exact Bool.false_ne_true (Eq.mp eq (by decide))

theorem later (n : Nat) :
    let v := Appraises partialAmounts dates n
    verdict v ∧ choice (net v (fun _ => 9) true) true false true ∧
      ¬ choice (net v (fun _ => 9) false) false true true := by
  have result := later66 partialAmounts dates obscured.2 scale bitEight n
  have act := result.2 (fun _ => 9) true
  exact ⟨result.1,act.1.mpr rfl,fun h => (by decide : true ≠ false) (act.2.mp h)⟩

/-- Before the delay the signal distinguishes all amounts.
Afterwards the same report can also represent a worse prospect. -/
def amount (good b : Bool) : Int := if b then (if good then 4 else 1) else 2

def confused : Report (Bool × Bool) Bool where
  signal s := s.1 && s.2
  reality s := amount s.2
  interpret := amount
  supported s := ⟨(true,s.1 && s.2),by simp,rfl⟩

def stableDate (n : Nat) := (decide (n = 0),true)

theorem hidden : Reexpressed confused stableDate ∧
    adds (access (confused.reality (stableDate 0) false))
      (access (confused.reality (stableDate 0) true)) ∧
    verdict (Appraises confused stableDate 0) ∧
    III.Passive (comparison confused) ∧
    ¬ verdict (Appraises confused stableDate 1) ∧
    choice (Appraises confused stableDate 1) true false false := by
  have wrong : ¬ verdict (amount false) := fun h =>
    (by decide : ¬ amount false false < amount false true)
      ((expands _ _).mp ((verdictIff _).mp h))
  have high : verdict (amount true) := (verdictIff _).mpr ((expands _ _).mpr (by decide))
  refine ⟨fun _ => ⟨id,fun _ _ lt => lt,fun _ => rfl⟩,(verdictIff _).mp high,high,
    ⟨(false,true),(false,false),rfl,?_⟩,wrong,Or.inr rfl,?_⟩
  · intro eq
    exact wrong ((verdictIff _).mpr (Eq.mp eq ((verdictIff _).mp high)))
  · rintro y (rfl | rfl) more
    · exact (by decide : ¬ amount false false < amount false true) ((expands _ _).mp more)
    · exact Int.lt_irrefl _ ((expands _ _).mp more)

def honest : Report Bool Bool := ⟨id,amount,amount,fun s => ⟨s,rfl,rfl⟩⟩

/-- Even perfect information does not protect a perishable gain. -/
theorem spoiled :
    let date := fun n : Nat => decide (n = 0)
    III.Active (comparison honest) ∧ verdict (Appraises honest date 0) ∧
      ¬ verdict (Appraises honest date 1) ∧ ¬ Reexpressed honest date := by
  intro date
  have act : III.Active (comparison honest) := ⟨_,fun _ => rfl⟩
  have gain : adds (access (honest.reality (date 0) false))
      (access (honest.reality (date 0) true)) := (expands _ _).mpr (by decide)
  have no : ¬ verdict (Appraises honest date 1) := fun h =>
    (by decide : ¬ amount false false < amount false true)
      ((expands _ _).mp ((verdictIff _).mp h))
  exact ⟨act,(verdictIff _).mpr gain,no,fun same => no (later66 honest date act same ((exerciseGain _).mpr gain) 1).1⟩

end DatedChoiceTests
end Ethica.Proofs.IV
