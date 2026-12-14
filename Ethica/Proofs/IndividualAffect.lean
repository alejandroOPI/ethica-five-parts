import Ethica.Proofs.KindsOfAffect
import Ethica.Proofs.Degree

namespace Ethica.Proofs.III

open I II PartII KindsOfAffect PowerVariation StrengthOfDesire StrengthOfDesire.Circuit
open OriginOfAction RecalledAffect Encounters

namespace IndividualAffect

/-- Participants need not share an observer, a calendar, or even a
type of body. A common test names comparable exercises in their own
vocabularies. The comparison never tests a person's identifier. -/
structure Person (T : Type) where
  X : Type
  Attribute : Type
  World : Type
  View : Type
  frame : Frame X Attribute World
  ideas : Ideas frame
  observer : Observer ideas View
  d : Trials observer Nat
  r : CausalAccount frame
  panel : X → Prop
  c : Circuit d r panel
  start : Nat
  finish : Nat
  prior : c.Trial start
  later : c.Trial finish
  key : T → X
  checked : ∀ k, panel (key k)

namespace Person

variable {T : Type} (p q : Person T)

/-- Tests of actual essence in the sense of III.7. Read the
generating mechanism at the particular act, before looking at
the subject's awareness or at a change of power. -/
def answer (n : Nat) (k : T) :=
  value p.c.t p.c.m (p.ideas.idea p.observer.subject)
    (p.c.wire (p.key k)) (p.d.date n)

abbrev initial := p.answer p.start
abbrev nature := p.answer p.finish

/-- Awareness of the affirmative exercise, not the number of means
one could employ in its service. -/
def desire (k : T) := p.c.known p.finish (p.key k) true

def feeling (up : Bool) (k : T) :=
  thoughts p.d p.r p.panel p.start p.finish up (p.key k)

def call (up : Bool) (k : T) := p.c.calls p.start p.finish up (p.key k)

/-- Use only comparisons of like changes. Gains retain previously
available exercises and losses introduce none on the tested panel. -/
def directed (up : Bool) := extendsPower p.d p.r p.panel up p.start p.finish

theorem given (n : Nat) (k : T) (b : Bool) (yes : p.c.known n (p.key k) b) :
    p.answer n k ↔ b = true := by
  obtain ⟨_,_,rfl,_,_,act,law,eq⟩ := yes _ rfl
  exact ((readIff p.c.ground p.c.op _ _ _ _).mp ⟨act,law,eq⟩).to_iff

/-- The positive and negative answers are conscious exercises on
the returning routes. Both use the same local rule for the thought
and exclude an independent route to the same thought. -/
theorem actual {n : Nat} (trial : p.c.Trial n) (k : T) :
    p.answer n k ↔ body p.d p.r p.panel n (p.key k) := by
  by_cases yes : body p.d p.r p.panel n (p.key k)
  · have known := (p.c.response trial (p.checked k) true).mpr (iff_of_true yes rfl)
    exact iff_of_true ((p.given n k true known).mpr rfl) yes
  have known := (p.c.response trial (p.checked k) false).mpr
    (iff_of_false yes Bool.false_ne_true)
  exact iff_of_false (mt (p.given n k false known).mp Bool.false_ne_true) yes

theorem conscious : p.desire = p.nature := by
  funext k
  apply propext
  rw [desire,nature,p.c.response p.later (p.checked k),p.actual p.later]
  simp

theorem changed (up : Bool) : p.call up = p.feeling up := by
  funext k
  apply propext
  rw [call,feeling,parallelChange p.c.ground p.c.need p.prior.power p.later.power]
  exact p.c.callsIff p.prior p.later (p.checked k)

theorem affected (up : Bool) (k : T) :
    p.feeling up k ↔ if up then p.nature k ∧ ¬ p.initial k else p.initial k ∧ ¬ p.nature k := by
  rw [← p.changed,call,p.c.callsIff p.prior p.later (p.checked k),initial,nature,
    p.actual p.prior,p.actual p.later]
  cases up <;> rfl

theorem direction {up : Bool} (mono : p.directed up) (k : T) :
    if up then p.initial k → p.nature k else p.nature k → p.initial k := by
  rw [initial,nature,p.actual p.prior,p.actual p.later]
  cases up <;> exact mono _

/-- For each question, looking only at the change preserves
agreement and disagreement of the present answers exactly when
the subjects started alike on this question. -/
theorem question {up : Bool} (left : p.directed up) (right : q.directed up) (k : T) :
    ((p.feeling up k = q.feeling up k) ↔ (p.nature k = q.nature k)) ↔
      p.initial k = q.initial k := by
  have a := p.direction left k
  have b := q.direction right k
  rw [propext (p.affected up k),propext (q.affected up k)]
  cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at * <;> grind

theorem common {up : Bool} (left : p.directed up) (right : q.directed up)
    (same : p.initial = q.initial) :
    (p.feeling up = q.feeling up ↔ p.nature = q.nature) := by
  have each (k) := (p.question q left right k).mpr (congrFun same k)
  exact ⟨fun eq => funext fun k => (each k).mp (congrFun eq k),
    fun eq => funext fun k => (each k).mpr (congrFun eq k)⟩

end Person
end IndividualAffect

open IndividualAffect

/-- III.57. Measure "as much" by the sum of positive weights of
questions on which the answers disagree. Require agreement for
all sublists of tests, including isolated exercises. The claim
concerns the tested part of actual essence, with the correspondence
of exercises fixed across people. -/
theorem p57 {T : Type} (p q : Person T) {up : Bool}
    (left : p.directed up) (right : q.directed up) (weight : T → Nat) :
    (∀ tests, distance weight p.desire q.desire tests =
      distance weight p.nature q.nature tests) ∧
    (∀ tests, distance weight (p.call up) (q.call up) tests =
      distance weight (p.feeling up) (q.feeling up) tests) ∧
    ((∀ tests, distance weight (p.feeling up) (q.feeling up) tests =
      distance weight p.nature q.nature tests) ↔ p.initial = q.initial) := by
  classical
  refine ⟨by rw [p.conscious,q.conscious]; exact fun _ => rfl,
    by rw [p.changed,q.changed]; exact fun _ => rfl,?_⟩
  constructor
  · intro all
    funext k
    apply (p.question q left right k).mp
    have h := all [k]
    simp only [distance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
    split at h <;> split at h <;> simp_all
  intro same tests
  simp only [distance,fun k => (p.question q left right k).mpr (congrFun same k)]
  apply congrArg List.sum
  apply congrArg (fun f : T → Nat => tests.map f)
  funext k
  split <;> simp_all

end Ethica.Proofs.III
