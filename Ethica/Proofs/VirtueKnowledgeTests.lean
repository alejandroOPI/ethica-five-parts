import Ethica.Proofs.VirtueKnowledge
import Ethica.Proofs.StrivingTests

namespace Ethica.Proofs.IV.VirtueKnowledgeTests

open I.Witness III.StrivingTests VirtueKnowledge

/-- A common exercise increases the count without displacing the occupant.
A competitive claim both counts and installs the claimant. -/
def training : III.Life contest (Nat × Nat) (Option Nat) where
  alive x s := s.1 = x
  internal x a := a = none ∨ a = some x
  step s a := (a.getD s.1, s.2+1)
  preserves := by
    rintro x s a live (rfl | rfl)
    · exact live
    · rfl
  source y a := a = some y
  inclusion _ _ _ inside source := Or.inr (source.trans (congrArg some inside))
  destruction y x threat := ⟨(x, 0), some y, rfl, rfl, threat⟩

theorem embodied : III.Embodiment training order production where
  ground := laws.ground
  real := laws.real
  effective := laws.effective
  manifests := laws.manifests
  lift := laws.lift
  response := laws.response

def drill : III.Dynamics training order Nat where
  essence := id
  response x c := c.map fun _ => x
  perform rule c := c.map fun _ => rule-1
  nature _ _ _ := rfl
  internal := by
    intro w x rule acted c
    change rule = x+1 at acted
    subst rule
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl

def who (t : Bool) := if t then 1 else 0

/-- The trial is hidden. The subject rates its disposition as the one
in the other possible trial when evaluated at false. -/
def appraisal : II.Judgment Bool Unit Nat where
  signal _ := ()
  reality := who
  interpret _ := 1
  supported _ := ⟨true, rfl, rfl⟩

def attempt (c : Option Nat) : II.Judgment Bool Unit (Option Nat) where
  signal _ := ()
  reality t := profile drill (who t) c
  interpret _ := profile drill (who true) c
  supported _ := ⟨true, rfl, rfl⟩

theorem answers (c : Option Nat) : Answers drill who c (attempt c) :=
  (answersIff drill embodied who c _).mpr fun _ => rfl

theorem unknown : ¬ II.ClearAt appraisal false :=
  fun clear => (by decide : (0 : Nat) ≠ 1) (clear true rfl)

theorem measured : Measures drill appraisal who false := by
  intro t _ eq
  exact Option.some.inj (congrFun eq (some 2))

/-- The power really does vary with the disposition, and the signals
agree throughout. The very same solitary exercise preserves both agents.
The missing condition is disclosure by that exercise. -/
theorem partialVirtue :
    ¬ II.Accurate appraisal false ∧ ¬ II.ClearAt appraisal false ∧
    Measures drill appraisal who false ∧
    (∀ t, appraisal.signal false = appraisal.signal t →
      (attempt none).signal false = (attempt none).signal t) ∧
    Answers drill who none (attempt none) ∧ ¬ Discloses drill appraisal who none false ∧
    Virtuous drill (who false) none (attempt none) ∧
    training.step (who false, 0) (profile drill (who false) none) = (who false, 1) ∧
    (∀ n, II.Reflects (attempt none) n false) := by
  have act : Virtuous drill (who false) none (attempt none) :=
    ⟨(III.reportIff _).1.mpr fun _ _ _ => rfl, Or.inl rfl⟩
  refine ⟨(by decide : (1 : Nat) ≠ 0), unknown, measured, fun _ _ => rfl,
    answers none, ?_, act, rfl, (reflective drill _ _ _ false act).2.1⟩
  intro discloses
  exact unknown fun t same => measured t same (discloses t same rfl)

/-- In the same model, any partnered contribution does distinguish
the two trials. Both the general theorem and the single pair apply. -/
theorem failsWithPartner (y : Nat) :
    Discloses drill appraisal who (some y) false ∧
    ¬ Virtuous drill (who false) (some y) (attempt (some y)) := by
  have differs : profile drill (who false) (some y) ≠ profile drill (who true) (some y) :=
    (by decide : some (0 : Nat) ≠ some 1)
  have disc : Discloses drill appraisal who (some y) false := by
    intro t _ eq
    cases t
    · rfl
    · exact False.elim (differs eq)
  exact ⟨disc, noVirtue drill embodied appraisal who _ _ false (fun _ _ => rfl)
    (answers (some y)) disc measured unknown⟩

theorem onePair (y : Nat) :
    ¬ Virtuous drill (who false) (some y) (attempt (some y)) :=
  noVirtueOfPair drill embodied who (some y) _ false true (answers _) rfl
    (by decide : some (0 : Nat) ≠ some 1)

theorem failure :
    ∃ c, ¬ Virtuous drill (who false) c (attempt c) :=
  someFailure drill embodied appraisal who attempt false (fun _ _ _ => rfl)
    answers measured unknown

/-- Give only the practical judgment access to the actual trial. -/
def informed (c : Option Nat) : II.Judgment Bool Bool (Option Nat) where
  signal := id
  reality := (attempt c).reality
  interpret := (attempt c).reality
  supported t := ⟨t, rfl, rfl⟩

/-- Even in settings that reveal the entire disposition, a confused
appraisal can coexist with activity if practical evidence is richer. -/
theorem separateEvidence :
    ¬ II.ClearAt appraisal false ∧ Measures drill appraisal who false ∧
    (∀ y, Discloses drill appraisal who (some y) false) ∧
    (∀ c, Answers drill who c (informed c) ∧ Virtuous drill (who false) c (informed c)) ∧
    ¬ (∀ t, appraisal.signal false = appraisal.signal t →
      (informed none).signal false = (informed none).signal t) := by
  refine ⟨unknown, measured, fun y => (failsWithPartner y).1, ?_,
    fun common => Bool.false_ne_true (common true rfl)⟩
  intro c
  refine ⟨answers c, (III.reportIff _).1.mpr ?_, ?_⟩
  · exact fun _ _ eq => congrArg (attempt c).reality eq
  · cases c
    · exact Or.inl rfl
    · exact Or.inr rfl

end Ethica.Proofs.IV.VirtueKnowledgeTests
