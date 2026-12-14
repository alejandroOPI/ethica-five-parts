import Ethica.Proofs.ReturningCauses
import Ethica.Proofs.SustainingTests
import Ethica.Proofs.ConstitutiveAnswerTests

namespace Ethica.Proofs.III.ReturningCausesTests

open I II PartII II.Referral II.FullAccount II.DurationKnowledgeTests
open II.ConstitutiveAnswerTests II.ConstitutiveAnswer II.EncounterJudgment
open ReturningCauses SustainingTests

/-- Use the same frame and object map as the dated tests. Allow
one further thinking mode, 13, alongside the canonical 12. -/
def names : Ideas frame := { ideas with
  aspect := fun y => if y = 13 then ideas.thought else ideas.aspect y
  thinking := by intro x; split; exact rfl; exact ideas.thinking x }

theorem analysis : FiniteAnalysis frame (fun _ => True) :=
  fullAnalysis.mpr EndeavourTests.back

/-- The actual III.6 partner is a rival in II.32, on a frame
where the analysis required for the latter proposition holds. -/
theorem partners :
    Link assisted 3 4 ∧ Path (Link assisted) 4 3 ∧
    ¬ DistinctPasts frame ∧ ¬ FullAccount.isolates frame (fun _ => False) 3 ∧
    Agreement names (names.idea 4) 3 ∧ About names (names.idea 4) 3 ∧
    names.object (names.idea 4) ≠ 3 ∧
    ∀ e, Path frame.cause 3 e ↔ Path frame.cause 4 e := by
  obtain ⟨_,⟨z,send,_,back,_⟩,_⟩ :=
    III.p6 ground powers schedule attack together.1 (together.2.withdrawal together.1 (.inl rfl))
  have eq : z = 4 := by
    rcases send.2.2.1 with edge|added
    · obtain ⟨ne,q⟩ := edge
      split at q <;> omega
    exact added.2
  subst z
  have no := obstruction together.1 (together.2.withdrawal together.1 (.inl rfl))
  exact ⟨send,back,no.1,no.2,ambiguous ground names analysis send back⟩

def panel (e : Nat) := e = 2 ∨ e = 4

private theorem past {z : Nat} (pos : z ≠ 0) : formal frame z = formal frame 3 := by
  funext y
  exact propext ⟨fun _ => EndeavourTests.back _ _ (.inr (by decide)),
    fun _ => EndeavourTests.back _ _ (.inr pos)⟩

private theorem first {z x : Nat} (p : Path frame.cause z x) (zero : x = 0) : z = 0 := by
  induction p with
  | edge e => exact e.resolve_right fun bad => bad.1 zero
  | step e _ ih => exact e.resolve_right fun bad => bad.1 (ih zero)

/-- 0 can cause both effects but lacks the past of 3. Among the
remaining candidates, 1 can cause 2 and 5 can cause 4. -/
theorem distinguish :
    FullAccount.isolates frame panel 3 ∧
    FullAccount.produces frame panel 0 ∧
    ¬ FullAccount.isolates frame (· = 2) 3 ∧
    ¬ FullAccount.isolates frame (· = 4) 3 := by
  refine ⟨?_,fun _ _ => .inl rfl,?_,?_⟩
  · intro z same direct
    have nz : z ≠ 0 := by
      intro zero
      have self : formal frame 3 3 := EndeavourTests.back _ _ (.inr (by decide))
      exact (by decide : (3 : Nat) ≠ 0) (first (show formal frame z 3 by rwa [same]) zero)
    have a := (direct 2 (.inl rfl)).resolve_left nz
    have b := (direct 4 (.inr rfl)).resolve_left nz
    omega
  · exact fun unique => (by decide : (1 : Nat) ≠ 3)
      (unique 1 (past (by decide)) (by rintro _ rfl; exact .inr ⟨by decide,.inr (.inl rfl)⟩))
  · exact fun unique => (by decide : (5 : Nat) ≠ 3)
      (unique 5 (past (by decide)) (by rintro _ rfl; exact .inr ⟨by decide,.inl rfl⟩))

/-- The record follows the original changing question at 3.
On its positive occurrences the entry uses the other name. -/
def referent (v : World) (k : Bool) :=
  if entries v k = 8 then 4 else entries v k

def record : EvidenceBook names World Bool :=
  ⟨fun v k => if referent v k = 3 then 13 else names.idea (referent v k),referent⟩

theorem tested :
    names.aspect (record.idea observer.now false) = names.thought ∧
    record.idea observer.now false ≠ names.idea (record.about observer.now false) ∧
    FullAccount.Fit record (alone false) observer.now := by
  refine ⟨rfl,by decide,analysis,?_⟩
  intro stock use k mem
  rw [use k mem]
  right
  have effects : FullAccount.produces frame panel 3 := by
    rintro e (rfl|rfl)
    · exact .inr ⟨by decide,.inl rfl⟩
    · exact .inr ⟨by decide,.inr (.inl rfl)⟩
  have agree : Agreement names 13 3 :=
    agreementIff.mpr (decodedPast names ground analysis 13 trivial)
  have about := (minimalIff (i := names) (x := 3) (y := 13) ground analysis trivial).mpr agree
  exact ⟨about.1,about.2,panel,effects,effects,distinguish.1⟩

/-- Only the classification of thought 13 changes. The observer,
the actual answers and the underlying chain of tests are unchanged. -/
def mind : Observer names (Bool × Nat) where
  act := observer.act
  before := observer.before
  asymmetric := observer.asymmetric
  thinking := observer.thinking
  now := observer.now
  actual := observer.actual
  fidelity := observer.fidelity
  subject := observer.subject
  a3 := observer.a3
  focus := observer.focus
  absent := observer.absent
  object := observer.object
  includes := observer.includes
  view := observer.view

private theorem recovers (v : World) (agree : referent observer.now false = referent v false) :
    observer.view 15 observer.now = observer.view 15 v := by
  by_cases yes : v.1 = true ∧ v.2 ≠ 2
  · exact Prod.ext yes.1.symm rfl
  · change 3 = referent v false at agree
    simp [referent,entries,yes] at agree

/-- II.34 applies on the same frame as the III.6 witness. The
actual entry is neither canonical nor unique by its causal past. -/
theorem correct :
    ¬ FullAccount.isolates frame (fun _ => False) 3 ∧
    (∃ p : Prop, ¬ record.excluded (alone false) (fun v => target v = p) mind.now) ∧
    ∀ p : Prop, ¬ record.excluded (alone false) (fun v => target v = p) mind.now → p = True := by
  have fit := tested.2.2
  have expressed : expresses history mechanism (names.idea 3) false target := by
    refine ⟨id,fun w a act => ?_⟩
    change a = value w 12 at act
    subst a
    exact propext ⟨fun yes => ⟨by unfold ConstitutiveAnswerTests.active; decide,yes⟩,And.right⟩
  refine ⟨partners.2.2.2.1,⟨True,?_⟩,?_⟩
  · rintro ⟨stock,use,deny⟩
    exact deny mind.now (FullAccount.consulted record _ _ ground fit stock use) (eq_true rfl)
  intro p accept
  have knew := II.byAvailableAnswers mind ground operation record _ fit (stock := (· = false)) (fun _ eq => eq)
    (fun v agree => recovers v (agree false rfl)) expressed
    (visible := visible) reads selected.1 accept
  exact knew.2.2.2.trans (eq_true rfl)

/-- Keep every intended referent, but substitute the canonical
idea of the returning partner for the alternative name of 3. -/
def swapped : EvidenceBook names World Bool :=
  { record with idea := fun v k => if referent v k = 3 then names.idea 4 else record.idea v k }

theorem mistaken :
    About names (swapped.idea mind.now false) (swapped.about mind.now false) ∧
    decisive swapped (alone false) mind.now target ∧
    ¬ FullAccount.Fit swapped (alone false) mind.now ∧
    ¬ swapped.excluded (alone false) (fun v => target v = False) mind.now ∧ target mind.now := by
  refine ⟨partners.2.2.2.2.2.1,⟨(· = false),fun _ eq => eq,?_⟩,?_,?_,rfl⟩
  · intro v same
    have eq : true = v.1 := congrArg Prod.fst (recovers v (same false rfl))
    exact propext ⟨fun _ => eq.symm,fun _ => rfl⟩
  · intro fit
    exact partners.2.2.2.2.2.2.1
      (FullAccount.consulted swapped _ _ ground fit (· = false) (fun _ eq => eq) false rfl)
  · rintro ⟨stock,use,rule⟩
    apply rule (false,0)
    · intro k mem
      rw [use k mem]
      rfl
    exact eq_false Bool.false_ne_true

end Ethica.Proofs.III.ReturningCausesTests
