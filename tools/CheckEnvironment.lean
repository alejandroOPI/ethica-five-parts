import Lean
import Ethica
open Lean in
run_cmd do
  let env ← getEnv
  let mut proofs : Nat := 0
  for (n, info) in env.constants do
    let name := privateToUserName n
    unless (`Ethica).isPrefixOf name do continue
    if let .axiomInfo _ := info then throwError "Unexpected axiom {name}"
    if let .thmInfo _ := info then proofs := proofs + 1
    if let some value := info.value? true then
      if value.getUsedConstants.contains ``sorryAx then throwError "Sorry in {name}"
  logInfo m!"Checked Ethica namespace including generated declarations. {proofs} theorem constants."

/- Check that the joint proof actually appeals to every indexed Part I
target and that the closed certificates use only ordinary Lean axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let some decl := env.find? ``Ethica.Proofs.I.JointPartOne.Realization.results
    | throwError "Missing Part I argument"
  let some value := decl.value? true | throwError "Missing proof term"
  let used := value.getUsedConstants
  for i in [1:37] do
    let target := Name.str `Ethica.Proofs.I s!"p{i}"
    unless used.contains target do throwError "Part I proof omits {target}"
  for name in [``Ethica.Proofs.I.JointPartOne.allThirtySix,
               ``Ethica.Proofs.I.JointPartOne.regressAndOrder,
               ``Ethica.Proofs.I.JointPartOne.occurrence,
               ``Ethica.Proofs.I.JointPartOne.capacityBoundary,
               ``Ethica.Proofs.I.JointPartOne.persistence,
               ``Ethica.Proofs.I.JointPartOne.absentCases] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo "Checked all 36 primary references and the Part I certificates."

/-! Preprint §§13 and 16. which readings does the replay law permit? -/
namespace PaperCheck.Replay
open Ethica.Proofs.II Ethica.Proofs.II.JointFoundation

/-- The named reading of sections 5–9 (idea x = 3x+3, body 4, mind 15, image 9)
does not pass the paired test for the replay law. Only shifts do. -/
theorem named_not_permitted :
    ¬ SharedSource.Paired (ModeIdentity.named PrivationTests.sight) ObservedIdentity.replay := by
  intro h
  have inc := (ObservedIdentity.criterion _).mp h
  have s := (SharedSource.shift inc).2 1
  change (3*2+3 : Nat) = (3*1+3) + 1 at s
  omega

/-- Every reading the replay law permits is a shift of the positive numbers that fixes 0;
the identity is one of them. -/
theorem replay_permits_only_shifts (r : ModeIdentity.Reading F)
    (h : SharedSource.Paired r ObservedIdentity.replay) :
    r.idea 0 = 0 ∧ ∀ n, r.idea (n+1) = r.idea 1 + n :=
  SharedSource.shift ((ObservedIdentity.criterion r).mp h)

end PaperCheck.Replay
#print axioms PaperCheck.Replay.named_not_permitted
#print axioms PaperCheck.Replay.replay_permits_only_shifts
