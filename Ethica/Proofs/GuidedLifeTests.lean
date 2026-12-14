import Ethica.Proofs.GuidedLife
import Ethica.Proofs.AwareEffortTests
import Ethica.Proofs.FirstVirtueTests

namespace Ethica.Proofs.IV.GuidedLifeTests

open I II III PartII II.ConsequentIdeas III.OriginOfAction III.AwareEffort
open II.DurationKnowledgeTests II.ExternalDurationTests III.AwareEffortTests
open II.ConstitutiveAnswerTests (observer)
open SelfPreservation OwnLaws GuidedLife

/-- The common property read in II.38–40, with the same observer,
and the presently exercised output of its first idea in III.9. -/
def fact (w : W) := clock.present 15 w 0
def self (w : W) := w.1

theorem reading (w : W) : fact w ↔ w.1 = true := by simp [fact,clock]

theorem actual (x k : Nat) (w : W) :
    value history mechanism x k w = clock.present x w k :=
  (readIff ground operation _ _ _ _).mp ⟨_,(actIff _ _ _).mpr rfl,rfl⟩

theorem fromView (w : W) (same : self observer.now = self w) :
    view observer observer.now = view observer w := Prod.ext same rfl

theorem fromSelf (w : W) (same : fact observer.now = fact w) : self observer.now = self w :=
  ((reading _).mp (same ▸ (reading _).mpr rfl)).symm

theorem guidesToday (w : W) : guides fact history mechanism 15 0 w := by
  intro x k edge v eq
  have atKey : k = 0 := edge.2.2
  have who : x = 16 := edge.2.1
  subst k x
  rw [actual,actual]
  simpa [fact,clock] using eq

theorem present : loop.present 15 observer.now 0 := .inr ⟨rfl,Nat.zero_le _⟩

theorem positive : value history mechanism 15 0 observer.now = True := by
  rw [actual]
  exact eq_true ((reading _).mpr rfl)

/-- The very same active mental exercise is recoverable by a
single rule from the common property in every history. -/
theorem guided :
    byNature history mechanism self observer.now 15 0 ∧
    action observer history mechanism 15 0 ∧
    own loop history mechanism 15 self observer.now 0 ∧
    effort loop history mechanism out 15 observer.now 0 ∧
    indefinite loop ExternalDestructionTests.profile history mechanism out 15 16 0 observer.now ∧
    uniform fact history mechanism 15 0 ∧
    Reason observer (OriginOfAction.account history mechanism 15 0) := by
  obtain ⟨iff,right,reuse⟩ := p24 ground operation observer self fact
    ConsequentIdeasTests.rational laws present today positive
    (sameCases fromView) (sameCases fromSelf)
  have mine := iff.mpr (guidesToday _)
  obtain ⟨acts,own,effort,live⟩ := right (guidesToday _)
  have all := reuse.mpr ⟨mine,fun w _ => guidesToday w⟩
  exact ⟨mine,acts,own,effort,live,all,GuidedLife.infer ConsequentIdeasTests.rational all⟩

/-- The very same source cannot determine how long supply lasts.
The standing route is exercised even in the passive case. -/
theorem duration :
    indefinite loop ExternalDestructionTests.profile history mechanism out 15 16 1 observer.now ∧
    ¬ guides fact history mechanism 15 1 observer.now ∧
    ¬ byNature history mechanism self observer.now 15 1 := by
  have missing : ¬ guides fact history mechanism 15 1 observer.now := by
    intro known
    have eq := known 16 1 ⟨by decide,rfl,rfl⟩ (true,1)
      (by simp [fact,clock,observer,viewer])
    rw [actual,actual] at eq
    simp [clock,observer,viewer] at eq
  exact ⟨onRoute ground operation laws.returning tomorrow present,missing,
    mt (localIff ground operation ConsequentIdeasTests.rational
      (sameCases fromView) (sameCases fromSelf)).mp missing⟩

/-- Throwing away information preserves a rational origin but
can destroy its adequacy as a guide to this very act. -/
theorem coarse :
    Reason observer (fun _ => ()) ∧ byNature history mechanism self observer.now 15 0 ∧
    ¬ guides (fun _ => ()) history mechanism 15 0 observer.now ∧
    ¬ covers history mechanism self (fun _ => ()) observer.now 15 0 := by
  have route : Reason observer (fun _ => ()) :=
    .infer (fun _ : Unit => fact) (fun _ => ()) (fun _ => ConsequentIdeasTests.rational)
  have bad : ¬ guides (fun _ => ()) history mechanism 15 0 observer.now := by
    intro known
    have eq := known 16 0 ⟨by decide,rfl,rfl⟩ (false,0) rfl
    rw [actual,actual] at eq
    simp [clock,observer,viewer] at eq
  exact ⟨route,guided.1,bad,fun enough =>
    bad ((localIff ground operation route (sameCases fromView) enough).mp guided.1)⟩

/-- Alternative action schedules under the same local mechanism.
Everyone in the present information state receives one unit.
Other schedules can vary. These tests measure plans, not dates
of continued existence. -/
def allocation (w : W) : W := (true, if w.1 then 1 else w.2)

def scheduled : History frame W Schedule :=
  { history with acts := fun w => history.acts (allocation w) }

theorem law : Operation powers scheduled mechanism where
  law w := operation.law (allocation w)
  realizes := operation.realizes
  represent := operation.represent
  separate := operation.separate
  manifest _ _ _ := trivial

theorem result (x k : Nat) (w : W) :
    value scheduled mechanism x k w = clock.present x (allocation w) k :=
  actual x k (allocation w)

theorem localOnly :
    byNature scheduled mechanism self observer.now 15 1 ∧
    guides fact scheduled mechanism 15 1 observer.now ∧
    effort loop scheduled mechanism out 15 observer.now 1 ∧
    ¬ uniform fact scheduled mechanism 15 1 ∧
    Reason observer (OriginOfAction.account scheduled mechanism 15 1) := by
  have guide : guides fact scheduled mechanism 15 1 observer.now := by
    intro z k _ v same
    have on : true = v.1 := fromSelf v same
    rw [result,result]
    simp [allocation,observer,viewer,on.symm]
  have answer : value scheduled mechanism 15 1 observer.now = True := by
    simp [result,clock,allocation,observer,viewer]
  obtain ⟨iff,active,all⟩ := p24 ground law observer self fact
    ConsequentIdeasTests.rational laws present tomorrow answer
    (sameCases fromView) (sameCases fromSelf)
  have ⟨acts,_,effort,_⟩ := active guide
  refine ⟨iff.mpr guide,guide,effort,?_,(unrestricted (d := ConsequentIdeasTests.d)
    rfl ConsequentIdeasTests.premises.1).mpr acts⟩
  intro code
  have others := (all.mp code).2 (false,0) (by simp [fact,clock,observer,viewer])
  have eq := others 16 1 ⟨by decide,rfl,rfl⟩ (false,1) (by simp [fact,clock])
  rw [result,result] at eq
  simp [allocation,clock] at eq

section
open III.SustainingTests (assisted)
open III.ActualEssenceTests (send)

/-- The observer applies the same common fact to the current
life test of mode 3 from IV.22. Its full description retains
the reserve as well, which does not affect the present test. -/
theorem support :
    ∀ C, FirstVirtue.first assisted 3 (own assisted history mechanism 3 id) observer.now C →
      C = FirstVirtue.same assisted 3 (ActualEssence.striving assisted history mechanism (send true) 3)
        observer.now ∧
      ∀ v, C v → effort assisted history mechanism (send true) 3 v 0 := by
  have current : guides fact history mechanism 3 0 observer.now := by
    intro x k edge v agree
    have atKey : k = 0 := edge.2.2
    subst k
    have same : true = v.1 := fromSelf v agree
    rw [actual,actual]
    simp [observer,viewer,clock,same.symm]
  have control : ∀ v, assisted.present 3 v 0 → ∀ k,
      effort assisted history mechanism (send true) 3 v k →
      SelfPreservation.controls assisted history mechanism 3 id v k := by
    intro v _ k _ w _ eq
    change v = w at eq
    subst w
    exact fun _ _ _ _ => Iff.rfl
  have yes : value history mechanism 3 0 observer.now = True := by
    simp [actual,observer,viewer,clock]
  intro C first
  obtain ⟨eq,all⟩ := basis ground operation observer id fact ConsequentIdeasTests.rational
    (SelfPreservationTests.laws true) SelfPreservationTests.back control
    (SelfPreservationTests.alive 0) (SelfPreservationTests.records 0) yes
    (sameCases (fun _ eq => congrArg (view observer) eq)) current C first
  exact ⟨eq,fun _ hit => (all _ hit).2.1⟩
end

end Ethica.Proofs.IV.GuidedLifeTests
