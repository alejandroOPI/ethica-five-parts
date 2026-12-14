import Ethica.Proofs.WeakestMind
import Ethica.Proofs.GuidedLifeTests

namespace Ethica.Proofs.IV.WeakestMindTests

open I II III PartIV III.OriginOfAction III.ActualEssence
open II.DurationKnowledgeTests II.ExternalDurationTests III.AwareEffortTests
open II.ConstitutiveAnswerTests (observer)
open II.UniversalKnowledgeTests (display)
open III.OriginCounts (tally)
open SelfPreservation OwnLaws GuidedLife GuidedLifeTests WeakestMind

/-- Two schedules of the same returning act. At the actual
occasion neither tested response is positive in the pride
example, and both are positive in the dejection example. -/
def budget (proud : Bool) (v : W) : W := (v.1, if proud then v.2 else 3 - v.2)

def plan (proud : Bool) : History frame W Schedule :=
  { history with acts := fun v => history.acts (budget proud v) }

theorem op (b : Bool) : Operation powers (plan b) mechanism where
  law v := operation.law (budget b v)
  realizes := operation.realizes
  represent := operation.represent
  separate := operation.separate
  manifest _ _ _ := trivial

theorem read (b : Bool) (v : W) (x k : Nat) :
    value (plan b) mechanism x k v = clock.present x (budget b v) k :=
  actual x k (budget b v)

def rating (proud : Bool) : Judgment W Bool Nat where
  signal v := v.1
  reality v := if v.1 then
    (if 1 ≤ (budget proud v).2 then 1 else 0) +
    (if 3 ≤ (budget proud v).2 then 1 else 0)
    else 0
  interpret on := if on && proud then 2 else 0
  supported := by
    rintro ⟨on,n⟩
    exact ⟨(on,3),rfl,by cases proud <;> cases on <;> rfl⟩

def tests : List Nat := [1,3]

theorem back (k : Nat) (member : k ∈ tests) : returnsOn loop out 15 k := by
  simp [tests] at member
  rcases member with rfl|rfl <;> exact ⟨16,today.1,rfl⟩

theorem totals (b : Bool) : rated (rating b) loop (plan b) mechanism out 15 tests := by
  intro v
  have h1 := WeakestMind.answer ground (op b) (back 1 (by simp [tests])) v
  have h3 := WeakestMind.answer ground (op b) (back 3 (by simp [tests])) v
  by_cases a : effort loop (plan b) mechanism out 15 v 1 <;>
    by_cases c : effort loop (plan b) mechanism out 15 v 3 <;>
    simp [tests,tally,a,c] <;> rw [h1] at a <;> rw [h3] at c <;>
    rcases v with ⟨on,n⟩ <;> cases on <;>
    simp [read,clock,budget,rating] at a c ⊢ <;> simp_all

theorem fits (b : Bool) : compatible observer (rating b) :=
  follows (fun _ same => Prod.ext same rfl)

theorem blind (b : Bool) : ExtremeRevision.ignorant (rating b) observer.now tests.length := by
  intro k le
  change k ≤ 2 at le
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl|rfl|rfl
  · exact ⟨(true,if b then 0 else 3),rfl,by cases b <;> rfl⟩
  · exact ⟨(true,1),rfl,by cases b <;> rfl⟩
  exact ⟨(true,if b then 3 else 0),rfl,by cases b <;> rfl⟩

open ExtremeRevision in
theorem revision (b : Bool) :
    steps (rating b) observer.now tests.length 2 b = 2 ∧
    tally (passion observer (plan b) mechanism 15) tests = 2 := by
  have start : (rating b).reality observer.now = level tests.length b 0 := by
    cases b <;> rfl
  have endPoint := (extremeRevision (rating b) observer.now tests.length 2 b start).mpr
    ⟨Nat.le_refl _,criterion.mp (blind b)⟩
  exact ⟨endPoint,stepwise ground (op b) (totals b) (fits b) back start endPoint⟩

/-- The third response varies across histories too. It is
guided by the very same common fact that cannot settle 1 or 3. -/
theorem both (b : Bool) :
    error (SelfError.estimate (rating b) observer.now) ((rating b).reality observer.now) = 2 ∧
    tally (passion observer (plan b) mechanism 15) tests = 2 ∧
    tally (byNature (plan b) mechanism self observer.now 15) tests = 0 ∧
    byNature (plan b) mechanism self observer.now 15 0 ∧
    action observer (plan b) mechanism 15 0 ∧
    effort loop (plan b) mechanism out 15 observer.now 0 ∧
    value (plan b) mechanism 15 0 observer.now ≠ value (plan b) mechanism 15 0 (false,0) := by
  have max : error (SelfError.estimate (rating b) observer.now)
      ((rating b).reality observer.now) = 2 := by cases b <;> rfl
  obtain ⟨all,none,_⟩ := weakestMind ground (op b) display (totals b) (fits b) max
    back ConsequentIdeasTests.rational (fun _ _ => sameCases fromSelf)
  have enough : guides fact (plan b) mechanism 15 0 observer.now := by
    intro z k edge v same
    have eq : k = 0 := edge.2.2
    subst k
    rw [read,read]
    have on := fromSelf _ same
    simp [self] at on
    simp [clock,budget,observer,viewer,on.symm]
  have yes : value (plan b) mechanism 15 0 observer.now = True := by
    simp [read,clock,budget,observer,viewer]
  obtain ⟨own,active,_⟩ := p24 ground (op b) observer self fact ConsequentIdeasTests.rational
    laws present today yes (sameCases fromView) (sameCases fromSelf)
  exact ⟨max,all,none,own.mpr enough,(active enough).1,(active enough).2.2.1,
    by simp [read,clock,budget,observer,viewer]⟩

/-- Add a question about the current contribution to the actual
score as well. The discrepancy now falls short of the full scale
and is exactly the number of passions. -/
def wider (b : Bool) : Judgment W Bool Nat where
  signal := (rating b).signal
  reality v := (if v.1 then 1 else 0) + (rating b).reality v
  interpret z := (if z then 1 else 0) + (rating b).interpret z
  supported v := by
    obtain ⟨w,same,eq⟩ := (rating b).supported v
    refine ⟨w,same,?_⟩
    change v.1 = w.1 at same
    rw [eq]
    simp [rating,same]

theorem sharp (b : Bool) :
    rated (wider b) loop (plan b) mechanism out 15 (0 :: tests) ∧
    error (SelfError.estimate (wider b) observer.now) ((wider b).reality observer.now) =
      tally (passion observer (plan b) mechanism 15) (0 :: tests) ∧
    tally (passion observer (plan b) mechanism 15) (0 :: tests) = 2 := by
  have no : ¬ passion observer (plan b) mechanism 15 0 := by
    rintro ⟨v,same,ne⟩
    exact ne ((both b).2.2.2.2.1 v same)
  have eq : tally (passion observer (plan b) mechanism 15) (0 :: tests) = 2 := by
    simp [tally,no,(both b).2.1]
  refine ⟨?_,by rw [eq]; cases b <;> rfl,eq⟩
  intro v
  have yes : effort loop (plan b) mechanism out 15 v 0 ↔ v.1 = true := by
    rw [WeakestMind.answer ground (op b) (show returnsOn loop out 15 0 from
      ⟨16,today.1,rfl⟩),read]
    simp [clock,budget]
  rw [tally,← totals b v]
  by_cases on : effort loop (plan b) mechanism out 15 v 0
  · simp [wider,on,yes.mp on]
  simp [wider,on,mt yes.mpr on]

open III.SustainingTests (assisted)
open III.ActualEssenceTests (send)

/-- The same numerical rating in the IV.22 example on body 3.
The reserve belongs to the whole description of the subject.
It need not be known from the observer's signal. -/

theorem first :
    ¬ Profiles.Settled (view observer) (striving assisted history mechanism (send true) 3)
      observer.now ∧
    ¬ Profiles.Settled (view observer) (own assisted history mechanism 3 id) observer.now := by
  have measured : rated (rating true) assisted history mechanism (send true) 3 tests := by
    intro v
    have h1 := WeakestMind.answer ground operation (SelfPreservationTests.back 1) v
    have h3 := WeakestMind.answer ground operation (SelfPreservationTests.back 3) v
    by_cases a : effort assisted history mechanism (send true) 3 v 1 <;>
      by_cases c : effort assisted history mechanism (send true) 3 v 3 <;>
      simp [tests,tally,a,c] <;> rw [h1] at a <;> rw [h3] at c <;>
      rcases v with ⟨on,n⟩ <;> cases on <;>
      simp [actual,clock,budget,rating] at a c ⊢ <;> simp_all
  apply WeakestMind.foundation ground operation (SelfPreservationTests.laws true)
    SelfPreservationTests.back _ _ measured (fits true) (by decide)
  · intro u _ k _ v _ same
    change u = v at same
    subst v
    exact fun _ _ _ _ => Iff.rfl
  intro v eq
  exact .inr ⟨(congrArg Prod.fst eq).symm,Nat.zero_le _⟩

/-- Even the measured act can survive if the practical view
distinguishes an alternative the estimate admits. -/
def coarse : Judgment W Unit Nat where
  signal _ := ()
  reality v := if 1 ≤ (allocation v).2 then 1 else 0
  interpret _ := 0
  supported _ := ⟨(false,0),rfl,rfl⟩

theorem separate :
    rated coarse loop scheduled mechanism out 15 [1] ∧
    error (SelfError.estimate coarse observer.now) (coarse.reality observer.now) = 1 ∧
    byNature scheduled mechanism self observer.now 15 1 ∧
    guides fact scheduled mechanism 15 1 observer.now ∧
    ¬ compatible observer coarse := by
  refine ⟨?_,rfl,localOnly.1,localOnly.2.1,?_⟩
  · intro v
    by_cases yes : effort loop scheduled mechanism out 15 v 1 <;>
      simp [tally,yes] <;> rw [WeakestMind.answer ground law (back 1 (by simp [tests]))] at yes <;>
      simp [result,clock,coarse,allocation] at yes ⊢ <;> simp_all
  intro compatible
  obtain ⟨v,same,no⟩ := compatible 0 ⟨(false,0),rfl,rfl⟩
  have on : true = v.1 := congrArg Prod.fst same
  simp [coarse,allocation,on.symm] at no

end Ethica.Proofs.IV.WeakestMindTests
