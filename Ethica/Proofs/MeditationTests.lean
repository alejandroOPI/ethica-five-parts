import Ethica.Proofs.Meditation
import Ethica.Proofs.ReasonEndTests

namespace Ethica.Proofs.IV.MeditationTests

open I II III III.OriginOfAction III.AwareEffortTests III.EndeavourTests
open II.ConstitutiveAnswerTests (observer)
open II.DurationKnowledgeTests II.ExternalDurationTests II.ConsequentIdeas
open II.ConsequentIdeasTests (rational)
open GuidedLifeTests ReasonEndTests Meditation

noncomputable abbrev weight := Meditation.score observer history mechanism 16 [0]

/-- Use the renewal argument of II.30. It supplies an alternative
with the same observable inventory for every proposed horizon. -/
theorem remains (n : Nat) :
    ∃ v, view observer observer.now = view observer v ∧ loop.present 15 v n := by
  have here : clock.present 4 (true,0) 0 := .inr ⟨rfl,Nat.zero_le _⟩
  obtain ⟨w,same,on⟩ := DurationKnowledge.extend ground DurationKnowledgeTests.laws
    (DurationKnowledgeTests.live _ _) (singular 4 (by decide)) here (renew 4 0 (by decide))
    n (Nat.zero_le _)
  exact ⟨w,limited 0 w same,.inr (on.resolve_left (by decide))⟩

theorem life :
    SelfPreservation.effort loop history mechanism out 15 observer.now 0 ∧
    Reason observer (account history mechanism 15 0) ∧
    0 < weight (alive loop 4) ∧
    ∀ n, weight (fun v => Loss loop 4 v 0 n) = 0 := by
  have dated (v : W) (n : Nat) : loop.present 15 v n ↔ loop.present 4 v n := by
    simp [loop,ExternalDestructionTests.marked]
  have liveTest (k : Nat) (key : panel k) (v : W) (yes : value history mechanism 15 k v) :
      loop.present 15 v 0 := by
    change k = 0 at key
    rw [key,actual] at yes
    exact .inr (yes.resolve_left (by decide))
  have sample : ∀ k, k ∈ [0] ↔ panel k := by simp [panel]
  obtain ⟨⟨k,mem,_,known,_,effort,_⟩,result⟩ := meditation ground operation
    AwareEffortTests.laws present rational tests sample more yes no yes dated liveTest
    (fun _ _ _ n _ => remains n)
  have eq : k = 0 := (sample _).mp mem
  subst k
  exact ⟨effort,known,result⟩

/-- On this frame a finite reserve is part of every history.
Living bodies therefore die eventually, though their terminal
dates have no finite common upper bound. -/
theorem finite : mortal loop 4 = alive loop 4 := by
  funext v
  apply propext
  refine ⟨fun ⟨_,here,_⟩ => here,fun on => ⟨v.2+1,on,?_⟩⟩
  simp [loop,ExternalDestructionTests.marked]

/-- The affirmative answer itself expresses mortality in this
model. The rational source is the same as in the practical verdict.
We can even reiterate that knowledge at every reflective level. -/
theorem mortality :
    0 < weight (mortal loop 4) ∧
    (∀ n, weight (fun v => Loss loop 4 v 0 n) = 0) ∧
    Reason observer (mortal loop 4) ∧
    ∀ n, UniversalKnowledgeTests.display.knowsAgain (mortal loop 4) n observer.now := by
  have same : mortal loop 4 = fact := by
    rw [finite]
    funext v
    simp [alive,loop,ExternalDestructionTests.marked,fact,clock]
  have reads : Reason observer (mortal loop 4) := same.symm ▸ rational
  have here : mortal loop 4 observer.now := by rw [same]; exact .inr ⟨rfl,Nat.zero_le _⟩
  refine ⟨finite.symm ▸ life.2.2.1,life.2.2.2,reads,fun n => ?_⟩
  exact (UniversalKnowledgeTests.display.iterated _ _ _).mpr
    (fun _ eq => Eq.mp (reads.settled _ eq) here)

/-- A true particular claim about the body scores strictly
below the general thought of one's mortality. In particular,
mortality has no minimum among all true topics here. -/
theorem comparison :
    weight (mortal loop 4) = weight (alive loop 4) ∧
    Loss loop 4 observer.now 0 1 ∧
    weight (fun v => Loss loop 4 v 0 1) < weight (mortal loop 4) ∧
    ¬ (∀ P : W → Prop, P observer.now → weight (mortal loop 4) ≤ weight P) := by
  have here : Loss loop 4 observer.now 0 1 :=
    ⟨.inr ⟨rfl,Nat.zero_le _⟩,by simp [loop,ExternalDestructionTests.marked,observer,viewer]⟩
  have gap : weight (fun v => Loss loop 4 v 0 1) < weight (mortal loop 4) := by
    rw [mortality.2.1 1]
    exact mortality.1
  exact ⟨congrArg weight finite,here,gap,fun least =>
    Nat.not_le_of_lt gap (least (fun v => Loss loop 4 v 0 1) here)⟩

/-- The reminder concerns the loss of body 4 at the very next
date. The living subject does not know whether that will occur. -/
def prediction : Judgment W Bool Bool where
  signal v := v.1
  reality v := v.1 && decide (v.2 = 0)
  interpret _ := false
  supported v := ⟨(v.1,1),rfl,by simp⟩

theorem meaning (v : W) : prediction.reality v = true ↔ Loss loop 4 v 0 1 := by
  rcases v with ⟨b,n⟩
  cases b <;> simp [prediction,Loss,loop,ExternalDestructionTests.marked] <;> omega

/-- Fear can accompany this rational pursuit. Its two possible
stakes cannot be read from any of the practical explanations. -/
theorem reminder :
    ∃ past : III.Omen.History Unit Bool,
      Flight.fear bad prediction past 1 (· = ()) 1 observer.now ∧
      ¬ III.activeAffect (Flight.full bad prediction) prediction.signal observer.now
        (Flight.fear bad prediction past 1 (· = ()) 1) ∧
      ∃ u v, Loss loop 4 u 0 1 ∧ ¬ Loss loop 4 v 0 1 ∧
        account history mechanism 15 0 u = account history mechanism 15 0 v := by
  have doubt : CanDoubt prediction observer.now :=
    ⟨true,⟨observer.now,rfl,rfl⟩,by decide⟩
  obtain ⟨past,episode,_⟩ := (III.Omen.anyMark prediction observer.now 1 false ()
    true (bad.transition bad.a.neutral (bad.option true))).mpr
    ⟨by decide,show 0 < 1 from Nat.zero_lt_one,⟨observer.now,rfl,rfl⟩,doubt⟩
  have feared : Flight.fear bad prediction past 1 (· = ()) 1 observer.now := episode
  obtain ⟨off,u,v,_,_,lt,eq⟩ := risk feared (.inl rfl)
    (fun _ same => Prod.ext same rfl) rational tests
  have diff : prediction.reality u ≠ prediction.reality v :=
    fun same => Nat.ne_of_lt lt (congrArg (fun b => bad.a.mind (bad.option b)) same)
  refine ⟨past,feared,off,?_⟩
  by_cases hit : prediction.reality u = true
  · exact ⟨u,v,(meaning u).mp hit,fun yes => diff (hit.trans ((meaning v).mpr yes).symm),
      eq 0 rfl⟩
  have yes : prediction.reality v = true := by
    cases h : prediction.reality v
    · exact (diff ((Bool.eq_false_iff.mpr hit).trans h.symm)).elim
    rfl
  exact ⟨v,u,(meaning v).mp yes,mt (meaning u).mpr hit,(eq 0 rfl).symm⟩

end Ethica.Proofs.IV.MeditationTests
