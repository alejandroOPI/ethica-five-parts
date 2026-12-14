import Ethica.Proofs.DecliningGifts
import Ethica.Proofs.SharingUnderstandingTests
import Ethica.Proofs.UngratefulResponseTests

namespace Ethica.Proofs.IV.DecliningGiftsTests

open I II III III.PowerVariation III.PromotingAction
open III.HelpfulImageTests (d account ideas pattern ground stage)
open III.FavouredBeliefTests (claim)
open III.PromotingActionTests (plan)
open III.UngratefulResponseTests (known loveGift hope)
open III.StrengthOfDesireTests (circuit)
open DecliningGifts SharingUnderstandingTests

open III.PreservingLoveTests (mind)
noncomputable section
open Classical

def smaller := (known.report 1).glory plan 4
def larger := (known.report 2).glory plan 4

/-- The prospect of a larger return depends on the missing
fact. The held demonstration reveals the smaller response.
Both responses still credit the giver. -/
def price (w : HelpfulImageTests.World) := if signal w then smaller else larger

def estimate : Judgment HelpfulImageTests.World Bool Nat where
  signal := (lesson false).prior false
  reality := price
  interpret _ := larger
  supported _ := ⟨d.date 3,rfl,by simp [price,(passage false).2.2.1]⟩

abbrev outcome := plan.forecast 2 4

theorem disclosure :
    (known.report 1).returned plan 4 (known.names 1) ∧
    (known.report 2).returned plan 4 (known.names 2) ∧
    smaller < larger ∧ moreWays (mind 0) (mind 1) ∧
    III.Passive estimate ∧ CanDoubt estimate (d.date 2) ∧
    Starts (claim true) plan 4 ∧ JudgingDesire.command (claim true) 4 ∧
    (lesson false).teaches false outcome ∧
    declines (lesson false) false price (d.date 2) outcome larger ∧
    ¬ declines (lesson false) false price (d.date 2) outcome smaller := by
  have topic (w) : (lesson false).question w ↔
      account.exerts w (ideas.idea (circuit.source 6)) (ideas.idea 6) := by
    change signal w ↔ pattern w.2 ∧ (14 = 11 ∨ 14 = 13 ∨ 14 = 14 ∧ w.2 = .recall)
    exact ⟨fun yes => ⟨.inl yes,.inr (.inr ⟨rfl,yes⟩)⟩,
      fun hit => ((hit.2.resolve_left (by decide)).resolve_left (by decide)).2⟩
  have read : PartII.Determines ((lesson false).received false) (RationalSources.readings
      (lesson false).stock) := by
    intro w v eq
    funext _
    exact congrArg Prod.snd eq
  have actual : price (d.date 2) = smaller := by simp [price,(passage false).2.1]
  have other : price (d.date 3) = larger := by simp [price,(passage false).2.2.1]
  have meaning (w) (on : (lesson false).question w) : price w ≤ smaller := by
    change signal w at on
    simp [price,on]
  obtain ⟨lt,drop,unknown,_,_,start,issued,teach,close,criterion⟩ :=
    decliningGifts loveGift.1.turn (known.report 1) (known.report 2) rfl rfl (claim true)
      ground hope (lesson false) false price (fun _ => reason) (.read ()) topic
      (JudgingDesireTests.trial true) ConsciousValueTests.knows (PromotingActionTests.ready true)
      (JudgingDesireTests.laws true false) rfl read actual other meaning
  have survives := criterion _ (Nat.le_of_lt lt)
  rw [actual] at survives
  rw [other] at close
  rw [actual,other] at lt
  obtain ⟨passive,doubt⟩ := unknown estimate rfl rfl
  exact ⟨ReturnedJoyTests.twoReturns.2.1,ReturnedJoyTests.twoReturns.2.2.1,
    lt,drop,passive,doubt,start,issued,teach,close,mt survives.mp (Nat.lt_irrefl _)⟩

/-- Failure to reach the very person concerned: the same
attempt begins but the conditional offer survives. -/
theorem muted :
    Starts (claim true) plan 4 ∧ ¬ (lesson true).teaches true outcome ∧
    offers (lesson true) true price (d.date 2) outcome larger true ∧
    ¬ declines (lesson true) true price (d.date 2) outcome larger := by
  have still : offers (lesson true) true price (d.date 2) outcome larger true :=
    ⟨d.date 3,by simp [SharingUnderstanding.Lesson.offered,lesson,d,stage],
      by simp [price,(passage true).2.2.1]⟩
  exact ⟨(passage true).2.2.2.2.1,mt (heard true true).mp (by decide),still,
    fun changed => changed.2 still⟩

/-- The honest explanation can be read by one listener and
also be used as the message for *zero* appreciation in another
interpretation. The latter is III.42's costly signal. -/
def reading (msg : Prop) : Fin 3 := if msg then 0 else 2

theorem offence :
    let msg := (lesson false).send false (RationalSources.readings (lesson false).stock (d.date 2))
    declines (lesson false) false price (d.date 2) outcome larger ∧
    (known.report 1).returned plan 4 (known.names 1) ∧
    known.excludesJoy (reading msg) plan 4 ∧
    moreWays (mind 4) (mind 2) ∧ new (mind 4) (mind 2) 16 ∧
    (let code := fun z k : Nat => z = 4 ∧ k = 0
     let news := known.contrary (reading msg) plan 4 code 2
     Imagery.veto d 1 news 2 2 ∧ mind 2 16 ∧ ∀ n, ¬ moreWays (mind 2) (mind n)) := by
  intro msg
  have on : msg := (passage false).2.1
  have bad := UngratefulResponseTests.received
  have ok := UngratefulResponseTests.costless
  rw [show reading msg = 0 by simp [reading,on]]
  exact ⟨disclosure.2.2.2.2.2.2.2.2.2.1,disclosure.1,bad.2.1,
    bad.2.2.2.2.1,bad.2.2.2.2.2.1,ok.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2.2⟩

end

open AgreeingPowerTests (network pair cycle necessary alternatives)

/-- 4 can lose the offer from 3 and still be supplied if 5
is available. Without 5 every viable choice requires taking it. -/
theorem help :
    (∀ take, viable network (pair 3 4) 3 4 take → take = true) ∧
    viable network (fun z => pair 3 4 z ∨ pair 4 5 z) 3 4 false := by
  have need := (necessity (giver := 3) (receiver := 4) (cycle 3 (.inl rfl)) (.inr rfl)).2
  obtain ⟨_,_,_,⟨group,sub,mem,works⟩,_⟩ := AgreeingPowerTests.alternatives
  refine ⟨need.mpr ?_,⟨group,fun z hit => (sub z hit).1,mem,works,
    fun hit => ((sub 3 hit).2 rfl).elim⟩⟩
  rintro ⟨g,inPair,keep,supply⟩
  have key : g 3 := necessary (show pair 3 4 3 from .inl rfl) g
    (fun z hit => (inPair z hit).1) ⟨4,keep⟩ supply
  exact (inPair _ key).2 rfl

/-- A forecast ending the offer can conflict with survival.
If 3 is the sole help, a viable arrangement needs the offer
kept open. With 5 available, the forecast can be carried out. -/
theorem caution :
    (∀ take, viable network (pair 3 4) 3 4 take →
      ¬ (take = true → offers (lesson false) false price (d.date 2) outcome larger true)) ∧
    ∃ take, viable network (fun z => pair 3 4 z ∨ pair 4 5 z) 3 4 take ∧
      (take = true → offers (lesson false) false price (d.date 2) outcome larger true) := by
  have close := disclosure.2.2.2.2.2.2.2.2.2.1.2
  exact ⟨fun take works clear => close (clear (help.1 take works)),
    false,help.2,fun impossible => (Bool.false_ne_true impossible).elim⟩

end Ethica.Proofs.IV.DecliningGiftsTests
