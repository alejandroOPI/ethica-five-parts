import Ethica.Proofs.UngratefulResponse
import Ethica.Proofs.ReturnedJoyTests

namespace Ethica.Proofs.III.UngratefulResponseTests

open II PartIII Affect Imagery HelpfulImageTests PowerVariation HelpfulImage
open UngratefulResponse PreservingLoveTests PromotingAction
open RequitedLoveTests (bond booking tag)
open ReturnedJoyTests (report happy endAt origin twoReturns)
open ApprovalEffortTests (audience regard)
open FavouredBeliefTests (claim)
open PromotingActionTests (plan)

noncomputable section

/-- In the scene of III.33 the actual start and the forecast
of a reciprocal response concern operation 4. -/
theorem loveGift :
    Deed (audience true) (claim true) plan 4 ∧ bond.loves ∧ bond.attends ∧
    (RequitedLoveTests.response true).love (3 : Nat) true := by
  obtain ⟨v,act,old,aim,yes⟩ := fromLove (claim true) bond originalLove
    booking.2.1 (tag true) booking.2.2.2.2 (regard true)
  have eq : v = 4 := act.act.1
  subst v
  exact ⟨act,old,aim,yes⟩

/-- Zero, one or two exercises reported by the recipient.
The donor can be named or anonymous. A coarser signal makes
the zero indistinguishable from both positive reports. -/
def mail (signed precise : Bool) : Delivery (audience true) Bool (Fin 3) Nat where
  report s := report 0 s.val
  names _ := tag signed 4
  signal s := if precise then s.val else 0

abbrev known := mail true true
abbrev anonymous := mail false true
abbrev blurred := mail true false

theorem key (signed precise) (s : Fin 3) :
    ((mail signed precise).report s).code ((mail signed precise).report s).deed = plan.key 4 := rfl

theorem zero : ¬ seeks (known.report 0).heard.depicted := by
  intro yes
  have up : (report 0 0).start < (report 0 0).finish :=
    ((report 0 0).heard.pictured.body.direction _).1.mp yes
  rw [origin,endAt] at up
  exact Nat.lt_irrefl _ up

theorem negative : known.empty 0 plan 4 := by
  intro s eq warm
  have id : (0 : Fin 3) = s := Fin.ext eq
  subst s
  exact zero ((known.joy loveGift.1.turn _ (key _ _ _)).mp
    ((known.response loveGift.1.turn _ (key _ _ _)).mp warm).1)

theorem missed :
    ¬ (blurred.report 0).returned plan 4 (blurred.names 0) ∧
    ¬ blurred.empty 0 plan 4 ∧ ¬ blurred.excludesJoy 0 plan 4 := by
  have ok := twoReturns.2.2.1
  exact ⟨negative 0 rfl,fun no => no 2 rfl ok,fun no => no 2 rfl
    ((blurred.joy loveGift.1.turn 2 (key _ _ _)).mpr (happy 0 2 (by decide)))⟩

/-- Even decisive knowledge of the absence of return is not
enough. A recipient who missed the donor's name can be overjoyed.
The giver can still know it was their own deed. -/
theorem unsigned :
    anonymous.empty 2 plan 4 ∧ 0 < (anonymous.report 2).glory plan 4 ∧
    ¬ anonymous.excludesJoy 2 plan 4 := by
  have high := (anonymous.joy loveGift.1.turn 2 (key _ _ _)).mpr (happy 0 2 (by decide))
  refine ⟨?_,high,fun no => no 2 rfl high⟩
  intro s same warm
  obtain ⟨_,y,named,_⟩ := (anonymous.response loveGift.1.turn s (key _ _ _)).mp warm
  change (tag false 4 y).map id = some 3 at named
  simp [tag] at named

/-- In the imagery experiment 2 names the cause of the hoped
joy. The low and high reports refer to the earlier booking.
The numbers used in these two descriptions are local. -/
theorem hope : Anticipation (claim true) (known.report 1) (known.report 2) := by
  have matched : (report 0 1).comparable (report 0 2) :=
    ⟨(origin 0 1).trans (origin 0 2).symm,rfl,rfl⟩
  refine ⟨matched,happy _ _ (by decide : 0 < 1),happy _ _ (by decide : 0 < 2),
    twoReturns.2.2.2.2.2.1,need,power 0,power 1,?_,?_,?_,?_,hit⟩
  · intro _ a check _
    refine ⟨(),?_,?_⟩
    all_goals
      intro z ne
      rcases check with rfl|rfl <;>
        simp [atTime,d,claim,ideas,account,acts,stage] at ne ⊢ <;>
        grind [live]
  · intro _ a check _
    refine ⟨(),?_,?_⟩
    all_goals
      intro z ne
      rcases check with rfl|rfl <;>
        simp [atTime,d,claim,ideas,account,acts,stage] at ne ⊢ <;>
        grind [live]
  · change Capacity (bodily (day 0) account panel) (report 0 1).finish
    rw [endAt]
    exact ReturnedJoyTests.startOne
  change Capacity (bodily (day 1) account panel) (report 0 2).finish
  have same : bodily (day 1) account panel = bodily (day 2) account panel := by
    funext e
    rw [actionIff,actionIff]
    apply propext
    apply and_congr_right
    rintro (rfl|rfl) <;> simp [live,stage]
  rw [same,endAt]
  exact ReturnedJoyTests.finishTwo

def mark (z signal : Nat) := z = 7 ∧ signal = 0

abbrev contrary := known.contrary 0 plan 4 mark 2

theorem test : UngratefulResponse.Test (claim true) mark (known.signal 0) contrary 4 where
  later := by decide
  trace := ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩
  fresh := by
    rintro _ ev ⟨rfl,_⟩
    exact (by decide : Scene.recall ≠ Scene.fatigue) ev.2.2
  received := ⟨7,HinderingImageTests.vetoed.2.2.1,rfl,rfl⟩
  play := useAgain
  now := power 2
  control := by
    intro z ev has
    rw [carrierOnly 2 (by decide) z ev has]
    exact isolated _ (by decide)
  conflict := by
    intro a added
    obtain ⟨budget,tight⟩ := shortage a added.1.1
    exact ⟨budget,fun z ev sign => tight z ev ⟨sign.1.1,sign.2.1⟩⟩
  isolate := by
    intro a added z ev has
    rw [newOnly a added,carrierOnly 2 (by decide) z ev has]
    exact ((HinderingImageTests.matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2
  bounded := by
    refine ⟨0,CapacityTests.empty ?_⟩
    intro y yes
    obtain ⟨a,check,rfl⟩ := yes.1
    obtain ⟨_,act⟩ := yes.2
    exact PreservingLove.blocked ground reg HinderingImageTests.vetoed.2.2.2.2
      (shortage a check) (d.fidelity 4 a (occurs act))
  remains := by
    intro y yes
    obtain ⟨a,check,rfl⟩ := yes.1
    obtain ⟨_,act⟩ := yes.2
    exact False.elim (PreservingLove.blocked ground reg HinderingImageTests.vetoed.2.2.2.2
      (shortage a check) (d.fidelity 4 a (occurs act)))

theorem received :
    (report 0 1).glory plan 4 < (report 0 2).glory plan 4 ∧
    known.excludesJoy 0 plan 4 ∧ work 2 ∧
    ¬ presents d 1 (ImaginedAffection.signature ideas) contrary 1 3 4 2 ∧
    moreWays (mind 4) (mind 2) ∧ new (mind 4) (mind 2) 16 ∧
    decisive account (d.date 2) (d.date 4) 14 16 := by
  obtain ⟨_,_,glory,_,_,no,_,effort,absent,down,a,z,real,has,_,up,lost,use⟩ :=
    III.p42 loveGift.1 known 0 1 2 (key _ _) (claim true) ground reg
      hope (fun _ => True) ⟨trivial,trivial⟩ negative (fun _ _ _ => rfl) mark test
  have eq : a = 6 := by
    obtain ⟨b,check,same⟩ := lost.1.1
    have id : b = a := by simpa only [ideas.faithful] using congrArg ideas.object same
    subst b
    rcases check with rfl|yes
    · exact (up.2 ((correspondence ground need (power 0) _).mpr
        ⟨5,(actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩,rfl⟩)).elim
    exact yes
  subst a
  have val : z = 4 := carrierOnly 2 (by decide) z real.event has
  subst z
  exact ⟨glory,no,effort,absent,down,lost,use⟩

/-- Keep the very same message and interpretation. If the
message is encoded by mark 4 instead of mark 7, it can be
present on a trial that still exercises every tested thought. -/
theorem costless :
    let code := fun z k : Nat => z = 4 ∧ k = 0
    let news := known.contrary 0 plan 4 code 2
    known.empty 0 plan 4 ∧ veto d 1 news 2 2 ∧
    ¬ presents d 1 (ImaginedAffection.signature ideas) news 1 3 2 2 ∧
    work 2 ∧ account.exerts (d.date 2) 14 16 ∧ mind 2 16 ∧ ¬ PreservingLove.conflicts d account news 2 2 6 ∧
    ∀ n, ¬ moreWays (mind 2) (mind n) := by
  intro code news
  have absent := known.refused 0 loveGift.1.turn negative
    (fun _ _ => key _ _ _) (fun _ _ _ => rfl)
  have same : news = evidence := by
    funext z y
    exact propext ⟨fun yes => ⟨yes.1.1,yes.2.1⟩,
      fun yes => ⟨⟨yes.1,rfl⟩,yes.2,absent⟩⟩
  rw [same]
  exact ⟨negative,PreservingLoveTests.unimpeded.2.2⟩

end
end Ethica.Proofs.III.UngratefulResponseTests
