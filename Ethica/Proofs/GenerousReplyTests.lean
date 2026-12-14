import Ethica.Proofs.GenerousReply
import Ethica.Proofs.SharingUnderstandingTests
import Ethica.Proofs.RestoredLoveTests

namespace Ethica.Proofs.IV.GenerousReplyTests

open I II III III.PowerVariation III.HelpfulImageTests III.FavouredBeliefTests
open III.PromotingAction III.PromotingActionTests III.HatredExchange III.StrengthOfDesire
open III.HatredExchangeTests (code remedy help harm result)
open III.StrengthOfDesireTests (circuit good mental2 mental3 sameObject at2 at3)
open SharingUnderstandingTests GenerousReply

noncomputable section
open Classical

abbrev old := Circuit.body d account panel 2
abbrev rest := Circuit.body d account panel 3

/-- The sender is 1 locally and 2 in the hearer's frame. The
same frame is instantiated twice with exchanged names. The
hearer lost activity 6. Its remedy requires 7 or 9. -/

def menu (together universal : Bool) : Menu Nat Bool where
  rules p := if p ∨ universal = true then remedy true else remedy false
  means z := if z then help together else (· = 9)

private theorem missing : old 6 ∧ ¬ rest 6 :=
  ⟨(at2 _).mpr (.inr rfl),mt (at3 _).mp (by decide)⟩

private theorem nine (b : Bool) :
    serves (remedy b) (Circuit.body d account panel 2) (Circuit.body d account panel 3) (· = 9) ↔ b = false := by
  constructor
  · intro ok
    obtain ⟨_,⟨_,rfl⟩,all⟩ := ok 6 missing.1 missing.2
    have eq : (if b then 7 else 9 : Nat) = 9 := all _ rfl
    cases b <;> simp_all
  rintro rfl e yes no
  have eq := ((at2 e).mp yes).resolve_left (mt (at3 e).mpr no)
  exact ⟨_,⟨eq,rfl⟩,fun _ => id⟩

theorem choice (together universal z : Bool) (p : Prop) :
    works (menu together universal) old rest p z ↔
      (z = true ↔ p ∨ universal = true) := by
  classical
  unfold works menu
  by_cases hit : p ∨ universal = true
  · cases z <;> simp [hit,nine,HatredExchangeTests.available,old,rest]
  cases z <;> simp [hit,nine,HatredExchangeTests.available,old,rest]

private theorem possible (together universal : Bool) (p : Prop) :
    ∃ z, works (menu together universal) old rest p z := by
  classical
  exact ⟨decide (p ∨ universal = true),(choice _ _ _ _).mpr (by simp)⟩

theorem single (together universal : Bool) :
    common (menu together universal) old rest ↔ universal = true := by
  constructor
  · rintro ⟨z,yes,no⟩
    exact (((choice _ _ _ _).mp no).mp (((choice _ _ _ _).mp yes).mpr
      (.inl trivial))).resolve_left id
  rintro rfl
  exact ⟨true,(choice _ _ _ _).mpr (by simp),(choice _ _ _ _).mpr (by simp)⟩

/-- Without changing either party's loss or gain, mute the channel
or let the same control work under both circumstances. -/
theorem attempt (mute together universal : Bool) :
    (state d account panel 2 3).hate 2 () ∧ DirectValue.improves (day 3) (day 2) panel ∧
    (state d account panel (claim true).base (claim true).date).love 2 () ∧
    II.ConsequentIdeas.Reason (d.during 2) signal ∧ (claim true).aim ∧
    Starts (claim true) plan 4 ∧ JudgingDesire.command (claim true) 4 ∧
    (makesDifference (menu together universal) old rest (lesson mute) true (plan.forecast 2 4) ↔
      mute = false ∧ universal = false) := by
  have topic : ∀ w, (lesson mute).question w ↔ account.exerts w 14 16 := by
    intro w
    change signal w ↔ pattern w.2 ∧ (14 = 11 ∨ 14 = 13 ∨ 14 = 14 ∧ w.2 = .recall)
    exact ⟨fun yes => ⟨.inl yes,.inr (.inr ⟨rfl,yes⟩)⟩,
      fun hit => ((hit.2.resolve_left (by decide)).resolve_left (by decide)).2⟩
  obtain ⟨_,bad,_,love,clear,want,start,command,key⟩ :=
    p46 (o := o) (x := 2) code rfl (by decide) (good 2 (by decide)) (good 3 (by decide))
      sameObject.2.2.1 (JudgingDesireTests.trial true) JudgingDesireTests.sourceAnalysis mental3 mental2 mental2 mental3
      (ready true) (JudgingDesireTests.laws true false) (lesson mute) (fun _ => true)
      (fun _ => reason) (.read ()) topic _ (possible together universal)
  have reach : (lesson mute).reaches true ↔ mute = false := by
    rw [← ((passage mute).2.2.2.2.2.2 true).1,heard]
    simp
  exact ⟨sameObject.2.2.1,bad,love,clear,want,start,command,
    key.trans (and_congr reach ((not_congr (single _ _)).trans (by cases universal <;> decide)))⟩

/-- The issue is observed, the right control can be chosen, and
the hearer returns the love. A tie still prevents restoration. -/
theorem deployment (together : Bool) :
    Starts (claim true) plan 4 ∧
    makesDifference (menu together false) old rest (lesson false) true (plan.forecast 2 4) ∧
    works (menu together false) old rest (signal (d.date 2)) true ∧
    HatredExchangeTests.joint.reply.love HatredExchangeTests.audience.spectator () ∧
    (¬ moreWays (Circuit.body d account panel (result together true)) old ↔
      moreWays (harm together) (help together)) ∧
    (¬ (state d account panel 2 (result together true)).hate 2 () ↔ together = false) := by
  obtain ⟨_,_,_,_,_,start,_,key⟩ := attempt false together false
  obtain ⟨back,fixed⟩ := HatredExchangeTests.friendly together true
  have signalOn : signal (d.date 2) := rfl
  have right := (choice together false true (signal (d.date 2))).mpr
    (iff_of_true rfl (.inl signalOn))
  have trials : Restoration HatredExchangeTests.joint
      ((menu together false).rules (signal (d.date 2))) old rest
      (harm together) ((menu together false).means true)
      (Circuit.body d account panel (result together true)) := by
    simp only [menu,signalOn,true_or,ite_true]
    exact HatredExchangeTests.applies together true
  have bounded : ∃ k, Capacity (Circuit.body d account panel (result together true)) k := by
    cases together
    · exact ⟨2,StrengthOfDesireTests.cap2⟩
    exact ⟨1,StrengthOfDesireTests.cap3⟩
  exact ⟨start,key.mpr ⟨rfl,rfl⟩,right,back,outcome _ _ _ trials ⟨6,missing⟩ bounded back right,
    fixed.trans (and_iff_left rfl)⟩

theorem contrast :
    (state d account panel 2 3).hate 2 () ∧
    properPart (lost d account panel 2 3) (lost d account panel 2 4) ∧
    (state d account panel 2 (result true true)).hate 2 () ∧
    ¬ (state d account panel 2 (result false true)).hate 2 () ∧
    (state d account panel 3 (result false true)).love 2 () ∧
    Starts (claim true) plan 4 := by
  have tied := (deployment true).2.2.2.2.2
  have gain := (deployment false).2.2.2.2.2
  exact ⟨sameObject.2.2.1,(HatredExchangeTests.hostile false).2.1,
    Classical.byContradiction (fun absent => (by decide : true ≠ false) (tied.mp absent)),
    gain.mpr rfl,RestoredLoveTests.complete.2.2.2.2.1,(deployment false).1⟩

end
end Ethica.Proofs.IV.GenerousReplyTests
