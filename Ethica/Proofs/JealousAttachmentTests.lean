import Ethica.Proofs.JealousAttachment
import Ethica.Proofs.RivalryTests
import Ethica.Proofs.ReturnedJoyTests

namespace Ethica.Proofs.III.JealousAttachmentTests

open I II Coactivation PartIII HelpfulImageTests PreservingLoveTests
open RivalryTests JealousAttachment SharedTransition PromotingAction
open PromotingActionTests (plan)
open ApprovalEffortTests (regard sole)

noncomputable section

theorem earlierLove : Prior positive := by
  refine ⟨originalLove,need,power 0,power 1,power 2,?_,useAgain,?_⟩
  · intro b check diff
    rw [check.resolve_right diff]
    exact ⟨rfl,by decide⟩
  intro z ev has
  rw [carrierOnly 2 (by decide) z ev has]
  exact HelpfulImageTests.isolated 2 (by decide)

/-- Exclusive precedence is frustrated both by a tie and by
a higher report. The response through 14 is tested on day 3. -/
theorem tied (k) (matchRank : 1 ≤ k) :
    Rivalry.Comparison viewer positive negative (precedence viewer 1 k) 14 := by
  refine ⟨compared.fromGain,?_,compared.rest⟩
  exact iff_of_false (fun yes => place.blocks viewer.distinct single (compared.supplier.mp yes).2)
    (fun yes => (obstacle viewer 1 k).mpr matchRank yes.2)

/-- Condition 8 is the invitation signed by the beloved. In
the second forecast 9, arranged independently, can suffice. -/
def offer (extra : Bool) : Offer Nat where
  grants req k := k = 1 ∧ (req = (· = 8) ∨ extra = true ∧ req = (· = 9))
  present v := v = 8 ∨ v = 9
  byWhom v := if v = 8 then some 2 else none

theorem offered (extra) : (offer extra).possible (offer extra).present 1 :=
  ⟨_,1,⟨rfl,.inl rfl⟩,Nat.le_refl _,fun _ key => .inl key⟩

theorem depends (extra) : (offer extra).depends 2 1 ↔ extra = false := by
  constructor
  · intro no
    cases extra
    · rfl
    exact False.elim (no ⟨(· = 9),1,⟨rfl,.inr ⟨rfl,rfl⟩⟩,Nat.le_refl _,
      by rintro _ rfl; exact ⟨.inr rfl,by decide⟩⟩)
  rintro rfl
  apply ((offer false).necessary 2 1).mpr
  rintro _ _ ⟨_,rfl|⟨bad,_⟩⟩ _ _
  · exact ⟨8,rfl,rfl⟩
  contradiction

def pairAt (date : Nat) (_ : Bool) := date = 1
def trace := imprint pairAt
def signs (date : Nat) := d.date date = (true,Scene.idle)
def read (level k : Nat) := if k ≤ level then 3 else 2

theorem graded {Y : Type} {y : Y → Prop} {l : Nat} (cap : Capacity y l)
    (tests : List Nat) : Graded signs 3 2 tests y (read l) := by
  constructor
  · intro k _
    unfold read
    split <;> simp
  intro k _
  rw [fitsIffCount cap]
  have off : ¬ signs 2 := by simp [signs,d,stage]
  have on : signs 3 := rfl
  by_cases yes : k ≤ l <;> simp [read,yes,on,off]

abbrev answer := response (d := d) (r := account) (panel := panel) (a := 6)
abbrev upset (extra : Bool) (depth : Nat) := anger viewer negative (offer extra) 1 (trace depth) 3

theorem fullResult (extra depth tests) :
    reinforcement viewer ∧
    (SharedPreference.episode viewer viewer.names).love 2 () ∧
    positive.aim ∧ Begins positive plan ∧ negative.feels ∧
    ((upset extra depth).hate true () ∧ (upset extra depth).hate false () ∧
      answer tests (read (finish viewer)) < answer tests (read (start viewer)) ↔
      extra = false ∧ 2 ≤ depth ∧ crosses tests (start viewer) (finish viewer)) := by
  have initial := graded (viewer.pictured.body.a.countBody (viewer.pictured.body.state
    (fun _ => False))) tests
  have finalReport := graded (viewer.pictured.body.a.countBody (viewer.pictured.body.state
    (FellowFeeling.shown viewer.frame viewer.mark viewer.feeling))) tests
  obtain ⟨_,_,stronger,love,aim,starts,hurt,iff⟩ :=
    III.p35 viewer positive negative plan ground reg (regard true)
      (SharedPreferenceTests.named true) earlierLove (PromotingActionTests.ready true)
      (by decide : 0 < 1) (Nat.le_refl _) (tied 1 (Nat.le_refl _)) (sole false)
      (offer extra) (offered extra) (trace depth) 3 (show signs 3 from rfl)
      (show ¬ signs 2 from by simp [signs,d,stage]) initial finalReport
  refine ⟨stronger,love,aim,starts,hurt,iff.trans ?_⟩
  have kept : (trace depth).imaged 3 false true ↔ 2 ≤ depth :=
    (imprintIff _ _ _ _ _).trans (and_iff_left ⟨1,by decide,rfl,rfl⟩)
  rw [depends,kept]

theorem result (extra depth tests) :
    (SharedPreference.episode viewer viewer.names).love 2 () ∧
    positive.aim ∧ Begins positive plan ∧ negative.feels ∧
    ((upset extra depth).hate true () ∧ (upset extra depth).hate false () ∧
      answer tests (read (finish viewer)) < answer tests (read (start viewer)) ↔
      extra = false ∧ 2 ≤ depth ∧ crosses tests (start viewer) (finish viewer)) :=
  (fullResult extra depth tests).2

def questions := [finish viewer]

theorem tie :
    (SharedPreference.episode viewer viewer.names).love 2 () ∧
    (upset false 2).hate true () ∧ (upset false 2).hate false () ∧
    answer questions (read (finish viewer)) < answer questions (read (start viewer)) := by
  have up : start viewer < finish viewer := (viewer.pictured.body.direction _).1.mp (regard true)
  have both := result false 2 questions
  exact ⟨both.1,both.2.2.2.2.mpr ⟨rfl,Nat.le_refl _,_,.head _,up,Nat.le_refl _⟩⟩

open SharedPreferenceTests (record first after separate preserved redundant)

/-- Keep the jealousy fixed and vary the marks needed to recall
the rival's agreement. The tie can hurt even when the added
reminder does no independent work. -/
theorem twoMemories :
    (upset false 2).hate true () ∧ (upset false 2).hate false () ∧
    (record false).firmer (first true true) (after true true true) ∧
    ¬ (record true).firmer (first true true) (after true true true) := by
  have extra := (fullResult false 2 questions).1 (record false) (first true true) 1
  exact ⟨tie.2.1,tie.2.2.1,extra.mpr ⟨preserved false 1 (by decide),
    separate _ (fun _ => by simp [first])⟩,(redundant true).2.2.2.2⟩

/-- Neither failure erases the loss itself. Altering the
available explanations affects one attachment. Weak inscription
of the earlier joint impression affects the other. -/
theorem separated :
    negative.feels ∧
    ¬ (upset true 2).hate true () ∧ (upset true 2).hate false () ∧
    (upset false 1).hate true () ∧ ¬ (upset false 1).hate false () := by
  have loss := (result false 2 questions).2.2.2.1
  have one := credit viewer negative (offer true) 1 (trace 2) 3
  have two := credit viewer negative (offer false) 1 (trace 1) 3
  exact ⟨loss,fun hate => (by decide : true ≠ false)
    ((depends true).mp (one.1.mp hate).2.2),
    one.2.mpr ⟨loss,imprintReplay pairAt (by decide : 1 < 3) rfl (by decide : 2 ≤ 2) _ rfl⟩,
    two.1.mpr ⟨loss,offered false,(depends false).mpr rfl⟩,
    fun hate => (by decide : ¬ 2 ≤ 1) ((imprintIff _ _ _ _ _).mp (two.2.mp hate).2).1⟩

theorem insensitive :
    (upset false 2).hate true () ∧ (upset false 2).hate false () ∧
    ¬ answer [0] (read (finish viewer)) < answer [0] (read (start viewer)) := by
  refine ⟨tie.2.1,tie.2.2.1,?_⟩
  intro hurt
  obtain ⟨k,mem,less,_⟩ :=
    ((result false 2 [0]).2.2.2.2.mp ⟨tie.2.1,tie.2.2.1,hurt⟩).2.2
  have eq : k = 0 := by simpa using mem
  omega

open ReturnedJoyTests (report twoReturns origin endAt happy)

/-- The two actual reports of III.34 give different joys of
self-appraisal. Asking about the first level only loses the
same exercise either way. Asking about the second separates them. -/
theorem measure :
    let loss := (result false 2 questions).2.2.2.1
    (report 0 1).glory plan 4 < (report 0 2).glory plan 4 ∧
    ¬ deprived negative loss [1] 0 1 < deprived negative loss [1] 0 2 ∧
    deprived negative loss [1,2] 0 1 < deprived negative loss [1,2] 0 2 := by
  intro loss
  obtain ⟨_,_,_,one,two,_,more,_⟩ := twoReturns
  have compare := JealousAttachment.strength negative loss (report 0 1) (report 0 2) plan 4
    ⟨(origin _ _).trans (origin _ _).symm,rfl,rfl⟩ one two (happy _ _ (by decide))
  simp only [origin,endAt,more,true_and] at compare
  refine ⟨more,mt (compare [1]).mp ?_,(compare [1,2]).mpr ⟨2,by simp,by decide,by decide⟩⟩
  rintro ⟨k,mem,less,_⟩
  have eq : k = 1 := by simpa using mem
  omega

end
end Ethica.Proofs.III.JealousAttachmentTests
