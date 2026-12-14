import Ethica.Proofs.HatredByAffection
import Ethica.Proofs.ReciprocatedHatredTests
import Ethica.Proofs.SharedTransitionTests

namespace Ethica.Proofs.III.HatredByAffectionTests

open I II PartIII Affect FellowFeeling PowerVariation HelpfulImageTests HinderingImageTests
open SharedTransition SharedTransitionTests PreservingLoveTests SupportForImagesTests
open ReciprocatedHatred ReciprocatedHatredTests HatredByAffection

noncomputable section

abbrev inner := hear false
abbrev story := reading false 1
abbrev viewer := ReturnedJoyTests.constitution false 1 0
abbrev Scene := SceneFor inner
abbrev now : Scene := some story.scene

/-- The lover calls the beloved 2 and the sender 9. The same
roles within the represented episode are 3 and 1 respectively. -/
def assign (z : Nat) := if z = 1 then 9 else if z = 3 then 2 else 0
def notes (z : Nat) := z = 3

theorem beloved : viewer.alike inner.own :=
  ⟨ReturnedJoyTests.matchRules false true _ _,ReturnedJoyTests.matchRules true false _ _⟩
theorem sender : viewer.alike inner.pictured :=
  ⟨ReturnedJoyTests.matchRules false false _ _,ReturnedJoyTests.matchRules false false _ _⟩

theorem sight : (witnessed inner viewer notes).hate (3 : Nat) () :=
  ⟨sign false,(3 : Nat),rfl,rfl⟩

theorem notRecognized :
    (witnessed inner viewer notes).hate (3 : Nat) () ∧
    ¬ (incoming inner (recognized (fun _ => ()) notes)).hate (3 : Nat) () := by
  refine ⟨sight,?_⟩
  intro seen
  have missing := (target viewer sender sight (fun _ => ())).mp seen (1 : Nat) rfl
  exact (by decide : (1:Nat) ≠ 3) (missing.mp rfl)

abbrev tally := count story viewer

theorem totals :
    tally none = 1 ∧ tally now = 0 ∧
    tally ((picture inner).without now (1 : Nat)) = 1 := by
  have start : tally none = 1 := ReturnedJoyTests.origin 1 0
  have drop : tally now < tally none := (loss story viewer beloved).mp returned.2.2.2.1
  have gone : HatredByAffection.signs story ((picture inner).without now (1 : Nat)) = fun _ => False := by
    funext k
    apply propext
    refine iff_false_intro ?_
    rintro ⟨row,⟨_,rfl|rfl⟩,all⟩ <;> exact (all _ rfl).2 rfl
  refine ⟨start,by omega,?_⟩
  unfold tally count
  rw [gone]
  exact start

abbrev testsAt (s : Scene) := read (tally s)

def reply {M : Type} (a : Nat) (tests : List Nat) (name : Scene → M) :=
  HatredByAffection.translate (u := inner) assign
    ((picture inner).context (fun v => exercised mind (ideas.idea a) tests (testsAt v)) name)

/-- The full III.21 trials are shared across all three tests.
Only the questions and the retained description will vary. -/
theorem chain {M : Type} (tests : List Nat) (name : Scene → M) :
    loves ∧ story.reply.hate (1 : Nat) () ∧ work 2 ∧
    ∃ a, new (mind 4) (mind 2) (ideas.idea a) ∧
    ((reply a tests name).sadness now ↔ crosses tests 0 1) ∧
    ((reply a tests name).hate 9 now ↔ resolve story viewer tests name) := by
  obtain ⟨_,_,stop,_⟩ := RecallReliefTests.fulfilled
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨_,hates,effort,a,change,sad,iff⟩ :=
    III.p45 ground op reg originalLove ⟨need,power 0,power 1,
      (by decide : 1 ≤ 2),common,
      ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩,PreservingLoveTests.clear,
      useAgain,power _,(by
        intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated _ (by decide))⟩ display (HelpfulImageTests.dated _) SupportForImagesTests.laws
      within ⟨joint,minimal,stop,(fun a added => shortage a added.1.1),(by
        intro a added z ev origin
        rw [newOnly a added,carrierOnly 2 (by decide) z ev origin]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)⟩
      story (memory false) viewer sender beloved assign rfl (by
        change ∀ y : Nat, assign y = assign 1 → y = 1
        intro y
        simp [assign]
        grind)
      sight (code := id) (by rintro _ (rfl : _ = _); rfl)
      (innocent false 1) (ReciprocatedHatredTests.dated false) (cover _ _ (.inl rfl))
      (meet false) tests name (trial := testsAt) (fun s => graded _ (capacity story viewer s))
  refine ⟨originalLove,hates,effort,a,change,?_,iff⟩
  rw [← totals.1,← totals.2.1]
  exact sad

abbrev brief := record story viewer

theorem recognizedSender :
    loves ∧ story.reply.hate (1 : Nat) () ∧ work 2 ∧
    ∃ a, new (mind 4) (mind 2) (ideas.idea a) ∧ (reply a [1] brief).hate 9 now := by
  obtain ⟨love,back,effort,a,change,_,iff⟩ := chain [1] brief
  have known : Profiles.Settled brief (record story viewer) now := fun _ => id
  refine ⟨love,back,effort,a,change,iff.mpr ((enough story viewer beloved back [1] known).mpr ?_)⟩
  change crosses [1] (tally now) (tally none)
  rw [totals.1,totals.2.1]
  exact ⟨1,.head _,by decide,by decide⟩

/-- Even when the beloved returns hatred and the lover registers
the loss, a description silent about the actor blocks blame. -/
theorem anonymous :
    story.reply.hate (1 : Nat) () ∧
    ∃ a, new (mind 4) (mind 2) (ideas.idea a) ∧
      (reply a [1] (fun _ => ())).sadness now ∧
      ¬ (reply a [1] (fun _ => ())).hate 9 now := by
  obtain ⟨_,back,_,a,change,sad,iff⟩ := chain [1] (fun _ => ())
  refine ⟨back,a,change,sad.mpr ⟨1,.head _,by decide,by decide⟩,?_⟩
  intro hate
  have no := (iff.mp hate).1 none rfl
  obtain ⟨_,⟨_,bad,_⟩,_⟩ := no.mp
    ⟨false,credited story viewer beloved returned.2.2.2.2⟩
  contradiction

theorem invisible :
    story.reply.hate (1 : Nat) () ∧
    ∃ a, new (mind 4) (mind 2) (ideas.idea a) ∧
      ¬ (reply a [2] id).sadness now ∧ ¬ (reply a [2] id).hate 9 now := by
  obtain ⟨_,back,_,a,change,sad,_⟩ := chain [2] id
  have none : ¬ crosses [2] 0 1 := by
    rintro ⟨k,mem,_,le⟩
    obtain rfl := List.mem_singleton.mp mem
    contradiction
  exact ⟨back,a,change,mt sad.mp none,fun yes => none (sad.mp yes.1)⟩

/-- The lover can respond to the measured loss even when the
beloved takes the entire blame for it. -/
theorem selfBlame :
    (witnessed inner viewer notes).hate (3 : Nat) () ∧
    ¬ (ownDeed false).unearned (memory false) false ∧
    ¬ (ownDeed false).reply.hate (1 : Nat) () ∧
    score [1] (count (ownDeed false) viewer (some (ownDeed false).scene)) <
      score [1] (count (ownDeed false) viewer none) := by
  refine ⟨sight,(selfCredit false).2.2.1,(selfCredit false).2.2.2,?_⟩
  have less := (loss (ownDeed false) viewer beloved).mp returned.2.2.2.1
  have start : count (ownDeed false) viewer none = 1 := totals.1
  have last : count (ownDeed false) viewer (some (ownDeed false).scene) = 0 := by omega
  rw [start,last,value,value]
  decide

end
end Ethica.Proofs.III.HatredByAffectionTests
