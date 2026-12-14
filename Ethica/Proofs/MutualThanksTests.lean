import Ethica.Proofs.MutualThanks
import Ethica.Proofs.SharingUnderstandingTests

namespace Ethica.Proofs.IV.MutualThanksTests

open I II III III.Sustaining II.ConsequentIdeas AgreeingPower MutualReason
open AgreeingPowerTests (pair)
open III.ExternalDestructionTests (start marked dated)
open MutualThanks SharingUnderstanding
open SharingUnderstandingTests (signal reason)
open III.HelpfulImageTests (d Scene o ideas panel account)
open III.StrengthOfDesireTests (circuit mental2 mental3)
open III.FavouredBeliefTests (claim)
open III.PromotingActionTests (plan)

/-- Extend the two adjacent activities of IV.35 to a chain of
three. Participants 4 and 5 supply one another. Each may also
need a different partner, respectively 3 and 6. -/
def net : Scope DurationKnowledgeTests.frame Nat := { marked with
  via := fun x y => marked.via x y ∨ (3 ≤ x ∧ y = x+1) }

theorem datedNet : DatedLaws net := by
  refine ⟨dated.absolute,?_⟩
  rintro x _ (old|⟨lo,rfl⟩)
  · exact dated.transmits _ _ old
  intro v n
  simp [net,marked,show x ≠ 0 by omega,show ¬ x ≤ 2 by omega,show ¬ x+1 ≤ 2 by omega]

theorem teams (x : Nat) (lo : 3 ≤ x) : organized net (· = pair x (x+1)) := by
  rintro _ rfl
  constructor
  · rintro z (one|two) <;> subst z
    · exact ⟨x+1,.inr rfl,by omega,fun s => by have := Witness.only s; omega,
        .inl ⟨by omega,by simp [show ¬ x ≤ 2 by omega]⟩,.inr ⟨by omega,.inl rfl⟩⟩
    exact ⟨x,.inl rfl,by omega,fun s => by have := Witness.only s; omega,
      .inr ⟨lo,rfl⟩,.inr ⟨by omega,.inr (.inl rfl)⟩⟩
  rintro z mem group sub ⟨a,here⟩ works
  obtain ⟨b,on,edge⟩ := works a here
  have one := sub a here
  have two := sub b on
  have ne := edge.1
  unfold pair at one two mem
  rcases one with rfl|rfl <;> rcases two with rfl|rfl <;>
    rcases mem with rfl|rfl <;> first | assumption | exact (ne rfl).elim

def party (a : Bool) := if a then 4 else 5

theorem both : shared net (party true) (party false) := by
  obtain ⟨ok,needed⟩ := teams 4 (by decide) _ rfl
  exact ⟨_,ok,.inl rfl,.inr rfl,needed _ (.inl rfl),needed _ (.inr rfl)⟩

open Classical in
noncomputable def pool (x : Nat) (p : Prop) : (Nat → Prop) → Prop :=
  (· = if p then pair x (x+1) else pair (x-1) x)

/-- Allowing the participant to supply their own service gives
one common option. Otherwise the alternatives are disjoint. -/
noncomputable def need (a self : Bool) : Need net (party a) where
  pool := pool (party a)
  allowed z := self = true ∨ z ≠ party a
  works := by
    intro p
    have lo : 4 ≤ party a := by cases a <;> decide
    unfold pool
    by_cases yes : p
    · simpa [yes] using teams (party a) (by omega)
    simpa [yes,show party a - 1 + 1 = party a by omega] using teams (party a-1) (by omega)
  possible := by
    intro p
    have lo : 4 ≤ party a := by cases a <;> decide
    by_cases yes : p
    · refine ⟨party a+1,.inr (by omega),?_⟩
      simp [pool,yes,pair]
    refine ⟨party a-1,.inr (by omega),?_⟩
    simp [pool,yes,pair]

theorem tied (a self : Bool) : (need a self).common ↔ self = true := by
  constructor
  · rintro ⟨z,ok|ne,all⟩
    · exact ok
    have up : pair (party a) (party a+1) z := all True _ (by simp [need,pool]) (.inl rfl)
    have down : pair (party a-1) (party a) z := all False _ (by simp [need,pool]) (.inr rfl)
    unfold pair at up down
    omega
  exact fun yes => ⟨party a,.inl yes,fun _ _ _ => id⟩

def packet (mute : Bool) : Lesson Nat Unit Prop Prop Unit Prop HelpfulImageTests.World where
  stock _ := signal
  question := signal
  prior _ _ := ()
  send _ message := if mute then False else message ()

theorem reaches (mute : Bool) (x : Nat) : (packet mute).reaches x ↔ mute = false := by
  have different : signal (d.date 2) ≠ signal (d.date 3) :=
    fun eq => (by decide : Scene.idle ≠ Scene.recall) (eq.mp rfl)
  cases mute
  · exact iff_of_true ⟨fun _ _ eq => congrArg Prod.snd eq,
      fun fixed => different (fixed _ _ rfl)⟩ rfl
  exact iff_of_false (fun yes => different (yes.1 _ _ rfl)) (by decide)

noncomputable def role (mute self a : Bool) : Reply net (party a) (party (!a)) where
  X := Nat
  Attr := Nat
  World := HelpfulImageTests.World
  View := HelpfulImageTests.World
  K := Unit
  Keys := Unit
  Fact := Prop
  Prior := Unit
  Msg := Prop
  f := HelpfulImageTests.frame
  i := ideas
  o := o
  d := d
  r := account
  panel := panel
  c := circuit
  target := 2
  act := 6
  names x := if x = 1 then party a else party (!a)
  self := rfl
  donor := rfl
  low := 3
  high := 2
  episode := claim true
  plan := plan
  lesson := packet mute
  need := need (!a) self

noncomputable def run (mute self a : Bool) : (role mute self a).Trial 1 2 where
  appraisal := JudgingDesireTests.trial true
  analysis := JudgingDesireTests.sourceAnalysis
  ready := PromotingActionTests.ready true
  law := JudgingDesireTests.laws true false
  first := mental3
  last := mental2
  source _ := reason
  proof := .read ()
  topic w := by
    change signal w ↔ account.exerts w 14 16
    change signal w ↔ HelpfulImageTests.pattern w.2 ∧
      (14 = 11 ∨ 14 = 13 ∨ 14 = 14 ∧ w.2 = .recall)
    exact ⟨fun yes => ⟨.inl yes,.inr (.inr ⟨rfl,yes⟩)⟩,
      fun hit => ((hit.2.resolve_left (by decide)).resolve_left (by decide)).2⟩

/-- A recorded loving movement in both cases. Failure to repay
in the tested sense can come from the lesson or the menu. -/
theorem exchange (mute self : Bool) :
    (∀ a, helps net (party (!a)) (party a) 0 start ∧
      (SoughtRelief.feeling d (HelpfulImage.atTime d 0) account panel 2).love 2 () ∧
      PromotingAction.Starts (claim true) plan 4) ∧
    ((∀ a, (role mute self a).thanks start) ↔ mute = false ∧ self = false) := by
  obtain ⟨bothWays,iff⟩ := mutualThanks party (by decide) datedNet (w := start)
    (.inr ⟨rfl,by decide⟩) both (role mute self) (by decide : 1 < 2) (run mute self)
  constructor
  · intro a
    obtain ⟨_,love,_,act,_⟩ := (role mute self a).effort (by decide : 1 < 2) (run mute self a)
    exact ⟨(bothWays a).2.1,love,act⟩
  rw [iff]
  change (∀ a : Bool, (packet mute).reaches (party (!a)) ∧ ¬ (need (!a) self).common) ↔ _
  simp only [reaches,tied]
  cases self <;> simp

/-- The forecast can be correct as a conditional without any
message arriving. A viewer who does not see the distinction
has no rational route to it even with the useful offer. -/
def waiting : Observer ideas HelpfulImageTests.World :=
  { d.during 2 with view := fun _ _ => d.date 2 }

theorem reception (a : Bool) :
    (role false false a).thanks start ∧
    Reason (d.during 2) (packet false).question ∧
    ¬ Reason waiting (packet false).question := by
  have answer := (exchange false false).2.mpr ⟨rfl,rfl⟩ a
  refine ⟨answer,(role false false a).learned (d.during 2) answer ?_,?_⟩
  · intro j
    have route : Reason (d.during 2) (fun w => ((),some (signal w))) :=
      .infer (fun _ : Unit => signal) (fun facts => ((),some (facts ()))) (fun _ => reason)
    change Reason (d.during 2) ((packet false).offered (party (!a)) (plan.forecast 2 4 true) j)
    have on : plan.forecast 2 4 true := (PromotingActionTests.settings true).2.1.1
    unfold Lesson.offered
    simpa [on,packet,RationalSources.readings] using route
  intro route
  exact (by decide : Scene.idle ≠ Scene.recall) ((route.settled (d.date 3) rfl).mp rfl)

open RationalSources

/-- A prior distinction independent of the sender's rational
stock. The recipient can combine the two bits. -/
def separate : Lesson Nat Unit Prop Prop Bool Prop HelpfulImageTests.World where
  stock _ := signal
  question w := signal w ∧ w.1 = true
  prior _ w := w.1
  send _ message := message ()

noncomputable def splitRole (a : Bool) : Reply net (party a) (party (!a)) :=
  { role false false a with
    Prior := Bool
    lesson := separate }

/-- Retain the actual loving attempt and prior service. With
independent evidence the offer can meet the practical standard
without any inference of the joint answer from the sender's
given facts alone. This is outside the calibrated IV.37 trial. -/
theorem sideInformation (a : Bool) :
    (splitRole a).thanks start ∧ ¬ From separate.stock separate.question := by
  obtain ⟨gift,love,aim,starts,issued,_⟩ := (exchange false false).2.mpr ⟨rfl,rfl⟩ a
  refine ⟨⟨gift,love,aim,starts,issued,?_,?_⟩,?_⟩
  · apply ((splitRole a).need.criterion _ _).mpr
    right
    change From (separate.offered (party (!a)) (plan.forecast 2 4 true)) separate.question
    have on : plan.forecast 2 4 true := (PromotingActionTests.settings true).2.1.1
    rw [separate.access (d.date 2)]
    refine .inr ⟨on,fun w v eq => ?_⟩
    exact congrArg (fun pair : Bool × Prop => pair.2 ∧ pair.1 = true) eq
  · intro yes
    have packet := (((splitRole a).need.criterion _ _).mp yes).resolve_left
      (mt (tied (!a) false).mp (by decide))
    change From (separate.offered (party (!a)) (plan.forecast 2 4 false)) separate.question at packet
    have no : ¬ plan.forecast 2 4 false := (PromotingActionTests.settings true).2.1.2
    have fixed := ((separate.access (d.date 2) _ _).mp packet).resolve_right (fun hit => no hit.1)
    exact (by decide : Scene.idle ≠ Scene.recall)
      (((fixed (d.date 2) (d.date 3) rfl).mp ⟨rfl,rfl⟩).1)
  rintro known
  obtain ⟨decode,law⟩ := factor.mp known
  have eq := (law (d.date 2)).symm.trans (law (false,Scene.recall))
  exact Bool.false_ne_true ((eq.mp ⟨rfl,rfl⟩).2)

end Ethica.Proofs.IV.MutualThanksTests
