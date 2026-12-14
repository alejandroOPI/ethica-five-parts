import Ethica.Proofs.SharingUnderstanding
import Ethica.Proofs.MutualReasonTests
import Ethica.Proofs.CommonContentTests

namespace Ethica.Proofs.IV.SharingUnderstandingTests

open I II III II.CommonFeatures II.ConsequentIdeas II.BodilyDispositions
open III.HelpfulImageTests III.FavouredBeliefTests III.PromotingAction III.PromotingActionTests
open III.StrengthOfDesireTests (circuit good more43 more32 grow43 grow32 smallKeep both)
open SharingUnderstanding RationalSources

/-- Same person and dates. At the higher trial 1 and 4 are
jointly active toward 6. The contribution of 14 toward 16
reads this very condition. -/
def run : Trials (d.during 2) Nat where
  date := d.date
  actual := d.actual
  fidelity := d.fidelity
  event := d.event

theorem registered : run.Registered account 1 :=
  ⟨reg.laws,reg.felt,reg.vary⟩

theorem joint : contact run.event account run.date 2 1 4 6 := by
  refine ⟨⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩,
    by decide,_,Rule.fresh,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact ⟨rfl,.inl rfl⟩
  exact ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩

def signal (w : HelpfulImageTests.World) := w.2 = Scene.recall

def mark : Response account 1 4 6 (fun _ _ => False) (fun w _ => signal w) Prop where
  left := 1
  right := 4
  first := .inl rfl
  second := .inl rfl
  mix := fun a _ => a
  mark _ := True
  law := by
    rintro w ⟨req,law,_,member,active⟩
    have action : live w 4 ∧ (4 = 1 ∨ 4 = 3 ∨ 4 = 4 ∧ w.2 = .recall) := active 4 member
    exact (eq_true ((action.2.resolve_left (by decide)).resolve_left (by decide)).2).symm

theorem reason : Reason (d.during 2) signal := by
  have same : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => signal w) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have perceived := atObject run ground rfl rfl registered joint same
    (fun _ _ => ⟨trivial,trivial⟩) mark (fun _ _ eq => eq)
  exact .internal run rfl perceived

/-- Two listeners with different prior information. The
second receives a reversed signal, unless muted. -/
def lesson (mute : Bool) : Lesson Bool Unit Prop Prop Bool Prop HelpfulImageTests.World where
  stock _ := signal
  question := signal
  prior who w := who && w.1
  send who message := if who then (mute = false ∧ ¬ message ()) else message ()

theorem passage (mute : Bool) :
    Reason (d.during 2) signal ∧ signal (d.date 2) ∧ ¬ signal (d.date 3) ∧
    (claim true).aim ∧ Starts (claim true) plan 4 ∧ JudgingDesire.command (claim true) 4 ∧
    ∀ who, ((lesson mute).teaches who (plan.forecast 2 4) ↔ (lesson mute).reaches who) ∧
      ((lesson mute).prior who (d.date 2) = (lesson mute).prior who (d.date 3) →
        (PartII.Determines ((lesson mute).received who) (readings (lesson mute).stock) →
          (lesson mute).teaches who (plan.forecast 2 4)) ∧
        ((lesson mute).teaches who (plan.forecast 2 4) →
          (lesson mute).send who (readings (lesson mute).stock (d.date 2)) ≠
            (lesson mute).send who (readings (lesson mute).stock (d.date 3)))) := by
  refine p37 (lesson mute) (fun _ => reason) (.read ()) ?_
    (JudgingDesireTests.trial true) ConsciousValueTests.knows (PromotingActionTests.ready true)
    (JudgingDesireTests.laws true false)
  intro w
  change signal w ↔ pattern w.2 ∧ (14 = 11 ∨ 14 = 13 ∨ 14 = 14 ∧ w.2 = .recall)
  exact ⟨fun yes => ⟨.inl yes,.inr (.inr ⟨rfl,yes⟩)⟩,
    fun hit => ((hit.2.resolve_left (by decide)).resolve_left (by decide)).2⟩

theorem heard (mute who : Bool) :
    (lesson mute).teaches who (plan.forecast 2 4) ↔ who = false ∨ mute = false := by
  obtain ⟨read,needs⟩ := ((passage mute).2.2.2.2.2.2 who).2 rfl
  constructor
  · intro yes
    cases who <;> cases mute <;> simp
    exact needs yes (by simp [lesson])
  intro ok
  apply read
  intro w v same
  have eq := congrArg Prod.snd same
  funext j
  rcases ok with rfl|rfl
  · exact eq
  cases who
  · exact eq
  simp [Lesson.received,lesson,readings] at eq
  exact propext (by simpa [lesson,readings] using not_congr eq)

theorem audience : ∀ who, (lesson false).reaches who :=
  fun who => ((passage false).2.2.2.2.2.2 who).1.mp ((heard false who).mpr (.inr rfl))

/-- There are two further exercises in both arrangements.
The second can reuse the same projected teaching operation. -/
theorem degrees (shared : Bool) :
    let m := StrengthOfDesireTests.means shared
    Capacity (instructs (lesson false) circuit m 4 3) 1 ∧
    Capacity (instructs (lesson false) circuit m 4 2) (if shared then 1 else 2) ∧
    (∃ e, SharingUnderstanding.manifestation circuit 4 3 e) ∧
    (∃ e, SharingUnderstanding.manifestation circuit 4 2 e ∧ ¬ SharingUnderstanding.manifestation circuit 4 3 e) ∧
    (circuit.fresh m 4 3 2 true ↔ shared = false) := by
  let m := StrengthOfDesireTests.means shared
  have small : Capacity (instructs (lesson false) circuit m 4 3) 1 := by
    rw [means _ (d.date 2) audience]
    exact smallKeep shared
  have large : Capacity (instructs (lesson false) circuit m 4 2) (if shared then 1 else 2) := by
    rw [means _ (d.date 2) audience]
    exact both shared true
  obtain ⟨one,two,_,fresh⟩ := degree _ (d.date 2) audience m ConsciousValueTests.evidence
    (good 4 (by decide)) (good 3 (by decide)) (good 2 (by decide))
    more43 more32 grow43 grow32 small large
  exact ⟨small,large,one,two,fresh.symm.trans (by cases shared <;> decide)⟩

/-- Even full identification of the two readers from IV.36
cannot newly settle which common content they possess. -/
def profile : Lesson Unit Unit Bool (Nat → Nat → Prop) Unit Bool Bool where
  stock _ := id
  question s := UniversalKnowledge.understood (CommonContentTests.player s)
  prior _ _ := ()
  send _ message := message ()

theorem unchanged :
    PartII.Determines (profile.received ()) (readings profile.stock) ∧
    ¬ profile.reaches () :=
  ⟨fun _ _ eq => funext fun _ => congrArg Prod.snd eq,
    profile.fixed DurationKnowledgeTests.ground DurationKnowledgeTests.powers
      CommonContentTests.audience (fun _ => rfl) ()⟩

namespace Partners

open II.ExternalDurationTests III.ExternalDestructionTests
open MutualReason MutualReasonTests AgreeingPowerTests

def offer : Lesson Unit Unit Bool Prop Unit Bool W where
  stock := stock
  question w := better network (MutualReasonTests.pool w) 4 3 6
  prior _ _ := ()
  send _ message := message ()

theorem related :
    offer.question = fun w => better network (MutualReasonTests.pool w) 3 3 6 := by
  apply sameJudgment
  · intro w
    by_cases on : w.1 = true
    · have same : MutualReasonTests.pool w = MutualReasonTests.pool start := by funext g; simp [MutualReasonTests.pool,on]
      rw [same]
      exact arranged
    exact fun _ ok => (on ok.1).elim
  exact fun _ g ok => compatible.2.1 g ⟨rfl,ok.2⟩

/-- The learner's and teacher's activities differ. After
the projected encounter the learner can use the communicated
reading in a rational inference about the learner's own good. -/
theorem usable :
    Reason (viewer 3) offer.question ∧
    offer.teaches () (fun b => b = true) ∧
    Reason (viewer 2) (fun w => better network (MutualReasonTests.pool w) 3 3 6) ∧
    (∃ g, MutualReasonTests.pool start g ∧ g 4 ∧ ¬ g 3) := by
  have route : From offer.stock offer.question := MutualReason.infer source network 4 3 6
  have need : offer.reaches () := by
    refine offer.transmit route () (fun _ _ eq => funext fun _ => congrArg Prod.snd eq)
      (s := start) (z := (false,0)) rfl ?_
    intro eq
    have wrong : better network (MutualReasonTests.pool (false,0)) 4 3 6 := eq.mp compatible.1
    obtain ⟨g,hit,_⟩ := wrong.2
    exact Bool.false_ne_true hit.1.1.1
  have yes := (offer.test start () (fun b => b = true)).mpr
    ⟨⟨rfl,Bool.false_ne_true⟩,need⟩
  refine ⟨origin (base 3) route,yes,?_,compatible.2.2⟩
  rw [← related]
  apply offer.learns yes
  intro j
  have rule : offer.offered () (true = true) j = fun w => ((), some (stock () w)) := by
    funext w
    simp [Lesson.offered,offer,readings]
  rw [rule]
  exact .infer stock (fun packet => ((),some (packet ()))) (base 2)

end Partners
end Ethica.Proofs.IV.SharingUnderstandingTests
