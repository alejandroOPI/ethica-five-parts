import Ethica.Proofs.PossibleReturn
import Ethica.Proofs.ChanceSignsTests
import Ethica.Proofs.CapacityTests
import Ethica.Proofs.PassionStrengthTests

namespace Ethica.Proofs.IV.PossibleReturnTests

open I II III PartII II.TemporalRecall II.TemporalRecall.Phase II.Imagery
open III.DatedAffect III.ChanceSigns III.RecalledAffect III.PowerVariation
open III.HelpfulImage III.KindsOfAffect III.AccidentalAffectTests
open PossibleReturn

/-- The two bits specify whether 3 will turn up and an additional
circumstance. The latter is reported, the former remains open.
In each current trial the observer reads morning. -/
def clock : Clock Nat World :=
  { DatedAffectTests.clock with read w := if w.2 ≤ 1 then noon else morning }

abbrev History := ChanceSignsTests.History
def options : Prospects d clock noon History where
  trial := ChanceSignsTests.options.trial
  phase := by rintro ⟨(_|_),_⟩ <;> rfl

abbrev today := ChanceSignsTests.today
def description (_ : History) := frame.has 3
def report (v : History) := v.2

theorem uncertain : possible options report today account 3 :=
  (alternatives options report today).mpr
    ⟨⟨today,rfl,rfl⟩,(false,true),rfl,by change ¬ (0:Nat) = 1; decide⟩

theorem absent (n) (later : 2 ≤ n) : gone d n 3 := by
  intro w same
  change d.date n = w at same
  subst w
  change ¬ n = 1
  omega

/-- Recalling the date requires the mark of cue 2. A substitute
wearing the same stripe can be recognized as someone else. -/
def reject (z x : Nat) := z = 8 ∧ x = 2

theorem accurate : ∀ z x, reject z x → ∀ w, frame.holds w z → ¬ frame.holds w x := by
  rintro _ _ ⟨rfl,rfl⟩ w hit
  change stranger w.2 at hit
  change ¬ cue w.2
  unfold stranger at hit
  unfold cue
  omega

theorem openAt (n) (early : n ≤ 2) (x) : ¬ veto d 1 reject n x := by
  rintro ⟨_,ev,rfl,_⟩
  have yes : n = 5 ∨ n = 6 := ev.2.2
  omega

theorem original (b) : Felt d (day 0) account (panel b) ink reject 1 1 (topic b) := by
  obtain ⟨⟨e,hit,seen⟩,body,mind⟩ := learned b
  have marks := (II.p17 d ground reg hit (.inr rfl) seen.2.2.2.2.2.2.1
    seen.1 (clear 1 _)).mp seen
  exact ⟨⟨e,hit,(II.p17 d ground reg hit (.inr rfl) seen.2.2.2.2.2.2.1
    seen.1 (openAt _ (by decide) _)).mpr marks⟩,body,mind⟩

theorem evokesNow : evokes options report today account archive ink 2 3 :=
  fun _ _ _ _ _ => DatedAffectTests.morningTest.lit

theorem atNoon (light : lit d 1 archive ink 2 (clock.sun noon)) :
    DatedAffect.Occasion d account archive ink reject clock 1 2 noon 3 :=
  ⟨mem _ (by decide),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,by change 2 ≠ 3; decide,
    light,link 2 (.inl rfl),openAt _ (by decide) _,openAt _ (by decide) _⟩

/-- The very same alternatives and present absence do not
suffice to furnish a pictured future. -/
theorem dark : ¬ lit d 1 archive ink 4 (clock.sun noon) := by
  intro light
  obtain ⟨z,ev,mark⟩ := light 2 rfl
  change ink 2 z 2 at mark
  simp [ink] at mark
  rcases mark with rfl|rfl <;> simp [d,live,cue,stranger] at ev

theorem noReminder :
    possible options report today account 3 ∧ contingent options description today 3 ∧
    gone d 4 3 ∧ ¬ evokes options report today account archive ink 4 3 ∧
    unprompted d account ink reject clock noon 1 4 := by
  refine ⟨uncertain,coarser options description report today (fun _ _ => rfl) uncertain,
    absent _ (by decide),fun bridge => dark (lights options report today uncertain bridge),?_⟩
  rintro ⟨e,hit,shown⟩
  apply dark
  intro k key
  obtain ⟨z,ev,_,mark⟩ := shown.2.2.2.2.2.2.2.1 k
    (((mem 4 (by decide)).code 2 ⟨rfl,.inl rfl⟩ e hit k).mpr key)
  exact ⟨z,ev,mark⟩

abbrev changes (n : Nat) (b : Bool) := thoughts d account (panel b) 0 n b
abbrev hopes (b : Bool) :=
  anticipation d account (panel b) ink reject options report today 0 1 2 (topic b)

theorem baseline (b) :
    available d account 4 (topic b).effect ↔ available d account 0 (topic b).effect := by
  have eq := (AccidentalAffect.unchanged d ground (need b) (power 0 b)
    (power 4 b) (first b).compare).1
  rw [← PossibleReturn.route (need b) (show panel b (topic b).effect from rfl),
      ← PossibleReturn.route (need b) (show panel b (topic b).effect from rfl),eq]

theorem none (b) : Capacity (changes 4 b) 0 := by
  have eq := (AccidentalAffect.unchanged d ground (need b) (power 0 b)
    (power 4 b) (first b).compare).2
  apply CapacityTests.empty
  intro z
  unfold changes thoughts
  rw [eq]
  cases b <;> exact fun yes => yes.2 yes.1

theorem stronger (b) :
    contingent options description today 3 ∧
    hopes b ∧ ¬ Pictured d account ink reject clock 1 4 noon .gt 3 ∧
    moreWays (changes 4 b) (changes 2 b) := by
  obtain ⟨cont,_,forecast,quiet,test⟩ := p12 options description report today
    (a := topic b) ground reg (fun _ _ => rfl) uncertain
    (absent 2 (by decide)) (absent 4 (by decide)) rfl rfl evokesNow atNoon
    noReminder.2.2.2.2 (need b) (power 0 b) (power 1 b) (power 4 b) (power 2 b)
    (original b) (DatedAffectTests.readsObject b) (fun _ hit ne => (ne hit).elim) (none b)
  exact ⟨cont,forecast,quiet,test.mpr (baseline b)⟩

theorem substitute : unprompted d account ink reject clock noon 1 5 := by
  rintro ⟨_,_,shown⟩
  exact defeated d ground reg ⟨8,(fresh 5 (.inl rfl)).1,rfl,rfl⟩ shown

theorem same (b) : changes 5 b = changes 2 b := by
  have eq := (DatedAffectTests.bothDates b).2.2.2.2.2.2
  unfold changes thoughts
  rw [eq.2.1.symm.trans eq.1]

theorem one (b) : Capacity (changes 5 b) 1 := by
  rw [same b]
  refine CapacityTests.single (topic b).effect (DatedAffectTests.bothDates b).2.2.2.2.2.2.2.2.1.2.2 ?_
  intro z hit
  rw [changes,parallelChange ground (need b) (power 0 b) (power 2 b)] at hit
  cases b <;> exact hit.1.1

/-- Recognizing the substitute blocks this date cue but leaves
the learned response intact. The alternate exercise is the very
one already restored or lost in the prospective report. -/
theorem tied (b) :
    hopes b ∧ ¬ Pictured d account ink reject clock 1 5 noon .gt 3 ∧
    Capacity (changes 5 b) 1 ∧ changes 5 b = changes 2 b ∧
    ¬ (available d account 5 (topic b).effect ↔ available d account 0 (topic b).effect) := by
  obtain ⟨_,_,forecast,quiet,test⟩ := p12 options description report today
    (a := topic b) ground reg (fun _ _ => rfl) uncertain
    (absent 2 (by decide)) (absent 5 (by decide)) rfl rfl evokesNow atNoon
    substitute (need b) (power 0 b) (power 1 b) (power 5 b) (power 2 b)
    (original b) (DatedAffectTests.readsObject b) (fun _ hit ne => (ne hit).elim) (one b)
  refine ⟨forecast,quiet,one b,same b,fun eq => ?_⟩
  have yes : moreWays (changes 5 b) (changes 2 b) := test.mpr eq
  rw [same] at yes
  obtain ⟨_,works,no⟩ := yes
  exact no works

end Ethica.Proofs.IV.PossibleReturnTests

namespace Ethica.Proofs.IV.PossibleReturnTests.OneMore

open I II III PartII Imagery TemporalRecall Phase Coactivation
open III.DatedAffect III.ChanceSigns III.RecalledAffect III.PowerVariation
open III.HelpfulImage III.KindsOfAffect III.HelpfulImageTests
open III.RecalledAffectTests (b archive see3)
open III.StrengthOfDesireTests (circuit at2 at3 at4 cap2 cap3)
open PossibleReturn PassionStrength

/-- Both trials restore exercise 5. Only response 6 carries
the date mark of 3, while 4 can evoke the person 2 on its own. -/
def marks (x z k : Nat) :=
  x = k ∧ ((x = 3 ∧ z = 6) ∨ (x = 2 ∧ (z = 3 ∨ z = 4)))

def dial : Clock Nat World := { DatedAffectTests.secondClock with
  read w := if w.2 = .recall ∨ w.2 = .idle then morning else noon }

def times : Prospects d dial noon Bool where
  trial v := if v then 1 else 0
  phase v := by cases v <;> rfl

def blank (_ : Bool) := ()

theorem maybe : possible times blank true account 2 :=
  (alternatives times blank true).mpr
    ⟨⟨true,rfl,rfl⟩,false,rfl,by change Scene.base ≠ .encounter; decide⟩

theorem store (n : Nat) (past : 1 < n) : Memory d account archive marks 1 n := by
  have old := RecalledAffectTests.mem n past
  refine ⟨past,old.met,?_,old.cut,old.keep⟩
  intro x met e hit k
  have edge : HelpfulImageTests.edge x e := by
    obtain ⟨_,_,_,rule,_,mem,_⟩ := hit
    exact account.produces _ _ rule _ mem
  change marks x e k ↔ x = k
  change RecalledAffectTests.met 1 x at met
  rcases met.2 with rfl|rfl
  · have eq : e = 6 := by unfold HelpfulImageTests.edge at edge; omega
    simp [marks,eq]
  have eq : e = 3 ∨ e = 4 := by unfold HelpfulImageTests.edge at edge; omega
  exact ⟨And.left,fun yes => ⟨yes,.inr ⟨rfl,eq⟩⟩⟩

theorem seen : DatedAffect.Occasion d account archive marks excludes dial 1 2 noon 2 := by
  have light : lit d 1 archive marks 2 3 := fun _ key =>
    ⟨6,⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩,key,.inl ⟨rfl,rfl⟩⟩
  refine ⟨store 2 (by decide),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    by change 3 ≠ 2; decide,light,?_,RecalledAffectTests.clear _ _,RecalledAffectTests.clear _ _⟩
  intro _ y k key active
  have eq : y = k := key
  obtain ⟨_,_,persist⟩ := active
  obtain ⟨_,⟨u,⟨_,old⟩,label⟩,_⟩ := (archive.retainedIff _ _ _).mp persist
  have which : y = 3 ∨ y = 2 := (eq.trans (show u = k from label).symm).symm ▸ old
  rcases which with rfl|rfl
  · exact light k key
  exact ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,eq,.inr ⟨rfl,.inr rfl⟩⟩

theorem without : unprompted d account marks excludes dial noon 1 3 := by
  rintro ⟨e,contact,now⟩
  have key := ((store 3 (by decide)).code 3 ⟨rfl,.inl rfl⟩ e contact 3).mpr rfl
  obtain ⟨z,ev,_,mark⟩ := now.2.2.2.2.2.2.2.1 _ key
  change marks 3 z 3 at mark
  simp [marks] at mark
  subst z
  simp [d,live,stage] at ev

theorem earlier : Felt d (day 4) account panel marks excludes 1 1 b := by
  have origin : Image d account marks excludes 1 1 2 :=
    ⟨3,hit,(II.p17 d ground reg hit (.inr rfl)
      (show ∃ k, marks 2 3 k from ⟨2,rfl,.inr ⟨rfl,.inl rfl⟩⟩) (Nat.le_refl 1)
      (RecalledAffectTests.clear _ _)).mpr (fun _ key => ⟨3,hit.1,key⟩)⟩
  have on := (actionIff 1 6).mpr ⟨.inr rfl,rfl,.inl rfl⟩
  exact ⟨origin,⟨on,at4 6⟩,(exercise ground need (power 1) 6).mpr on,
    mt (exercise ground need (power 4) 6).mp (at4 6)⟩

theorem twoAgainstOne :
    gone d 2 2 ∧ gone d 3 2 ∧ unprompted d account marks excludes dial noon 1 3 ∧
    anticipation d account panel marks excludes times blank true 4 1 2 b ∧
    Capacity (force circuit 4 3 true) 1 ∧ Capacity (force circuit 4 2 true) 2 ∧
    moreWays (force circuit 4 3 true) (force circuit 4 2 true) := by
  have live6 := (at2 6).mpr (.inr rfl)
  have change := (recursIff d ground reg seen need (power 4) (power 2) earlier).mpr
    (iff_of_true rfl ((PossibleReturn.route (d := d) (n := 2) need (.inr rfl)).mp live6))
  have test := StrengthOfDesireTests.good
  have low : Capacity (force circuit 4 3 true) 1 :=
    (PassionStrengthTests.Two.level 3 (by decide)).symm ▸ cap3
  have high : Capacity (force circuit 4 2 true) 2 :=
    (PassionStrengthTests.Two.level 2 (by decide)).symm ▸ cap2
  refine ⟨?_,?_,without,⟨by change Ordering.gt ≠ .eq; decide,
    picture d ground reg seen,change,(alternatives times blank true).mp maybe⟩,low,high,?_⟩
  · intro w eq
    change d.date 2 = w at eq
    subst w
    change Scene.recall ≠ .encounter
    decide
  · intro w eq
    change d.date 3 = w at eq
    subst w
    change Scene.idle ≠ .encounter
    decide
  rw [thinkingChange circuit (test 4 (by decide)) (test 3 (by decide))] at low ⊢
  rw [thinkingChange circuit (test 4 (by decide)) (test 2 (by decide))]
  apply (extra ground need (power 4) (power 3) (power 2) change _ low).mpr
  · rw [← PossibleReturn.route need (show panel b.effect from .inr rfl),
        ← PossibleReturn.route need (show panel b.effect from .inr rfl)]
    exact iff_of_false (mt (at3 6).mp (by decide)) (at4 _)
  intro z check ne
  have eq := check.resolve_right ne
  subst z
  rw [← PossibleReturn.route need (show panel 5 from .inl rfl),
      ← PossibleReturn.route need (show panel 5 from .inl rfl)]
  exact iff_of_true ((at3 5).mpr rfl) ((at2 5).mpr (.inl rfl))

end Ethica.Proofs.IV.PossibleReturnTests.OneMore
