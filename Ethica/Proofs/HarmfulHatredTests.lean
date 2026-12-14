import Ethica.Proofs.HarmfulHatred
import Ethica.Proofs.SharingUnderstandingTests
import Ethica.Proofs.ForecastRestraintTests

namespace Ethica.Proofs.IV.HarmfulHatredTests

open I II III III.HelpfulImageTests III.PromotingAction
open III.FavouredBeliefTests (claim)
open III.StrengthOfDesireTests (circuit sameObject)
open III.PromotingActionTests (booking plan motor)
open SharingUnderstanding RationalSources

/-- Person 2 was present at the original encounter. From this
side the same affection 3 is registered in body 2. The view
picks out the encounter but conflates idle and active recall. -/
def listener : Observer ideas Bool where
  act y := y = 12
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨12,rfl⟩
  now := (true,.encounter)
  actual := by rintro _ rfl; rfl
  fidelity x := (HelpfulImageTests.dated x _).mp
  subject := 2
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+10 = 12 at eq; omega
  absent := ⟨(true,.base),by change Scene.base ≠ .encounter; decide⟩
  object x := x = 2
  includes := rfl
  view _ w := w.1 && decide (w.2 = .encounter)

def event (x e : Nat) := x = 2 ∧ e = 3

theorem registered : Registration listener account event where
  dated _ _ _ _ := HelpfulImageTests.dated _
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    exact ⟨_,Rule.touch,.inr rfl,by rintro _ (rfl|rfl) <;> exact ⟨rfl,rfl⟩⟩
  stable := by
    intro x e _ _ z active w same
    have eq : w = listener.now := by
      change true = (w.1 && decide (w.2 = .encounter)) at same
      simp at same
      exact Prod.ext same.1 same.2
    exact eq.symm ▸ active

def probe : Probe Nat Unit := fun g e _ => g 2 ∧ e = 3

def human : BodyEvidence listener circuit.p account 2 Unit where
  event := event
  domain := (· = 2)
  q := probe
  reg := registered
  locality := by
    intro u v e agree k
    by_cases eq : e = 3
    · subst e
      exact and_congr (agree 2 (show edge 2 3 by unfold edge; decide)) Iff.rfl
    simp [probe,eq]
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 2 ↔ v 2 := by simpa [probe] using same 3 ()
    constructor
    · rintro ⟨x,yes,attr⟩
      have eq := left x yes
      subst x
      exact ⟨2,hit.mp yes,attr⟩
    · rintro ⟨x,yes,attr⟩
      have eq := right x yes
      subst x
      exact ⟨2,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := by
    rintro x e eq ⟨k,diff⟩
    have three : e = 3 := by
      apply Classical.byContradiction
      intro no
      exact diff (by simp [probe,no])
    change x = 2 at eq
    subst x e
    exact ⟨⟨rfl,rfl⟩,fun sub => (by decide : (3 : Nat) ≠ 0) (only sub)⟩
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,II.p12 listener ground registered 2 rfl 3 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change (if 10 ≤ e then 0 else 1) = 1 ∨ (if 10 ≤ e then 0 else 1) = 0
    split <;> simp
  add := by
    intro u e k
    constructor
    · exact fun hit => ⟨2,hit.1,rfl,hit.2⟩
    · rintro ⟨_,yes,rfl,eq⟩
      exact ⟨yes,eq⟩
  channels := by rintro _ rfl _ _ _ h; exact h
  identify _ eq _ _ := eq

def lesson (mute : Bool) : Lesson Unit Unit Prop Prop Bool Prop HelpfulImageTests.World where
  stock _ := SharingUnderstandingTests.signal
  question := SharingUnderstandingTests.signal
  prior _ := listener.view 12
  send _ msg := mute = false ∧ msg ()

theorem topic (mute : Bool) (w) :
    (lesson mute).question w ↔ account.exerts w (ideas.idea (circuit.source 6)) (ideas.idea 6) := by
  change w.2 = Scene.recall ↔ pattern w.2 ∧ (14 = 11 ∨ 14 = 13 ∨ 14 = 14 ∧ w.2 = .recall)
  exact ⟨fun yes => ⟨.inl yes,.inr (.inr ⟨rfl,yes⟩)⟩,
    fun hit => ((hit.2.resolve_left (by decide)).resolve_left (by decide)).2⟩

theorem paired (mute : Bool) :
    (SoughtRelief.feeling d (day 2) account panel 3).hate 2 () ∧
    DirectValue.improves (day 3) (day 2) panel ∧
    (claim false).aim ∧ Starts (claim false) plan 4 ∧
    (claim true).aim ∧ Starts (claim true) plan 4 ∧
    account.exerts (d.date 2) 14 16 ∧ ¬ account.exerts (d.date 3) 14 16 ∧
    ((lesson mute).teaches () (plan.forecast 2 4) ↔ mute = false) := by
  have hate := sameObject.2.2.1
  obtain ⟨_,_,bad,_,aim,left,_,give,right,_,on,off,_,read⟩ :=
    p45 (claim false) hate listener human (by decide) (lesson mute) ()
      (fun _ => rfl) (fun _ => SharingUnderstandingTests.reason) (.read ()) (topic mute)
      (JudgingDesireTests.trial true) (PromotingActionTests.ready true)
      (JudgingDesireTests.laws true false) (motor false false)
  refine ⟨hate,bad,aim,left,give,right,(topic mute _).mp on,mt (topic mute _).mpr off,?_⟩
  constructor
  · intro teaches
    have change := (((lesson mute).test (d.date 2) () _).mp teaches).2.1
    cases mute
    · rfl
    exact (off ((change (d.date 2) (d.date 3) (Prod.ext rfl (by simp [Lesson.received,lesson]))).mp on)).elim
  rintro rfl
  apply read rfl
  intro w v same
  have eq := congrArg Prod.snd same
  funext
  simpa [Lesson.received,lesson,readings] using eq

open III.ApprovalEffortTests (audience regard)
open III.ForecastRestraint

/-- The very same attempt with a standing invitation. This
time withdrawing does not withhold the answer, even with the
ordinary communication channel in place. -/
theorem invitation :
    (SoughtRelief.feeling d (day 2) account panel 3).hate 2 () ∧
    (claim false).aim ∧ Starts (claim false) (booking true) 4 ∧
    ¬ affects (audience true) (booking true) 4 false ∧
    ¬ (lesson false).teaches () ((booking true).forecast 2 4) := by
  have hate := sameObject.2.2.1
  obtain ⟨_,aim,start⟩ := HarmfulHatred.withdrawal (claim false)
    (JudgingDesireTests.trial true) hate (motor false true)
  obtain ⟨iff,test⟩ := HarmfulHatred.blocks (audience true) (regard true)
    (booking true) 4 (lesson false) () (d.date 2)
  have no : ¬ affects (audience true) (booking true) 4 false := by
    intro bad
    exact (PromotingActionTests.bypass false).2.2
      ((meansIff _ _).mpr ⟨4,start,iff.mp bad⟩)
  exact ⟨hate,aim,start,no,fun bad => no (test.mp bad).1⟩

/-- No invitation. The withdrawal targets the same question.
III.39's forecast can still supply a stronger reason to refrain. -/
theorem restrained :
    Starts (claim false) plan 4 ∧ affects (audience true) plan 4 false ∧
    (lesson false).teaches () (plan.forecast 2 4) ∧
    ¬ ForecastRestraintTests.survives false false := by
  obtain ⟨start,injury,iff⟩ := ForecastRestraintTests.experiment false false
  exact ⟨start,injury,(paired false).2.2.2.2.2.2.2.2.mpr rfl,iff.mpr ⟨rfl,rfl⟩⟩

end Ethica.Proofs.IV.HarmfulHatredTests
