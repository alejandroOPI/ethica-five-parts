import Ethica.Proofs.RationalContentment
import Ethica.Proofs.SharingUnderstandingTests
import Ethica.Proofs.EnjoyingPowerTests

namespace Ethica.Proofs.IV.RationalContentmentTests

open I II III II.CommonFeatures II.IdeaEvents II.ConsequentIdeas
open III.HelpfulImageTests III.EnjoyingPower III.PowerVariation
open III.StrengthOfDesireTests (circuit good mental3 mental2 answer op)
open III.EnjoyingPowerTests (meter now ready onlyGuide)
open RationalContentment RationalSources

/-- One common feature at the current joint encounter. Its
first test identifies the live subject in recall. The second
identifies the live subject outside fatigue. -/
def facts (k : Bool) (w : HelpfulImageTests.World) :=
  w.1 = true ∧ (if k then w.2 = Scene.recall else w.2 ≠ Scene.fatigue)

def sign (k : Bool) :
    Response account 1 4 6 (fun _ _ => False) (fun w _ => facts k w) Prop where
  left := 1
  right := 4
  first := .inl rfl
  second := .inl rfl
  mix := fun a _ => a
  mark _ := True
  law := by
    rintro w ⟨req,_,own,other,active⟩
    have yes : live w 4 ∧ (4 = 1 ∨ 4 = 3 ∨ 4 = 4 ∧ w.2 = .recall) := active 4 other
    have here : w.2 = .recall := ((yes.2.resolve_left (by decide)).resolve_left (by decide)).2
    have present : w.1 = true := (active 1 own).1
    exact (eq_true (show facts k w from ⟨present,by cases k <;> simp [here]⟩)).symm

theorem base (k) : Reason (d.during 2) (facts k) := by
  have same : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => facts k w) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have perceived := atObject SharingUnderstandingTests.run ground rfl rfl
    SharingUnderstandingTests.registered SharingUnderstandingTests.joint same
    (fun _ _ => ⟨trivial,trivial⟩) (sign k) (fun _ _ eq => eq)
  exact .internal _ rfl perceived

theorem read (w z k) : OriginOfAction.value circuit.t circuit.m z k w = answer w z k :=
  ((((op.law w z (answer w z)).mp rfl).2 k).symm)

theorem law : sources circuit facts := by
  intro y check z j used
  have eq : z = 14 := used.2.1
  subst z
  have val : OriginOfAction.value circuit.t circuit.m 14 j = facts j := by
    funext w
    rw [read]
    exact propext (and_iff_right (.inr rfl))
  rw [val]
  exact .read j

theorem separates {v} (same : explanation circuit 6 now = explanation circuit 6 v) : now = v := by
  have eq : OriginOfAction.value circuit.t circuit.m 11 true now =
      OriginOfAction.value circuit.t circuit.m 11 true v := congrArg Prod.fst same
  have value := (read now 11 true).symm.trans (eq.trans (read v 11 true))
  have on := value.mp ⟨.inl rfl,rfl,rfl⟩
  exact Prod.ext on.2.1.symm on.2.2.symm

theorem six : d.event 2 1 6 :=
  ⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩

def broad (w : HelpfulImageTests.World) :=
  w.1 = true ∧ (w.2 = Scene.recall ∨ w.2 = Scene.encounter)

theorem enough : meter.tracks account now broad 2 := by
  intro y check
  rw [EnjoyingPowerTests.sharp y check,meter.subject]
  constructor
  · intro _ v eq
    have yes : broad v := eq.mp ⟨rfl,.inl rfl⟩
    rcases check with rfl|rfl
    · exact member need (.inl rfl) ⟨yes.1,by rcases yes.2 with a|a <;> simp [a]⟩
    exact member need (.inr rfl) ⟨yes.1,yes.2.symm⟩
  exact fun hit v same => hit v (congrArg broad same)

/-- A view can credit both positive exercises while failing
to distinguish direct encounter from recall. On one side
input 14 acts on 16, on the other input 13 takes its place. -/
theorem tie :
    meter.tracks account now (readings facts) 2 ∧
    Reason (d.during 2) (explanation circuit 6) ∧
    III.ActiveJoy.joint circuit 3 2 6 ∧
    full meter 2 broad ∧ ¬ guided circuit 2 broad ∧ ¬ detects meter circuit 2 := by
  obtain ⟨tracks,reason,_,_,joy,_,top⟩ := rationalContentment meter base law
    EnjoyingPowerTests.sharp (fun _ _ hit _ same => separates (same 6 (.inr rfl)) ▸ hit)
    (good 3 (by decide)) (good 2 (by decide)) EnjoyingPowerTests.clearer
    (onlyGuide 3 (.inr rfl)) (ready _) (ready _) (onlyGuide 2 (.inl rfl))
    mental3 mental2 (.inr rfl) six EnjoyingPowerTests.six
  obtain ⟨_,criterion,only⟩ := top broad (good 2 (by decide)) enough
    (onlyGuide 2 (.inl rfl)) (ready _) mental2
  have no : ¬ guided circuit 2 broad := by
    intro yes
    have same : broad now = broad (d.date 1) :=
      propext (iff_of_true ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩)
    have eq := separates (yes 6 (.inr rfl) _ same)
    exact (by decide : Scene.recall ≠ Scene.encounter) (congrArg Prod.snd eq)
  exact ⟨tracks,reason,joy,criterion.mp rfl,no,fun key => no (only key rfl)⟩

/-- Keep the controls and scales. Ask about contributing to
the recalled pattern itself in place of the baseline exercise. -/
def revised : Panel 1 d account panel :=
  { meter with read := fun e => if e = 5 then 4 else e }

def recalled (w : HelpfulImageTests.World) := w.1 = true ∧ pattern w.2

theorem trace (w) (on : recalled w) : input account w 1 4 :=
  ⟨_,Rule.trace,rfl,by rintro _ rfl; exact on⟩

theorem earlier : revised.tracks account now recalled 3 := by
  rintro _ (rfl|rfl)
  · exact ⟨fun _ v same => trace v (same.mp ⟨rfl,.inl rfl⟩),
      fun _ => ⟨rfl,rfl,by decide⟩⟩
  constructor
  · intro yes
    simp [account,acts,revised,meter,d,stage] at yes
  intro yes
  have bad : live (true,.idle) 6 := occurs (yes _ (propext
    (show recalled now ↔ recalled (true,.idle) from iff_of_true
      ⟨rfl,.inl rfl⟩ ⟨rfl,.inr (.inl rfl)⟩)))
  simp [live] at bad

theorem current : revised.tracks account now id 2 := by
  rintro _ (rfl|rfl)
  · exact ⟨fun _ v same => (show now = v from same) ▸
      trace now ⟨rfl,.inl rfl⟩,fun _ => ⟨rfl,rfl,by decide⟩⟩
  exact EnjoyingPowerTests.sharp 6 (.inr rfl)

theorem key : detects revised circuit 2 := by
  intro v still y _
  have pattern : HelpfulImageTests.pattern v.2 :=
    occurs (still 5 (.inl rfl) (trace now ⟨rfl,.inl rfl⟩))
  have act : live v 6 := occurs (still 6 (.inr rfl) ((reg.laws 2).active 1 6 rfl six))
  have eq : now = v := Prod.ext act.1.symm
    (by rcases act.2 with enc|didRecall
        · simp [HelpfulImageTests.pattern,enc] at pattern
        exact didRecall.symm)
  exact congrArg (explanation circuit y) eq

theorem unique :
    revised.tracks account now (readings facts) 2 ∧ III.ActiveJoy.joint circuit 3 2 6 ∧
    ∀ {B : Type} (signal : HelpfulImageTests.World → B), full revised 2 signal →
      guided circuit 2 signal := by
  have gap : ¬ affirmed account 1 recalled now 6 := by
    intro yes
    have bad : live (true,.idle) 6 := occurs (yes (true,.idle) (propext
      (iff_of_true ⟨rfl,.inl rfl⟩ ⟨rfl,.inr (.inl rfl)⟩)))
    simp [live] at bad
  obtain ⟨tracks,_,_,_,joy,_⟩ := rationalContentment revised base law current
    (fun _ _ hit _ same => separates (same 6 (.inr rfl)) ▸ hit)
    (good 3 (by decide)) (good 2 (by decide)) earlier
    (onlyGuide 3 (.inr rfl)) (ready _) (ready _) (onlyGuide 2 (.inl rfl))
    mental3 mental2 (.inr rfl) six gap
  exact ⟨tracks,joy,(exclusiveIff revised).mpr key⟩

end Ethica.Proofs.IV.RationalContentmentTests
