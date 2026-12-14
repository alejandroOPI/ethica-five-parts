import Ethica.Proofs.ReflectiveOrderTests
import Ethica.Proofs.EnjoyingPower
import Ethica.Proofs.HinderingImageTests
import Ethica.Proofs.ConnectedMindTests
import Ethica.Proofs.AccidentalAffectTests
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.III.EnjoyingPowerTests

open I II PartII IdeaEvents SelfAccess PowerVariation HelpfulImage EnjoyingPower

namespace Hidden

open ReflectiveOrderTests.HiddenDate

def record : Trials observer Nat where
  date _ := observer.now
  actual _ := observer.actual
  fidelity _ := observer.fidelity
  event _ := PerceptionGapTests.event

def report : Form.Display observer where
  write v n := if n = 0 then v.1 else v.2
  read := by
    intro s t eq
    exact Prod.ext (Bool.eq_iff_iff.mpr (by simpa using (congrFun eq 0).to_iff))
      (Bool.eq_iff_iff.mpr (by simpa using (congrFun eq 1).to_iff))

/-- In the two-switch experiment, only the higher date can vary.
The registered contribution is known at every level of reflection.
The higher idea occurs and has the right dependence, yet the observer
does not perceive it in the sense of II.22. -/
theorem separation :
    (∀ k, report.knowsAgain (fun w => input account w 1 2) k observer.now) ∧
    knowsSelf coding 1 (report.atLevel 1) observer.now ∧
    contributes coding observer.now 5 10 ∧ scene.holds observer.now 50 ∧
    ¬ Form.aware report observer.now 50 := by
  obtain ⟨_,_,seen,link,on,_,gap⟩ := missingDate
  have reg : record.Registered account observer.subject :=
    ⟨fun _ => registered,⟨0,2,⟨rfl,rfl⟩,seen⟩,fun no => (no observer.includes).elim⟩
  have hit : record.event 0 observer.subject 2 := ⟨rfl,rfl⟩
  have dates : agrees coding observer.subject := by
    intro v
    simp [scene,coding,observer,IdeaEventTests.ideas,live,IdeaEventTests.on]
  obtain ⟨again,self⟩ := ActiveJoy.selfOfContribution report reg hit dates
  refine ⟨again,self,link,on,?_⟩
  rintro ⟨_,_,_,_,_,higher⟩
  exact gap fun v same _ => higher v ((report.same _ _ _).mpr same)

end Hidden

namespace First

open ConnectedMindTests

/-- Body 4 in the self-knowledge test is called 1 in the response
experiment. Recognizing its contribution to 3 can turn on input 5
to response 6. Only the subject is identified across the two tests. -/
def meter : Panel 4 AccidentalAffectTests.d AccidentalAffectTests.account
    (AccidentalAffectTests.panel true) where
  names x := x+3
  subject := rfl
  read _ := 3
  guide _ := 5
  ground := AccidentalAffectTests.ground
  need := AccidentalAffectTests.need true

theorem datesMatch : agrees ideas 4 := by
  intro v
  change (15 = 0 ∨ v = true) ↔ (4 = 0 ∨ v = true)
  simp

theorem before : meter.tracks account true base 0 := by
  rintro _ (rfl : _ = 6)
  exact ⟨fun yes => (AccidentalAffectTests.off 0 (by decide) yes.1).elim,
    fun known => (EnjoyingPower.none datesMatch connected.2.2.2.2.1 3 known).elim⟩

theorem after : meter.tracks account true (display.atLevel 1) 1 := by
  rintro _ (rfl : _ = 6)
  exact ⟨fun _ => recognized (o := observer) (n := 0) display reg hit,
    fun _ => ⟨Or.inl rfl,Or.inr rfl⟩⟩

theorem firstReflection :
    ¬ knowsSelf ideas 4 base true ∧ moreWays (meter.thinks 0) (meter.thinks 1) ∧
    II.Form.aware display true 39 ∧
    new (affirmed account 4 base true) (affirmed account 4 (display.atLevel 1) true) 3 ∧
    new (meter.acts 0) (meter.acts 1) 6 ∧ new (meter.thinks 0) (meter.thinks 1) 16 := by
  have lift (z) (ev : d.event 0 4 z) : Path Witness.frame.cause 15 (ideas.idea z) := by
    have eq : z = 3 := ev.2
    subst z
    exact .edge (account.produces 12 (inputs 12) rfl 15 ⟨by decide,.inl rfl⟩)
  have next (z) (_ : d.event 0 4 z) : ReflectiveOrder.CompleteAt (d.during 0) z :=
    fun _ same _ => .inr (Eq.symm same)
  have only (y) (yes : AccidentalAffectTests.panel true y) : ¬ meter.bypass 0 y := by
    have eq : y = 6 := yes
    subst y
    rintro ⟨req,law,_,acts⟩
    exact AccidentalAffectTests.off 0 (by decide)
      (AccidentalAffectTests.account.sufficient _ _ law _ acts).2
  have cover (e) (ev : d.event 0 4 e) :
      ∃ y, AccidentalAffectTests.panel true y ∧ meter.read y = e ∧ meter.ready 1 y := by
    refine ⟨6,rfl,ev.2.symm,_,AccidentalAffectTests.Rule.gain,.inr rfl,?_⟩
    rintro _ (rfl|rfl) ne
    · exact ⟨rfl,.inl rfl⟩
    exact (ne rfl).elim
  obtain ⟨gap,gain,y,_,aware,fresh,act,thought,_⟩ :=
    III.fromRest (o := observer) (d := d) (n := 0) (x := 5)
      display Witness.ground products evidence reg post base loss access datesMatch lift next
      connected.2.2.2.2.2.1 meter (AccidentalAffectTests.power 0 true)
      (AccidentalAffectTests.power 1 true) before after only cover
      (AccidentalAffectTests.controlled 0 1 true) (AccidentalAffectTests.controlled 1 0 true)
  have eq : y = 6 := act.1.1
  subst y
  exact ⟨gap,gain,aware,fresh,act,thought⟩

end First

open HelpfulImageTests
open StrengthOfDesireTests (mental2 mental3 mental4)

/-- Here the two descriptions use the same body, rules and effects.
Questions about the episode at 2 are tested by three response trials. -/
def meter : Panel 1 d account panel where
  names := id
  subject := rfl
  read := id
  guide e := if e = 5 then 1 else 4
  ground := ground
  need := need

def mid (w : World) := (w.1,decide (w.2 = Scene.fatigue))
def finer (w : World) := (mid w,decide (w.2 = Scene.encounter))
abbrev now := d.date 2

theorem five : affirmed account 1 mid now 5 := by
  intro v same
  apply member need (.inl rfl)
  change v.1 = true ∧ v.2 ≠ Scene.fatigue
  have h : false = decide (v.2 = Scene.fatigue) := congrArg Prod.snd same
  exact ⟨(congrArg Prod.fst same).symm,of_decide_eq_false h.symm⟩

theorem six : ¬ affirmed account 1 finer now 6 := by
  intro yes
  have h : live (true,.idle) 6 := occurs (yes (true,.idle) rfl)
  simp [live] at h

theorem reads {B : Type} {view : World → B} (s : Nat) (ok : s = 1 ∨ s = 3)
    (yes : affirmed account 1 view now 5) (no : ¬ affirmed account 1 view now 6) :
    meter.tracks account now view s := by
  rintro _ (rfl|rfl)
  · refine ⟨fun _ => yes,fun _ => ?_⟩
    rcases ok with rfl|rfl <;> exact ⟨rfl,rfl,by decide⟩
  refine ⟨fun active => ?_,fun hit => (no hit).elim⟩
  rcases ok with rfl|rfl <;>
    simp [meter,account,d,stage,acts,live,pattern] at active

theorem sharp : meter.tracks account now id 2 := by
  rintro _ (rfl|rfl)
  · exact ⟨fun _ v eq => five v (congrArg mid eq),fun _ => ⟨rfl,rfl,by decide⟩⟩
  exact ⟨fun _ v eq => by
      have e : now = v := eq
      subst v
      exact member need (.inr rfl) ⟨rfl,.inr rfl⟩,
    fun _ => ⟨Or.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩⟩

theorem ready (s y) (yes : panel y) : meter.ready s y := by
  rcases yes with rfl|rfl
  · exact ⟨_,Rule.plain,rfl,fun _ eq ne => (ne eq).elim⟩
  refine ⟨_,Rule.fresh,.inr rfl,?_⟩
  rintro _ (rfl|rfl) ne
  · exact ⟨rfl,.inl rfl⟩
  exact (ne rfl).elim

theorem onlyGuide (s) (ok : s = 2 ∨ s = 3) (y) (yes : panel y) : ¬ meter.bypass s y := by
  rintro ⟨req,rule,off,all⟩
  rcases yes with rfl|rfl
  · exact off (need _ (.inl rfl) req rule)
  change Rule 6 req at rule
  cases rule with
  | general => simp_all
  | fresh => exact off (.inr rfl)
  | old =>
    have h : stage s = .encounter := (all 3 (.inr rfl)).1
    rcases ok with rfl|rfl <;> cases h

theorem coarse : meter.tracks account now mid 3 :=
  reads _ (.inr rfl) five (fun h => six fun v eq => h v (congrArg Prod.fst eq))

theorem clearer : meter.tracks account now finer 3 :=
  reads _ (.inr rfl) (fun v eq => five v (congrArg Prod.fst eq)) six

/-- From a common zero, the second positive answer increases joy. -/
theorem greater :
    Capacity (meter.thinks 4) 0 ∧ Capacity (meter.thinks 3) 1 ∧
    Capacity (meter.thinks 2) 2 ∧ 1 - 0 < 2 - 0 := by
  refine ⟨mental4,mental3,mental2,?_⟩
  apply (meter.stronger (power 3) (power 2) clearer sharp
    (onlyGuide 3 (.inr rfl)) (onlyGuide 2 (.inl rfl)) (ready _) (ready _)
    (fun _ eq => congrArg finer eq) mental3 mental2 (Nat.zero_le 1)).mpr
  exact ⟨6,.inr rfl,(sharp 6 (.inr rfl)).mp ⟨Or.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,six⟩

/-- Learning that there was no encounter settles a real question
about the subject's contribution to 3. Both responses stay as before. -/
theorem absence :
    (∀ v, finer now = finer v → mid now = mid v) ∧
    (∃ v, mid now = mid v ∧ input account v 1 3) ∧
    (∀ v, finer now = finer v → ¬ input account v 1 3) ∧
    meter.tracks account now mid 3 ∧ meter.tracks account now finer 3 ∧
    ¬ ∃ y, panel y ∧ affirmed account 1 finer now (meter.read y) ∧
      ¬ affirmed account 1 mid now (meter.read y) := by
  have keep (v) (eq : finer now = finer v) := congrArg Prod.fst eq
  refine ⟨keep,⟨d.date 1,rfl,(laws 1).active _ _ rfl ⟨rfl,.inl rfl,rfl⟩⟩,?_,coarse,clearer,?_⟩
  · intro v same hit
    have yes : v.2 = Scene.encounter := occurs hit
    simp [finer,yes,now,d,stage] at same
  exact mt (meter.stronger (power 3) (power 3) coarse clearer (onlyGuide 3 (.inr rfl))
    (onlyGuide 3 (.inr rfl)) (ready _) (ready _) keep mental3 mental3 (Nat.zero_le 1)).mpr
    (Nat.lt_irrefl _)

/-- A second obstacle. At encounter 3 already did the work of
guide 4. Even the positive new answer about 6 adds no thought. -/
theorem substitute :
    meter.tracks account now mid 1 ∧ meter.tracks account now id 2 ∧
    new (affirmed account 1 mid now) (affirmed account 1 id now) 6 ∧
    meter.ready 2 6 ∧ meter.bypass 1 6 ∧ meter.thinks 1 = meter.thinks 2 := by
  have no : ¬ affirmed account 1 mid now 6 :=
    fun h => six fun v eq => h v (congrArg Prod.fst eq)
  refine ⟨reads _ (.inl rfl) five no,sharp,
    ⟨(sharp 6 (.inr rfl)).mp ⟨Or.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,no⟩,
    ready _ _ (.inr rfl),⟨_,Rule.old,by simp [meter,pair],?_⟩,?_⟩
  · rintro _ (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    exact ⟨rfl,.inr (.inl rfl)⟩
  have eq : bodily (day 1) account panel = bodily (day 2) account panel := by
    funext e
    apply propext
    rw [actionIff,actionIff]
    apply and_congr_right
    rintro (rfl|rfl) <;> simp [live,stage]
  funext y
  apply propext
  change thinking (day 1) account panel y ↔ thinking (day 2) account panel y
  rw [correspondence ground need (power 1),correspondence ground need (power 2),eq]

namespace SameBody
open StrengthOfDesireTests (circuit cap2 good)

/-- At the reference date for the observer, exercise 5 is active.
Use this same event to identify the body in II.13. -/
def probe : Probe Nat Unit := fun g e _ => g 1 ∧ e = 5

theorem initial : d.event 0 1 5 :=
  ⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩

def evidence : BodyEvidence o circuit.p account 1 Unit where
  event := d.event 0
  domain := (· = 1)
  q := probe
  reg := (reg.laws 0)
  locality := by
    intro u v e agree k
    by_cases eq : e = 5
    · subst e
      exact and_congr (agree 1 (show edge 1 5 by unfold edge; decide)) Iff.rfl
    simp [probe,eq]
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 1 ↔ v 1 := by simpa [probe] using same 5 ()
    constructor
    · rintro ⟨x,yes,attr⟩
      have eq := left x yes
      subst x
      exact ⟨1,hit.mp yes,attr⟩
    · rintro ⟨x,yes,attr⟩
      have eq := right x yes
      subst x
      exact ⟨1,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := by
    rintro x e eq ⟨k,diff⟩
    have five : e = 5 := by
      apply Classical.byContradiction
      intro no
      exact diff (by simp [probe,no])
    change x = 1 at eq
    subst x e
    exact ⟨initial,fun sub => (by decide : (5 : Nat) ≠ 0) (only sub)⟩
  extended := rfl
  felt := ⟨5,initial,II.p12 o ground (reg.laws 0) 1 rfl 5 initial⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change (if 10 ≤ e then 0 else 1) = 1 ∨ (if 10 ≤ e then 0 else 1) = 0
    split <;> simp
  add := by
    intro u e k
    constructor
    · exact fun hit => ⟨1,hit.1,rfl,hit.2⟩
    · rintro ⟨_,yes,rfl,eq⟩
      exact ⟨yes,eq⟩
  channels := by rintro _ rfl _ _ _ h; exact h
  identify _ eq _ _ := eq

theorem six : d.event 1 1 6 :=
  ⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inl rfl⟩

theorem remove : ReflectiveOrder.Interrupt account ideas (d.date 1) 1 6 :=
  (power 1).remove () _ (.inr rfl) six.2.2

theorem complete : ReflectiveOrder.CompleteAt (d.during 1) 6 :=
  fun v _ => (HelpfulImageTests.dated 16 v).mpr

/-- Even the prior view tells me I exist. It leaves open whether
I performed exercise 6, with idle recall as a counterexample. -/
theorem prior : knowsSelf ideas 1 mid (d.date 1) ∧
    ∃ v, mid (d.date 1) = mid v ∧ ¬ frame.holds v 6 := by
  refine ⟨fun _ same => (congrArg Prod.fst same).symm, d.date 3,rfl,?_⟩
  simp [frame,d,stage,live]

theorem missing : ¬ affirmed account 1 mid (d.date 1) 6 := by
  obtain ⟨v,same,no⟩ := prior.2
  exact fun yes => no (occurs (yes v same))

theorem before (s : Nat) (hs : s = 1 ∨ s = 3) :
    EnjoyingPower.reads d account mid 1 s 4 6 := by
  refine iff_of_false ?_ missing
  rcases hs with rfl|rfl <;> simp [d,stage,ideas,account,acts,live,pattern]

theorem after : EnjoyingPower.reads d account (circuit.view.atLevel 1) 1 2 4 6 :=
  iff_of_true ⟨Or.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩ (recognized circuit.view reg six)

theorem onlySix : ∀ y, panel y → frame.cause 4 y → y = 6 := by
  rintro _ (rfl|rfl) yes
  · exact (by unfold edge; decide : ¬ edge 4 5) yes |>.elim
  rfl

theorem up (s : Nat) (hs : s = 1 ∨ s = 3) :
    control (day s) (day 2) account panel 4 := by
  rintro _ _ (rfl|rfl) yes
  · refine ⟨(),?_,?_⟩
    all_goals
      intro z _ ex
      rcases hs with rfl|rfl <;>
        simp [account,ideas,acts,day,d,atTime,stage] at ex ⊢
      all_goals grind [live]
  exact HinderingImageTests.matched s _ 6 rfl yes

theorem others (s : Nat) : preserve d account panel s 2 4 6 := by
  rintro _ (rfl|rfl) ne _
  · constructor
    all_goals
      intro z _ ex
      simp [account,ideas,acts,d,stage] at ex ⊢
      grind [live]
  exact (ne rfl).elim

/-- Trial 1 used 13 in the thought of exercise 6. Although the
subject can now affirm its part and 14 is prepared, that earlier
route leaves the repertoire unchanged. All III.53 premises hold. -/
theorem alternative :
    Form.aware circuit.view (d.date 1) 26 ∧
    new (affirmed account 1 mid (d.date 1))
      (affirmed account 1 (circuit.view.atLevel 1) (d.date 1)) 6 ∧
    EnjoyingPower.reads d account (circuit.view.atLevel 1) 1 2 4 6 ∧
    ApprovalEffort.ready d account 6 14 2 ∧ ApprovalEffort.bypass d account 6 14 1 ∧
    ¬ moreWays (thinking (day 1) account panel) (thinking (day 2) account panel) := by
  have same : bodily (day 1) account panel = bodily (day 2) account panel := by
    funext y
    apply propext
    rw [actionIff,actionIff]
    apply and_congr_right
    rintro (rfl|rfl) <;> simp [live,stage]
  have size : Capacity (bodily (day 1) account panel) 2 := by rw [same]; exact cap2
  have again := (EnjoyingPower.atEncounter circuit.view ground evidence.extended reg need
    (.inr rfl) six remove).mpr complete
  obtain ⟨_,_,known,iff,_⟩ :=
    III.p53 circuit.view ground reg need (.inr rfl) six (HelpfulImageTests.dated 1)
      (power 1) (power 2) ⟨_,size⟩ onlySix (up 1 (.inl rfl)) (others 1)
      mid (before 1 (.inl rfl))
  have alt : ApprovalEffort.bypass d account 6 14 1 := by
    refine ⟨_,Rule.oldIdea,.inl rfl,by unfold pair; decide,?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    exact ⟨rfl,.inr (.inl rfl)⟩
  exact ⟨again,⟨known,missing⟩,after,(good 2 (by decide)).standBy _ (.inr rfl),alt,
    fun more => (iff.mp more).2.2.2 alt⟩

/-- The same episode, reflection and initial repertoire. On both
trials the pattern is present, its partners are ready and the earlier
response had no independent route. Only recall exercises input 14. -/
theorem responses (t : Nat) (trial : t = 2 ∨ t = 3) :
    Form.aware circuit.view (d.date 1) 26 ∧
    new (affirmed account 1 mid (d.date 1))
      (affirmed account 1 (circuit.view.atLevel 1) (d.date 1)) 6 ∧
    d.event t 1 4 ∧ ApprovalEffort.ready d account 6 14 t ∧
    ¬ ApprovalEffort.bypass d account 6 14 0 ∧
    (moreWays (thinking (day 0) account panel) (thinking (day t) account panel) ↔ t = 2) := by
  have le : 2 ≤ t := by omega
  have kept : preserve d account panel 0 t 4 6 := by
    rintro _ (rfl|rfl) ne _
    · constructor
      all_goals
        intro z _ ex
        rcases trial with rfl|rfl <;> simp [account,ideas,acts,d,stage] at ex ⊢
        all_goals grind [live]
    exact (ne rfl).elim
  have start : EnjoyingPower.reads d account mid 1 0 4 6 :=
    iff_of_false (by simp [account,d,stage,ideas,acts,live,pattern]) missing
  have cap : Capacity (bodily (day 0) account panel) 1 := by
    rw [sameBody]
    exact StrengthOfDesireTests.cap3
  have again := (EnjoyingPower.atEncounter circuit.view ground evidence.extended reg need
    (.inr rfl) six remove).mpr complete
  obtain ⟨_,_,known,iff,_⟩ :=
    III.p53 circuit.view ground reg need (.inr rfl) six (HelpfulImageTests.dated 1)
      (power 0) (power t) ⟨1,cap⟩ onlySix (isolated t le) kept mid start
  have free : ¬ ApprovalEffort.bypass d account 6 14 0 := by
    rintro ⟨req,law,_,_,acts⟩
    have here : frame.holds (d.date 0) 16 := account.sufficient _ _ law _ acts
    simp [frame,d,stage,live] at here
  have route := (good t le).standBy 6 (.inr rfl)
  refine ⟨again,⟨known,missing⟩,⟨rfl,.inr (.inl rfl),StrengthOfDesireTests.patternAt _ le⟩,
    route,free,?_,?_⟩
  · intro gain
    have on := (iff.mp gain).1.mpr known
    rcases trial with rfl|rfl
    · rfl
    exact (missing ((before 3 (.inr rfl)).mp on)).elim
  · rintro rfl
    exact iff.mpr ⟨after,missing,route,free⟩

theorem idle : ¬ moreWays (thinking (day 0) account panel) (thinking (day 3) account panel) :=
  mt (responses 3 (.inr rfl)).2.2.2.2.2.mp (by decide)

theorem replay : moreWays (thinking (day 0) account panel) (thinking (day 2) account panel) :=
  (responses 2 (.inl rfl)).2.2.2.2.2.mpr rfl

end SameBody

end Ethica.Proofs.III.EnjoyingPowerTests
