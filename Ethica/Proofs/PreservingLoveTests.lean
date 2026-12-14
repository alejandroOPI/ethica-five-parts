import Ethica.Proofs.PreservingLove
import Ethica.Proofs.RecallReliefTests

namespace Ethica.Proofs.III.PreservingLoveTests
open I II PartII AwareEffort Imagery PowerVariation HelpfulImage ImaginedAffection PursuingImages
open HelpfulImageTests HinderingImageTests SupportForImagesTests PreservingLove

abbrev loves := (encounter d (day 0) account panel 1 3).love 2 ()
abbrev work (n : Nat) := pursuit d scope history rule send (signature ideas) 3 n
abbrev mind (n : Nat) := thinking (day n) account panel

theorem originalLove : loves :=
  (loveIff ground need (power 0) (power 1)).mpr good

/-- The excluder 7 consumes the unit needed by the subject to
produce 5 or by either supplier 3 or 4 to help produce 6. -/
private def budget (a : Nat) (ha : panel a) : HinderingImage.Resource account o.subject a where
  limit _ := 1
  load z := if z = 7 then 1 else 0
  cost y := if a = 5 ∨ y = 3 ∨ y = 4 then 1 else 0
  joint := by
    intro w z y used contribution
    by_cases eq : z = 7
    · subst z
      have late : w.2 = Scene.fatigue := used.2
      rcases ha with rfl|rfl
      · exact (contribution.2.2 late).elim
      have no : ¬ (6 = 5 ∨ y = 3 ∨ y = 4) := by
        simp [account,acts,late] at contribution
        grind [live]
      rw [ite_eq_right no]
      decide
    rw [ite_eq_right eq]
    split <;> decide

theorem shortage (a) (ha : panel a) : conflicts d account against 4 2 a := by
  refine ⟨budget a ha,?_⟩
  rintro _ _ ⟨rfl,_⟩ req law
  rcases ha with rfl|rfl
  · exact ⟨1,need 5 (.inl rfl) _ law,by change 1 < 1 + 1; decide⟩
  change Rule 6 req at law
  cases law with
  | general _ _ _ bad => exact (bad rfl).elim
  | old => exact ⟨3,.inr rfl,by change 1 < 1 + 1; decide⟩
  | fresh => exact ⟨4,.inr rfl,by change 1 < 1 + 1; decide⟩

theorem clear : ¬ veto d 1 against 2 2 := by
  rintro ⟨_,ev,rfl,_⟩
  exact (by decide : Scene.recall ≠ Scene.fatigue) ev.2.2

theorem newOnly (a : Nat) (added : new (bodily (day 0) account panel)
    (bodily (day 1) account panel) a) : a = 6 := by
  rcases added.1.1 with rfl|yes
  · exact (added.2 ((actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩)).elim
  exact yes

/-- Trial 2 presents the loved thing although it has gone.
On trial 4 the attempted exclusion of III.13 succeeds. Even
though all marks remain, the investment of 14 in 16 is lost. -/
theorem twoReports :
    loves ∧ ¬ frame.holds (d.date 2) 2 ∧
    presents d 1 (signature ideas) against 1 3 2 2 ∧
    work 2 ∧ toward scope history rule send 11 14 (d.date 2) ∧
    moreWays (mind 0) (mind 2) ∧ new (mind 0) (mind 2) 16 ∧
    RecallReliefTests.tries ∧ presents d 1 RecallReliefTests.code against 2 6 4 4 ∧
    veto d 1 against 4 2 ∧ covered d 1 (signature ideas) 3 4 ∧
    ¬ presents d 1 (signature ideas) against 1 3 4 2 ∧
    new (mind 4) (mind 2) 16 ∧ decisive account (d.date 2) (d.date 4) 14 16 := by
  obtain ⟨tries,report,stop,_⟩ := RecallReliefTests.fulfilled
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨yes,effort,gain,no,_,_,a,z,_,act,origin,directed,up,down,withdrawn⟩ :=
    III.p19 ground op reg originalLove need (power 0) (power 1)
      (by decide : 1 ≤ 2) common
      ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩ clear
      useAgain (power _) (by
        intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated _ (by decide)) display (HelpfulImageTests.dated _) SupportForImagesTests.laws
      within joint minimal stop (fun a added => shortage a added.1.1) (by
        intro a added z ev origin
        rw [newOnly a added,carrierOnly 2 (by decide) z ev origin]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)
  have eq := carrierOnly 2 (by decide) z act.event origin
  subst z
  have eq : a = 6 := by
    obtain ⟨b,check,same⟩ := up.1.1
    have id : b = a := by simpa only [ideas.faithful] using congrArg ideas.object same
    subst b
    rcases check with rfl|ok
    · exact (up.2 ((correspondence ground need (power 0) _).mpr
        ⟨5,(actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩,rfl⟩)).elim
    exact ok
  subst a
  exact ⟨originalLove,active.1,yes,effort,directed,gain,up,tries,report,stop,
    HinderingImageTests.persists.2.2.2.2.2.1,no,down,withdrawn⟩

/-- With 5 as well as 6 competing for the resource we can take
trial 0 as a single intermediate standard for both transitions. -/
theorem singleStandard :
    loves ∧ moreWays (mind 0) (mind 2) ∧ moreWays (mind 4) (mind 0) := by
  have none (a) (present : bodily (day 4) account panel a) : False := by
    obtain ⟨eq,_,act⟩ := present
    exact blocked ground reg vetoed.2.2.2.2 (shortage a eq) (occurs act)
  refine ⟨originalLove,twoReports.2.2.2.2.2.1,commonStandard ground reg need (power 0) (power 4)
    vetoed.2.2.2.2 (shortage 5 (.inl rfl)) ((actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩)
    (k := 0) ⟨⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩,?_⟩
    (fun a yes => (none a yes).elim)⟩
  rintro k ⟨_,yes,_⟩
  exact Nat.le_of_not_gt fun pos => none _ (yes ⟨0,pos⟩)

/-- At idle recall the active route has a negative answer. All
marks have support, but the supported carrier no longer supplies
the gained thought. The repertoire equals the original standard. -/
theorem idle :
    loves ∧ presents d 1 (signature ideas) against 1 3 3 2 ∧ work 3 ∧
    ¬ account.exerts (d.date 3) 14 16 ∧ mind 0 = mind 3 ∧ ¬ moreWays (mind 0) (mind 3) := by
  have back := Sustaining.reaches SupportForImagesTests.laws.supply
    (minimal 14 (.inr rfl)) _ SupportForImagesTests.laws.own
  have directs := (direct ground op SupportForImagesTests.laws
    RecallReliefTests.effort.1 (.inr rfl) back).1
  have ev : d.event 3 1 4 := ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
  have dep := natureOfCause ground.cognition (show frame.cause 2 4 from
    .inr (.inl ⟨.inr rfl,.inr rfl⟩))
  have all : SupportForImages.background d 3 2 3 := by
    intro u req ne diff z _
    change edge u 3 at req
    change u ≠ 1 at diff
    have eq : u = 0 := by unfold edge at req; omega
    exact Or.inl eq
  refine ⟨originalLove,appears,fun key yes => ⟨4,ev,SupportForImages.carriesAll all
    (ImaginedAffection.actual d ground reg ev) dep key yes,directs⟩,
    by simp [account,d,stage,acts],sameMind,?_⟩
  rintro ⟨k,yes,no⟩
  exact no ((show mind 3 = mind 0 from sameMind.symm) ▸ yes)

/-- Suppose the observer reads the very trace left after the
departure as evidence that 2 is gone. The exclusion is sound
throughout the frame. The resulting veto defeats appearance but
does not take away the carrier's efficacy. Trial 2 realizes every
thought on the panel, so *no* trial supplies a higher standard. -/
def evidence (z x : Nat) := z = 4 ∧ x = 2

theorem unimpeded :
    loves ∧ (∀ z x, evidence z x → ∀ w, frame.holds w z → ¬ frame.holds w x) ∧
    veto d 1 evidence 2 2 ∧ ¬ presents d 1 (signature ideas) evidence 1 3 2 2 ∧
    work 2 ∧ account.exerts (d.date 2) 14 16 ∧ mind 2 16 ∧
    ¬ conflicts d account evidence 2 2 6 ∧
    (∀ n, ¬ moreWays (mind 2) (mind n)) := by
  have stop : veto d 1 evidence 2 2 :=
    ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,rfl,rfl⟩
  refine ⟨originalLove,?_,stop,defeated d ground reg stop,active.2.2.2.2.1,
    ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,active.2.1.1,
    fun clash => blocked ground reg stop clash ⟨rfl,.inr rfl⟩,?_⟩
  · rintro _ _ ⟨rfl,rfl⟩ w on
    change w.2 ≠ Scene.encounter
    exact (show pattern w.2 from on).elim
      (fun eq => by rw [show w.2 = .recall from eq]; decide)
      (by rintro (eq|eq) <;> rw [eq] <;> decide)
  rintro n ⟨k,⟨family,inRange,inj⟩,bad⟩
  apply bad
  refine ⟨family,fun j => ?_,inj⟩
  obtain ⟨a,check,eq⟩ := (inRange j).1
  apply (correspondence ground need (power 2) _).mpr
  refine ⟨a,(actionIff _ _).mpr ⟨check,?_⟩,eq⟩
  rcases check with rfl|rfl <;> simp [live,stage]

namespace Direct

open Sustaining SupportForImages

/-- Replay the very same exercises, erasing the labels of modes and
removing just the unused causal edge from object 2 to pattern 4.
The pattern still involves 2 in the order of conception. -/
def scene : Frame Nat Nat World :=
  { frame with has := fun x _ => x = 0, cause := fun x z => edge x z ∧ (x = 2 → z ≠ 4) }

def book : CausalAccount scene where
  rule := account.rule
  exerts := account.exerts
  produces := by
    intro z req law x part
    refine ⟨account.produces _ _ law _ part,?_⟩
    rintro rfl rfl
    change Rule 4 req at law
    cases law <;> simp at part
  external := account.external
  present := account.present
  covers := account.covers
  sufficient := account.sufficient

theorem basis : Ground scene := by
  have sub : Substance scene 0 := (ground.joint 0 0).elim fun s h => only h.1 ▸ h.1
  refine ⟨ground.classification,fun _ _ h => h.1,ground.existing,⟨book.reasons.substances⟩,
    fun _ _ a b ne => (ne ((only a).trans (only b).symm)).elim,?_,?_,
    ground.abundant,fun _ _ => ⟨0,sub,rfl,rfl⟩,fun _ h => ⟨0,only h⟩⟩
  · exact fun _ _ a b _ _ => iff_of_true (only a) (only b)
  · intro x y a b _
    rw [only a,only b]
    exact fun _ => Iff.rfl

def code : Ideas scene :=
  ⟨0,1,Nat.zero_ne_one,ideas.idea,ideas.object,ideas.faithful,ideas.aspect,ideas.thinking⟩
def viewer : Observer code World where
  act := o.act
  before := o.before
  asymmetric := o.asymmetric
  thinking := o.thinking
  now := o.now
  actual := o.actual
  fidelity := o.fidelity
  subject := o.subject
  a3 := o.a3
  focus := o.focus
  absent := o.absent
  object := o.object
  includes := o.includes
  view := o.view
def trials : Trials viewer Nat := ⟨d.date,d.actual,d.fidelity,d.event⟩
abbrev trial (n) := atTime trials n

theorem measured (n) : TrialsOfPower (trial n) book panel := by
  have p := power n
  exact ⟨⟨fun s => ⟨(p.reg.laws s).dated,(p.reg.laws s).active,(p.reg.laws s).stable⟩,
    p.reg.felt,p.reg.vary⟩,p.observed,p.remove⟩

theorem registered : trials.Registered book 1 :=
  ⟨fun n => (measured n).reg.laws (),reg.felt,reg.vary⟩

theorem noPath : ¬ Path scene.cause 2 4 := by
  let reachable (x : Nat) := x = 2 ∨ x = 3 ∨ x = 6
  have step {x y : Nat} (h : scene.cause x y) (hx : reachable x) : reachable y := by
    simp only [scene,edge] at h
    unfold reachable at *
    omega
  have closed {x y} (p : Path scene.cause x y) (hx : reachable x) : reachable y := by
    induction p with
    | edge h => exact step h hx
    | step h _ ih => exact ih (step h hx)
  exact fun path => (by decide : ¬ (4 = 2 ∨ 4 = 3 ∨ 4 = 6)) (closed path (.inl rfl))

private theorem unlabelled (x : Nat) (test : Test Nat Nat) :
    evaluate scene (code.idea x) test ↔ evaluate scene (code.idea 1) test := by
  induction test with
  | feature | affection => simp [evaluate,scene,frame,Witness.frame,code,ideas]
  | negate _ ih => exact not_congr ih
  | both _ _ l r => exact and_congr l r

private theorem blindAt (n) (ev : trials.event n 1 4) : ¬ DetectsOmissions trials 1 n := by
  have missing : ¬ current trials 1 n 8 := by
    rintro ⟨z,_,h⟩
    simp [IdeaOrder,code,ideas,scene,frame,edge] at h
  intro detect
  obtain ⟨test,hit,none⟩ := detect 8 missing
  exact none 1 ⟨4,ev,by
    simp [IdeaOrder,code,ideas,scene,frame,edge]⟩ ((unlabelled 8 test).mp hit)

theorem blind : ¬ DetectsOmissions trials 1 2 :=
  blindAt 2 ⟨rfl,.inr (.inl rfl),.inl rfl⟩

def episode : Scope scene Nat := ⟨scope.present,scope.direct,scope.via⟩
private theorem link {x y} (h : Link scope x y) : Link episode x y :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,by
    have mem : group y := h.2.2.1.1
    rcases mem with rfl|rfl <;> omega⟩

theorem essential (z) (mem : group z) : indispensable episode group z := by
  intro subset incl existsOne supply
  apply minimal z mem subset incl existsOne
  intro x hx
  obtain ⟨y,hy,h⟩ := supply x hx
  exact ⟨y,hy,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem jointLaws : Laws episode name quiet send 11 group where
  dates := ⟨fun _ _ _ _ no => no.elim,SupportForImagesTests.laws.dates.transmits⟩
  live := fun _ _ _ _ here =>
    .inr ⟨_,link (partner here.1).2.2,(partner here.1).1,here.2⟩
  attack := ⟨fun _ _ no => no.elim⟩
  supply := fun _ yes => ⟨_,(partner yes).1,link (partner yes).2.2⟩
  needed := essential _ (.inl rfl)
  own := .inl rfl
  register := fun y h => SupportForImagesTests.laws.register y ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  mode := SupportForImagesTests.laws.mode
  step := fun _ _ _ _ _ u _ _ _ _ now _ => ⟨u,rfl,rfl,now,now⟩
  earlier := SupportForImagesTests.laws.earlier

def actions : History scene World Prop where
  initial := history.initial
  source := history.source
  divine _ := by
    obtain ⟨g,rooted⟩ := I.root basis
    change Divine scene 0
    exact only rooted.1.1.1 ▸ rooted.1.1
  present := history.present
  acts := history.acts
  event := history.event
  precedes w := EventOrder scene history.event (history.acts w)

def device : Mechanism scene Prop Unit Prop where
  test := rule.test
  enabled := rule.enabled
  uses := rule.uses
  causal u v h := ⟨rule.causal u v h,by
    have mem : group v.1 := h.1
    rcases mem with eq|eq <;> omega⟩
  answer := rule.answer
  localAnswer := rule.localAnswer

def productive : Production scene :=
  ⟨powers.express,powers.articulate,fun _ _ _ sub _ _ =>
    ⟨.inl (only sub),fun bad => ((by decide : (0 : Nat) ≠ 2) ((only sub).symm.trans bad)).elim⟩⟩
theorem operation : Operation productive actions device :=
  ⟨op.law,fun _ _ _ => trivial,op.represent,op.separate,op.manifest⟩

private theorem noAnalysisAt (n) (ev : trials.event n 1 4) :
    ¬ FiniteAnalysis scene (trials.event n 1) := by
  have dep : scene.needs 4 2 := .inr (.inl ⟨.inr rfl,.inr rfl⟩)
  intro ok
  exact noPath (recover (x := 2) (z := 4) basis code
    (narrowAnalysis ok (by rintro _ rfl; exact ev)) (by
      simpa only [IdeaOrder,code.faithful] using dep)).2

private theorem uniqueAtRecall (z) (event : trials.event 2 1 z) (has : IncludesNature scene z 2) : z = 4 :=
  carrierOnly 2 (by decide) z event (natureOfNeed has.1)

private theorem replayAtRecall : Replay trials book panel 2 3 1 2 :=
  ⟨useAgain.partners,fun z now h => useAgain.substitute z now (natureOfNeed h.1),
    fun z now h => useAgain.ready z now (natureOfNeed h.1)⟩

private def reflection : Form.Display viewer := ⟨display.write,display.read⟩

private theorem withinRecall (v) (same : reflection.atLevel 1 (trials.date 2) = reflection.atLevel 1 v)
    (_ : scene.holds v 11) : episode.present 11 v 0 := by
  have eq : trials.date 2 = v := (reflection.same _ _ _).mp same
  exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩

/-- On day two every earlier requirement is still available.
The unencountered 8 is indistinguishable from 1. Thus general
omission detection fails even though the historical test holds. -/
private theorem historyAtRecall : DetectsEarlier trials 1 2 := by
  rintro j _ u ⟨z,ev,order⟩ missing
  apply False.elim
  apply missing
  have four : trials.event 2 1 4 := ⟨rfl,.inr (.inl rfl),.inl rfl⟩
  have six : trials.event 2 1 6 := ⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩
  simp only [IdeaOrder,code.faithful] at order
  change edge u z at order
  have which : z = 3 ∨ z = 4 ∨ z = 7 ∨ panel z := ev.2.1
  have pair : edge u 4 ∨ edge u 6 := by
    rcases which with rfl|rfl|rfl|rfl|rfl <;> simp [edge] at order ⊢ <;> grind
  rcases pair with key|key
  · exact ⟨4,four,by simpa only [IdeaOrder,code.faithful] using (show scene.needs 4 u from key)⟩
  · exact ⟨6,six,by simpa only [IdeaOrder,code.faithful] using (show scene.needs 6 u from key)⟩

/-- A genuine omission on day three. The contribution of 3 was
required for 6 at recall. Removing labels leaves all the event
records unchanged, yet loses the test distinguishing 3 from 1. -/
theorem missedInput :
    current d 1 2 3 ∧ ¬ current d 1 3 3 ∧
    DetectsEarlier d 1 3 ∧
    (∃ test, evaluate frame (ideas.idea 3) test ∧
      ∀ y, current d 1 3 y → ¬ evaluate frame (ideas.idea y) test) ∧
    ¬ DetectsEarlier trials 1 3 ∧
    presents d 1 (signature ideas) excludes 1 3 3 2 ∧
    ¬ Replay d account panel 2 3 1 3 := by
  have old : current d 1 2 3 := by
    refine ⟨6,⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩,?_⟩
    simp [IdeaOrder,ideas,frame,edge]
  have missing : ¬ current d 1 3 3 := by
    rintro ⟨z,ev,req⟩
    have eq : z = 6 := by simpa [IdeaOrder,ideas,frame,edge] using req
    subst z
    exact (by simp [live] : ¬ live (true,.idle) 6) ev.2.2
  have detect := earlier d (small 3)
  obtain ⟨_,shown,_,_,_,ev,_,_,_,idle,_⟩ := neutral
  refine ⟨old,missing,detect,detect 2 (by decide) 3 old missing,?_,shown,idle⟩
  intro labels
  obtain ⟨test,yes,none⟩ := labels 2 (by decide) 3 old missing
  exact none 1 ⟨4,ev,by simp [IdeaOrder,code,ideas,scene,frame,edge]⟩ ((unlabelled 3 test).mp yes)

/-- Exercise III.12 on the unlabelled trial. Both powers grow
and the mind supports the image. Even an alternative carrier
cannot give the stronger causal attribution of that growth. -/
theorem pursuitWithoutAttribution :
    Ground scene ∧ DetectsEarlier trials 1 2 ∧ ¬ DetectsOmissions trials 1 2 ∧
    ¬ FiniteAnalysis scene (trials.event 2 1) ∧ ¬ Path scene.cause 2 4 ∧
    presents trials 1 (signature code) against 1 3 2 2 ∧
    Path scene.cause 2 6 ∧
    new (thinking (trial 0) book panel) (thinking (trial 2) book panel) 16 ∧
    pursuit trials episode actions device send (signature code) 3 2 ∧
    toward episode actions device send 11 14 (trials.date 2) ∧
    moreWays (thinking (trial 0) book panel) (thinking (trial 2) book panel) ∧
    ¬ Gain trials (trial 0) book panel 2 2 := by
  have ev : trials.event 2 1 4 := ⟨rfl,.inr (.inl rfl),.inl rfl⟩
  have first : BodilyDispositions.contact trials.event book trials.date 1 1 2 3 := hit
  have report : presents trials 1 (signature code) against 1 3 2 2 := by
    apply (marksIff trials basis registered first (by decide) clear).mpr
    rintro key ⟨u,order,yes⟩
    refine ⟨4,ev,u,?_,yes⟩
    simp only [IdeaOrder,code.faithful] at order ⊢
    simpa [scene,frame,edge] using order
  have added : new (bodily (day 0) account panel) (bodily (day 1) account panel) 6 := by
    simp [new,actionIff,panel,live,stage]
  obtain ⟨path,fresh,_,work,⟨z,act,source,route,_⟩,growth⟩ :=
    III.p12 (before := trial 0) (a := 6) basis operation registered report historyAtRecall common need first added good.other
      replayAtRecall (measured 0) (measured 2)
      (by intro z now h; rw [uniqueAtRecall z now h]; exact isolated _ (by decide))
      reflection (fun w => HelpfulImageTests.dated 1 w) jointLaws withinRecall joint essential
  have eq := uniqueAtRecall z act.event source
  subst z
  refine ⟨basis,historyAtRecall,blind,noAnalysisAt 2 ev,noPath,report,path,fresh,work,
    route,growth original,?_⟩
  rintro ⟨_,y,a,event,_,chain,gain,req,law,own,mem,acts⟩
  have member : group (y+10) := joint _ gain req law own acts _ mem
  have cases : y = 3 ∨ y = 4 ∨ y = 7 ∨ panel y := event.2.1
  unfold group at member
  unfold panel at cases
  have eq : y = 4 := by omega
  exact noPath (eq ▸ chain)

/-- The full III.19 inference survives both failures. The original
encounter still causes the extra act. Its object is absent during
the revival and has no causal path to the new carrier. -/
theorem twoReports :
    Ground scene ∧ ¬ DetectsOmissions trials 1 2 ∧
    ¬ FiniteAnalysis scene (trials.event 2 1) ∧ ¬ Path scene.cause 2 4 ∧
    (encounter trials (trial 0) book panel 1 3).love 2 () ∧
    ¬ scene.holds (trials.date 2) 2 ∧
    presents trials 1 (signature code) against 1 3 2 2 ∧
    pursuit trials episode actions device send (signature code) 3 2 ∧
    moreWays (thinking (trial 0) book panel) (thinking (trial 2) book panel) ∧
    ¬ presents trials 1 (signature code) against 1 3 4 2 ∧
    ∃ a, Path scene.cause 2 a ∧ Actual trials book 1 2 4 ∧ IncludesNature scene 4 2 ∧
      toward episode actions device send 11 14 (trials.date 2) ∧
      new (thinking (trial 4) book panel) (thinking (trial 2) book panel) (code.idea a) ∧
      decisive book (trials.date 2) (trials.date 4) 14 (code.idea a) := by
  have ev : trials.event 2 1 4 := ⟨rfl,.inr (.inl rfl),.inl rfl⟩
  have dep : scene.needs 4 2 := .inr (.inl ⟨.inr rfl,.inr rfl⟩)
  have gap := noAnalysisAt 2 ev
  have love : (encounter trials (trial 0) book panel 1 3).love 2 () := originalLove
  have tight (a) (added : new (bodily (trial 0) book panel) (bodily (trial 1) book panel) a) :
      conflicts trials book against 4 2 a := by
    obtain ⟨cost,over⟩ := shortage a added.1.1
    exact ⟨⟨cost.limit,cost.load,cost.cost,cost.joint⟩,over⟩
  obtain ⟨yes,effort,gain,no,_,_,a,z,path,act,origin,directed,_,lost,withdrawn⟩ :=
    III.p19 basis operation registered love need (measured 0) (measured 1)
      (by decide : 1 ≤ 2) common ⟨4,ev,dep⟩ clear replayAtRecall (measured 2)
      (by intro z now h; rw [uniqueAtRecall z now h]; exact isolated _ (by decide))
      reflection (fun w => HelpfulImageTests.dated 1 w) jointLaws withinRecall joint essential
      vetoed.2.2.2.2 tight (by
        intro a added z now h
        rw [newOnly a added,uniqueAtRecall z now h]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)
  have eq := uniqueAtRecall z act.event origin
  subst z
  exact ⟨basis,blind,gap,noPath,love,by change Scene.recall ≠ Scene.encounter; decide,yes,effort,gain,no,a,path,act,origin,
    directed,lost,withdrawn⟩

open HinderingImage RecallRelief

/-- The same history reaches a request on day three. The original
encounter involves object 2, but the present pattern affords no
causal attribution to it. Immediate requirements serve as marks. -/
theorem unattributed :
    Ground scene ∧ ¬ DetectsOmissions trials 1 3 ∧
    ¬ FiniteAnalysis scene (trials.event 3 1) ∧ ¬ Path scene.cause 2 4 ∧
    presents trials 1 scene.needs against 1 3 3 2 ∧
    ¬ Constraint trials (trial 2) book question 3 2 6 4 ∧
    Restraint trials (trial 2) book question 3 6 4 ∧
    Request episode actions device send RecallReliefTests.keys 11 (trials.date 3) 4 ∧
    Attempt episode actions device send RecallReliefTests.keys 11 (trials.date 3)
      RecallReliefTests.memory 3 2 := by
  have ev : trials.event 3 1 4 := ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
  have gap := noAnalysisAt 3 ev
  have absent : ¬ Constraint trials (trial 2) book question 3 2 6 4 := by
    rintro ⟨⟨z,act,origin,path⟩,_⟩
    have eq := carrierOnly 3 (by decide) z act.event (natureOfNeed origin.1)
    exact noPath (eq ▸ path)
  have original : scene.needs 3 2 := .inr (.inl ⟨.inl rfl,.inr rfl⟩)
  have first : BodilyDispositions.contact trials.event book trials.date 1 1 2 3 := hit
  have image : presents trials 1 scene.needs against 1 3 3 2 := by
    apply (II.p17 trials basis registered first (.inr rfl) ⟨2,original⟩ (by decide) ?_).mpr
    · intro k key
      refine ⟨4,ev,?_⟩
      change edge k 3 at key
      change edge k 4
      simp [edge] at key ⊢
      exact key
    · rintro ⟨_,now,rfl,_⟩
      exact vetoed.2.1 now
  let price : Resource book viewer.subject 6 :=
    ⟨resource.limit,resource.load,resource.cost,resource.joint⟩
  have paid : competesForMark trials price scene.needs 3 3 := fun req law =>
    ⟨2,original,fun z now key => tight 3 (by decide) z now (natureOfNeed key) req law⟩
  have check (n) : TrialsOfPower (trial n) book question :=
    ⟨(measured n).reg,fun _ ok => (measured n).observed _ ⟨.inr ok.1,ok.2⟩,
      fun s _ ok => (measured n).remove s _ (.inr ok)⟩
  let reflection : Form.Display viewer := ⟨display.write,display.read⟩
  have within (v) (same : reflection.atLevel 1 (trials.date 3) = reflection.atLevel 1 v)
      (_ : scene.holds v 11) : episode.present 11 v 0 := by
    have eq : trials.date 3 = v := (reflection.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inr rfl⟩
  have opposed (w) : scene.holds w 4 → ¬ scene.holds w 2 := by
    simp [scene,frame,live,pattern]
    grind
  obtain ⟨loss,_,_,ask,_,effort⟩ := III.p13 (d := trials) (arch := RecallReliefTests.memory)
    (keys := RecallReliefTests.keys) (j := 2) (y := 4) basis operation registered image
    test (check 2) (check 3) baseline (matched 3) paid reflection (fun w => HelpfulImageTests.dated 1 w)
    jointLaws within (link (partner (z := 14) (.inr rfl)).2.2) (essential _ (.inr rfl))
    ⟨(),rfl,fun _ => rfl,RecallReliefTests.monitor⟩ (by decide) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => id) opposed
  exact ⟨basis,blindAt 3 ev,gap,noPath,image,absent,loss,ask,effort⟩

end Direct
namespace Compensation

/-- Keep the very same subject, history and excluder. Count zero, one
or both of the responses exercised only during fatigue. The panel
is fixed across all four dates of each comparison. -/
def wide (k a : Nat) := panel a ∨ (a = 8 ∧ 1 ≤ k) ∨ (a = 9 ∧ 2 ≤ k)

abbrev thoughts (k n) := thinking (day n) account (wide k)

theorem needed (k) : requiresBody account o.subject (wide k) := by
  rintro a (old|⟨rfl,_⟩|⟨rfl,_⟩) req law
  · exact need _ old req law
  all_goals
    change Rule _ req at law
    cases law <;> simp_all [o]

private theorem early {k n a} (time : n ≤ 2) (marked : wide k a)
    (on : frame.holds (d.date n) a) : panel a := by
  rcases marked with old|⟨rfl,_⟩|⟨rfl,_⟩
  · exact old
  all_goals
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl <;>
      simp [frame,d,live,stage] at on

private theorem measured (k n) (time : n ≤ 2) :
    TrialsOfPower (day n) account (wide k) := by
  refine ⟨(power n).reg,?_,?_⟩
  · rintro a ⟨marked,s,hit⟩
    exact (power n).observed a ⟨early time marked (occurs hit),s,hit⟩
  · intro s a marked on
    exact (power n).remove s a (early time marked on) on

private theorem bodyEq (k n) (time : n ≤ 2) :
    bodily (day n) account (wide k) = bodily (day n) account panel := by
  funext a
  apply propext
  constructor
  · rintro ⟨marked,s,hit⟩
    exact ⟨early time marked (occurs hit),s,hit⟩
  · exact fun ⟨old,on⟩ => ⟨.inl old,on⟩

private theorem thoughtEq (k n) (time : n ≤ 2) : thoughts k n = mind n := by
  funext y
  apply propext
  rw [thoughts,mind,correspondence ground (needed k) (measured k n time),
    bodyEq k n time,correspondence ground need (power n)]

private theorem again (k) : Replay d account (wide k) 2 3 1 2 := by
  refine ⟨?_,?_,?_⟩
  · rintro a (old|⟨rfl,_⟩|⟨rfl,_⟩)
    · exact useAgain.partners a old
    all_goals simp [apart,d,stage,account,acts,live]
  · rintro z ev dep a (old|⟨rfl,_⟩|⟨rfl,_⟩) req law uses
    · exact useAgain.substitute z ev dep a old req law uses
    all_goals
      have bad := account.produces _ _ law _ uses
      simp [frame,edge] at bad
  · rintro z ev dep a (old|⟨rfl,_⟩|⟨rfl,_⟩)
    · exact useAgain.ready z ev dep a old
    all_goals simp [account,d,stage,acts,live]

/-- The full premises of III.19 hold on each panel. Even when a
replacement is available, the same invested thought 16 is lost. -/
theorem reports (k) :
    (encounter d (day 0) account (wide k) 1 3).love 2 () ∧
    presents d 1 (signature ideas) against 1 3 2 2 ∧ work 2 ∧
    moreWays (thoughts k 0) (thoughts k 2) ∧
    ¬ presents d 1 (signature ideas) against 1 3 4 2 ∧
    new (thoughts k 4) (thoughts k 2) 16 ∧
    (moreWays (thoughts k 4) (thoughts k 0) ↔
      moreWays (replacement d (day 0) account (wide k) 1 4)
        (new (thoughts k 4) (thoughts k 0))) ∧
    (noNewSupply d account (wide k) 1 4 →
      moreWays (thoughts k 4) (thoughts k 2) ∧
      (moreWays (thoughts k 4) (thoughts k 0) ↔
        ∃ y, new (thoughts k 4) (thoughts k 0) y)) := by
  have first := measured k 1 (by decide)
  have base := measured k 0 (by decide)
  have love := (loveIff ground (needed k) base first (x := 2) (e := 3)).mpr (by
    refine ⟨good.contact,?_,fun a mark hit => good.other a (early (n := 1) (by decide) mark hit) hit⟩
    rw [bodyEq k 0 (by decide),bodyEq k 1 (by decide)]
    exact original)
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  have old (a) (added : new (bodily (day 0) account (wide k))
      (bodily (day 1) account (wide k)) a) :
      new (bodily (day 0) account panel) (bodily (day 1) account panel) a := by
    rwa [bodyEq k 0 (by decide),bodyEq k 1 (by decide)] at added
  obtain ⟨yes,effort,gain,no,cost,strict,a,z,_,act,origin,_,up,down,_⟩ :=
    III.p19 ground op reg love (needed k) base first (by decide : 1 ≤ 2) common
      ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩ clear
      (again k) (measured k 2 (by decide)) (by
        intro z ev origin s a mark hit
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated 2 (by decide) s a (early (n := 2) (by decide) mark hit) hit)
      display (HelpfulImageTests.dated _) SupportForImagesTests.laws within (by
        intro y fresh
        change new (thoughts k 0) (thoughts k 2) y at fresh
        rw [thoughtEq k 0 (by decide),thoughtEq k 2 (by decide)] at fresh
        exact joint y fresh)
      minimal vetoed.2.2.2.2 (fun a added => shortage a (old a added).1.1) (by
        intro a added z ev origin
        rw [newOnly a (old a added),carrierOnly 2 (by decide) z ev origin]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)
  have eq : a = 6 := by
    change new (thoughts k 0) (thoughts k 2) (ideas.idea a) at up
    rw [thoughtEq k 0 (by decide),thoughtEq k 2 (by decide)] at up
    obtain ⟨b,check,same⟩ := up.1.1
    have id : b = a := by simpa only [ideas.faithful] using congrArg ideas.object same
    subst b
    rcases check with rfl|ok
    · exact (up.2 ((correspondence ground need (power 0) _).mpr
        ⟨5,(actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩,rfl⟩)).elim
    exact ok
  subst a
  exact ⟨love,yes,effort,gain,no,down,cost,strict⟩

private theorem baseline (k y) : thoughts k 0 y ↔ y = 15 := by
  rw [thoughtEq k 0 (by decide),mind,correspondence ground need (power 0)]
  simp only [actionIff,panel,or_and_right,exists_or,and_assoc,exists_eq_left]
  simp [stage,live,ideas,eq_comm]

private theorem recalled (k y) : thoughts k 2 y ↔ y = 15 ∨ y = 16 := by
  rw [thoughtEq k 2 (by decide),mind,correspondence ground need (power 2)]
  simp only [actionIff,panel,or_and_right,exists_or,and_assoc,exists_eq_left]
  simp [stage,live,ideas,eq_comm]

theorem late (k y) : thoughts k 4 y ↔ (y = 18 ∧ 1 ≤ k) ∨ (y = 19 ∧ 2 ≤ k) := by
  constructor
  · rintro ⟨⟨a,mark,rfl⟩,_,act⟩
    have on := d.fidelity 4 a (occurs act)
    rcases mark with (rfl|rfl)|⟨rfl,h⟩|⟨rfl,h⟩
    · exact (on.2 rfl).elim
    · simp [frame,d,live,stage] at on
    · exact .inl ⟨rfl,h⟩
    · exact .inr ⟨rfl,h⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨⟨8,.inr (.inl ⟨rfl,h⟩),rfl⟩,(),_,Rule.restIdea,rfl,
        by rintro _ rfl; exact ⟨rfl,rfl,rfl⟩⟩
    · exact ⟨⟨9,.inr (.inr ⟨rfl,h⟩),rfl⟩,(),_,Rule.withdrawIdea,rfl,
        by rintro _ rfl; exact ⟨rfl,rfl,rfl⟩⟩

/-- With only the original responses, both comparisons are strict. -/
theorem fall :
    moreWays (thoughts 0 4) (thoughts 0 2) ∧ moreWays (thoughts 0 4) (thoughts 0 0) := by
  have same : noNewSupply d account (wide 0) 1 4 := by
    intro a mark req law own used
    have check : panel a := by simpa [wide] using mark
    exact (blocked ground reg vetoed.2.2.2.2 (shortage a check)
      (occurs (show IdeaEvents.input account (d.date 4) 1 a from ⟨req,law,own,used⟩))).elim
  obtain ⟨_,_,_,_,_,_,_,strict⟩ := reports 0
  exact ⟨(strict same).1,(strict same).2.mpr ⟨15,(baseline _ _).mpr rfl,by rw [late]; decide⟩⟩

/-- One compensating exercise matches the original standard. Two
match even the expanded repertoire, though 16 itself is still lost. -/
theorem offset :
    new (thoughts 1 4) (thoughts 1 2) 16 ∧ ¬ moreWays (thoughts 1 4) (thoughts 1 0) ∧
    new (thoughts 2 4) (thoughts 2 2) 16 ∧ ¬ moreWays (thoughts 2 4) (thoughts 2 2) := by
  refine ⟨(reports 1).2.2.2.2.2.1,?_,(reports 2).2.2.2.2.2.1,?_⟩
  · rintro ⟨k,⟨a,ok,inj⟩,no⟩
    exact no ⟨fun j => a j + 3,fun j => (late _ _).mpr (by
      have := (baseline _ _).mp (ok j); dsimp only; omega),fun _ _ eq => inj (Nat.add_right_cancel eq)⟩
  · rintro ⟨k,⟨a,ok,inj⟩,no⟩
    exact no ⟨fun j => a j + 3,fun j => (late _ _).mpr (by
      have := (recalled _ _).mp (ok j); dsimp only; omega),fun _ _ eq => inj (Nat.add_right_cancel eq)⟩

end Compensation
end Ethica.Proofs.III.PreservingLoveTests
