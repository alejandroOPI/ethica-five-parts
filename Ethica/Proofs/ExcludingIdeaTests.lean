import Ethica.Proofs.ExcludingIdea
import Ethica.Proofs.ExternalDurationTests

namespace Ethica.Proofs.III.ExcludingIdeaTests

open I II PartII PartIII ExternalDestruction ExcludingIdea

abbrev W := Bool × Nat
abbrev start : W := (true,0)

/-- Pair adjacent suppliers. Body 4 and affection 3 are present
through the last date, as are the mind 15 and its partner 16.
The threat 2 and its idea 9 occur at exhaustion. Object 7 and its
idea 24 occur on the other side of the present/absent distinction. -/
def atDate (pair : Nat) (v : W) (n : Nat) :=
  if pair = 0 then True
  else if pair = 4 ∨ 12 ≤ pair then v.1 = false
  else if pair = 1 ∨ pair = 5 then v.1 = true ∧ v.2 = 0
  else v.1 = true ∧ n ≤ v.2

def frame : Frame Nat Nat W := { DurationKnowledgeTests.frame with
  holds := fun v x => atDate ((x+1)/2) v 0 }

def clock : Scope frame Nat where
  present x v := atDate ((x+1)/2) v
  direct _ _ := False
  via y x := y ≠ x ∧ (y+1)/2 = (x+1)/2

theorem laws : DatedLaws clock where
  absolute _ _ _ _ no := no.elim
  transmits := by
    intro y x eq v n
    unfold clock
    simp only [eq.2]
    exact id

theorem live (v : W) (n : Nat) : LiveAt clock v n := by
  intro x mode on
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  let y := if x%2 = 0 then x-1 else x+1
  have pair : (y+1)/2 = (x+1)/2 := by unfold y; split <;> omega
  have diff : y ≠ x := by unfold y; split <;> omega
  have pos : y ≠ 0 := by unfold y; split <;> omega
  refine Or.inr ⟨y,⟨diff,fun sub => pos (Witness.only sub),⟨diff,pair⟩,.inr ⟨ne,?_⟩⟩,?_⟩
  · unfold y; split <;> omega
  · change atDate ((y+1)/2) v n
    rw [pair]
    exact on

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := by decide
  idea := SecondOrderTests.ideas.idea
  object := SecondOrderTests.ideas.object
  faithful := SecondOrderTests.ideas.faithful
  aspect := SecondOrderTests.ideas.aspect
  thinking := SecondOrderTests.ideas.thinking

def powers : Production frame where
  express := SecondOrderTests.products.express
  articulate := SecondOrderTests.products.articulate
  efficacy := SecondOrderTests.products.efficacy

def needs (x y : Nat) := x ≠ 0 ∧ y = if x = 3 then 4 else 0

def account : CausalAccount frame where
  rule x req := req = needs x
  exerts v y x := needs x y ∧ frame.holds v y ∧ frame.holds v x
  produces := by
    rintro x _ rfl _ ⟨ne,rfl⟩
    by_cases eq : x = 3
    · subst x
      exact .inr ⟨ne,.inl rfl⟩
    · exact .inl (ite_eq_right eq)
  external := by rintro x _ rfl _ ⟨ne,rfl⟩; split <;> omega
  present _ _ _ yes := yes.2.1
  covers := by
    intro v x on
    refine ⟨_,rfl,?_⟩
    rintro _ ⟨_,rfl⟩
    refine ⟨⟨by assumption,rfl⟩,?_,on⟩
    split
    · subst x
      exact on
    · exact True.intro
  sufficient := by
    rintro x _ rfl v all
    by_cases zero : x = 0
    · subst x
      exact True.intro
    exact (all _ ⟨zero,rfl⟩).2.2

theorem ground : Ground frame where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := ⟨start,0,True.intro,fun _ mem => (mem.2.1 (Witness.only mem.1).symm).elim⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := Witness.ground.unity
  fixed := Witness.ground.fixed
  abundant := Witness.ground.abundant
  joint := Witness.ground.joint
  endowed := Witness.ground.endowed

def observer (read : Nat → Nat) : Observer ideas W where
  act y := y = 15
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := start
  actual := by rintro _ rfl; exact ⟨rfl,Nat.le_refl _⟩
  fidelity := by
    intro x
    change atDate ((3*x+3+1)/2) start 0 → atDate ((x+1)/2) start 0
    simp [atDate]
    omega
  subject := 4
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by
    intro x eq
    change 3*x+3 = 15 at eq
    omega
  absent := ⟨(false,0),fun on => Bool.false_ne_true on.1⟩
  object := (· = 4)
  includes := rfl
  view _ v := (v.1,read v.2)

theorem registered (read : Nat → Nat) :
    Registration (observer read) account SecondOrderTests.event where
  dated := by rintro _ _ _ ⟨rfl,rfl⟩ _; exact Iff.rfl
  active := by
    rintro _ _ _ ⟨rfl,rfl⟩
    refine ⟨_,rfl,⟨by decide,rfl⟩,?_⟩
    rintro _ ⟨_,rfl⟩
    exact ⟨⟨by decide,rfl⟩,⟨rfl,Nat.le_refl _⟩,⟨rfl,Nat.le_refl _⟩⟩
  stable := by
    rintro _ _ _ ⟨rfl,rfl⟩ _ ⟨⟨_,rfl⟩,_⟩ v same
    -- Restrict exercised inputs to the actual rule of the event.
    have yes : v.1 = true := (congrArg Prod.fst same).symm
    exact ⟨⟨by decide,rfl⟩,⟨yes,Nat.zero_le _⟩,yes,Nat.zero_le _⟩

def evidence (read : Nat → Nat) : BodyEvidence (observer read) powers account 4 Unit where
  event := SecondOrderTests.event
  domain := (· = 4)
  q := SecondOrderTests.probe
  reg := registered read
  locality := SecondOrderTests.evidence.locality
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 4 ↔ v 4 := by simpa [SecondOrderTests.probe] using same 3 ()
    constructor
    · rintro ⟨x,yes,attr⟩
      have eq := left x yes
      subst x
      exact ⟨4,hit.mp yes,attr⟩
    · rintro ⟨x,yes,attr⟩
      have eq := right x yes
      subst x
      exact ⟨4,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := SecondOrderTests.evidence.realized
  extended := rfl
  felt := ⟨3,⟨rfl,rfl⟩,II.p12 _ ground (registered read) 4 rfl 3 ⟨rfl,rfl⟩⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change (if e % 3 = 0 then 0 else 1) = 1 ∨ (if e % 3 = 0 then 0 else 1) = 0
    split <;> simp
  add := SecondOrderTests.evidence.add
  channels := SecondOrderTests.evidence.channels
  identify := SecondOrderTests.evidence.identify

def world : World Nat where
  internalTo := Eq
  canDestroy z b := z = 2 ∧ b = 4
  expressesPower _ := True
  resists _ _ := False

def nature (_ : Nat) (_ : W) := ()

theorem mode : ModeWithGap clock 4 :=
  ⟨fun sub => (by decide : 4 ≠ 0) (Witness.only sub),
   fun always => Bool.false_ne_true (always (false,0) 0).1⟩

theorem supplyBody (z : Nat) (link : Link clock z 4) : z = 3 := by
  obtain ⟨ne,_,⟨_,pair⟩,_⟩ := link
  omega

theorem renewsHere (w : W) (z : Nat) (link : Link clock z 4)
    (_ : clock.present z w 0) : renews clock nature 4 z w 0 := by
  have eq := supplyBody z link
  subst z
  exact fun _ n _ _ _ _ _ =>
    ⟨(true,n+1),rfl,rfl,⟨rfl,Nat.zero_le _⟩,⟨rfl,Nat.le_refl _⟩⟩

theorem cut : cuts clock nature 4 start 0 1 1 := by
  apply byReserve (fun v _ => v.2) (fun _ => 1) 0
  · exact fun _ on => Nat.le_of_eq on.2
  · intro z link _ on
    have eq := supplyBody z link
    subst z
    exact on.2
  · exact fun _ _ => by decide

theorem causes : Link clock 2 1 :=
  ⟨by decide,fun sub => (by decide : 2 ≠ 0) (Witness.only sub),
    ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩

theorem exercise : ExternalDestruction.Exercise clock nature world where
  witness := by
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨start,0,1,1,by decide,mode,⟨rfl,Nat.le_refl _⟩,⟨rfl,rfl⟩,causes,cut,
      renewsHere,by rintro _ _ rfl _; exact Iff.rfl⟩

theorem path : Path frame.cause 4 2 :=
  .step (middle := 3) (.inr ⟨by decide,.inl rfl⟩) (.edge (.inr ⟨by decide,.inl rfl⟩))

theorem denies : excludes frame 7 4 :=
  fun _ off on => Bool.false_ne_true (off.symm.trans on.1)

/-- The same destructive episode with and without information
about the reserve. The external cause can be perceived even when
it actually terminates supply. The idea of 7 is genuinely possible
but incompatible with this mind. -/
theorem split :
    E3P5 world ∧ world.canDestroy 2 4 ∧ ¬ Compatible world 2 4 ∧
    Loss clock 4 start 0 1 ∧ ¬ excludes frame 2 4 ∧
    (observer id).sees (ideas.idea 2) ∧ ¬ (observer (fun _ => 0)).sees (ideas.idea 2) ∧
    frame.holds (false,0) (ideas.idea 7) ∧ ¬ (observer id).sees (ideas.idea 7) ∧
    ExcludingIdea.contrary frame (ideas.idea 7) (ideas.idea 4) ∧
    ¬ through ideas clock nature 4 2 := by
  obtain ⟨_,on,outside,absent⟩ := III.p10 ground (evidence id) laws live exercise
    (fun _ => Iff.rfl)
  have risk : world.canDestroy 2 4 := ⟨rfl,rfl⟩
  have separated := absent 7 (fun _ => Iff.rfl) denies
  have present : frame.holds start 2 := ⟨rfl,rfl⟩
  refine ⟨(III.p5 ground laws live exercise).2,risk,(outside _ risk).2.1,
    ⟨on,fun h => Nat.not_succ_le_self 0 h.2⟩,fun no => no start present on,
    ?_,?_,rfl,separated.1,separated.2,
    (outside _ risk).2.2 (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)⟩
  · apply Classical.byContradiction
    intro no
    obtain ⟨v,eq,off⟩ := (unseenIff ground (evidence id) (fun _ => Iff.rfl)
      present path).mp no
    exact off ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  · refine limited ground laws live (evidence (fun _ => 0)) mode on present causes cut
      (by decide) (renewsHere _) (fun _ => Iff.rfl) (fun _ => Iff.rfl) path ?_
    intro z link _ v _ _ here
    have eq := supplyBody z link
    subst z
    exact Prod.ext here.1.symm rfl

theorem certain (read : Nat → Nat) :
    ∀ v, (observer read).view 15 start = (observer read).view 15 v → frame.holds v 4 :=
  positive ground (evidence read) (e := 3) ⟨rfl,rfl⟩
    (by rintro _ rfl; exact ⟨by decide,rfl⟩)

open ActualEssence Sustaining

/-- Use the II.31 law of copying the supplier's schedule. In the
applications below the act at 15 agrees with all dates of 15. -/
abbrev Schedule := ExternalDurationTests.Schedule

def history : History frame W Schedule where
  initial := start
  source _ := 0
  divine _ := Witness.divine
  present _ _ := True
  acts := ExternalDurationTests.history.acts
  event x _ := x
  precedes _ := frame.cause

def mechanism : Mechanism frame Schedule Nat Prop where
  test := ExternalDurationTests.mechanism.test
  enabled := ExternalDurationTests.mechanism.enabled
  uses := ExternalDurationTests.mechanism.uses
  causal := ExternalDurationTests.mechanism.causal
  answer := ExternalDurationTests.mechanism.answer
  localAnswer := ExternalDurationTests.mechanism.localAnswer

theorem operation : Operation powers history mechanism where
  law := ExternalDurationTests.operation.law
  realizes := ExternalDurationTests.operation.realizes
  represent := ExternalDurationTests.operation.represent
  separate := ExternalDurationTests.operation.separate
  manifest := ExternalDurationTests.operation.manifest

def pair (x : Nat) := x = 15 ∨ x = 16

theorem send : Link clock 15 16 :=
  ⟨by decide,fun s => (by decide : 15 ≠ 0) (Witness.only s),
    ⟨by decide,rfl⟩,.inr ⟨by decide,.inr (.inl rfl)⟩⟩

theorem back : Link clock 16 15 :=
  ⟨by decide,fun s => (by decide : 16 ≠ 0) (Witness.only s),
    ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩

theorem supply : supplied clock pair := by
  rintro _ (rfl|rfl)
  · exact ⟨16,.inr rfl,back⟩
  · exact ⟨15,.inl rfl,send⟩

theorem needed : indispensable clock pair 15 := by
  rintro group subset ⟨x,mem⟩ inside
  rcases subset x mem with rfl|rfl
  · exact mem
  obtain ⟨z,member,link⟩ := inside 16 mem
  exact ((subset z member).resolve_right link.1) ▸ member

def report (day : Nat) : Output Nat Nat Prop :=
  fun x k _ => if x = 15 ∧ k = day then some 16 else none

theorem registers (day : Nat) (y : Nat) (edge : Link clock 15 y) :
    ∃ k, ∀ v, report day 15 k v = some y := by
  obtain ⟨ne,_,⟨_,eq⟩,_⟩ := edge
  have dest : y = 16 := by omega
  subst y
  exact ⟨day,fun _ => by simp [report]⟩

theorem tracks (v : W) (a : Schedule) (act : history.acts v 15 a) (j : Nat) :
    mechanism.test a j = True ↔ clock.present 15 v j := by
  have eq := (ExternalDurationTests.actIff v 15 a).mp act
  subst a
  change (15 = 0 ∨ v.1 = true ∧ j ≤ v.2) = True ↔ v.1 = true ∧ j ≤ v.2
  simp

theorem affirms :
    let yes := fun v => striving clock history mechanism (report 0) 15 v 16 0 True
    yes start ∧ (∀ v, yes v ↔ frame.holds v 4) ∧
    (∀ v, frame.holds v (ideas.idea 7) → ¬ yes v) ∧
    (observer id).sees (ideas.idea 2) := by
  obtain ⟨on,all,gone⟩ := affirmation ground (evidence id) laws live exercise (fun _ => Iff.rfl)
    operation supply needed (.inl rfl) (report 0) (registers 0) (n := 0)
    (fun _ => Iff.rfl) (z := 16) (j := 0) (yes := True) ⟨send,.edge back⟩ rfl
    (fun v a act => tracks v a act 0)
  exact ⟨on,all,gone 7 (fun _ => Iff.rfl) denies,split.2.2.2.2.2.1⟩

/-- Keep the full III.7 machinery, sending only tomorrow's answer.
It distinguishes a longer life from the current one. The returning
contribution no longer distinguishes present life from absence. -/
theorem tomorrowOnly :
    let display := striving clock history mechanism (report 1) 15
    (∃ z k v, display start z k v) ∧
    display start ≠ display (true,1) ∧ display start = display (false,0) ∧
    frame.holds start 4 ∧ ¬ frame.holds (false,0) 4 := by
  intro display
  obtain ⟨⟨z,k,v,hit,_⟩,_⟩ := III.p7 ground operation laws supply
    (needed.withdrawal supply (.inl rfl)) (report 1) (fun y via => registers 1 y via.1)
    (w := start) (n := 0) ⟨rfl,Nat.le_refl _⟩
  have read (w : W) (y j : Nat) (value : Prop) :
      display w y j value ↔ j = 1 ∧ y = 16 ∧ (w.1 = true ∧ 1 ≤ w.2) = value := by
    constructor
    · rintro ⟨_,rfl,_,sent,a,act,val⟩
      have eq := (ExternalDurationTests.actIff w 15 a).mp act
      subst a
      simp [report] at sent
      obtain ⟨rfl,rfl⟩ := sent
      change (15 = 0 ∨ w.1 = true ∧ 1 ≤ w.2) = value at val
      exact ⟨rfl,rfl,by simpa using val⟩
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨15,rfl,⟨send,.edge back⟩,rfl,_,(ExternalDurationTests.actIff w 15 _).mpr rfl,
        propext (or_iff_right (by decide : ¬ 15 = 0))⟩
  refine ⟨⟨z,k,v,hit⟩,?_,?_,⟨rfl,Nat.le_refl _⟩,fun on => Bool.false_ne_true on.1⟩
  · intro eq
    have later : display (true,1) 16 1 True := (read _ _ _ _).mpr ⟨rfl,rfl,by simp⟩
    rw [← eq] at later
    have no := ((read _ _ _ _).mp later).2.2
    simp at no
  · funext y j v
    apply propext
    simp [read,start]

/-- A retained image of the affection and a second entry checking
whether it is current. The same name for the retained image can
also occur in the record of a past event. Decoding the subject
matter of an image by itself does not date its object. -/
def about (w : W) (check : Bool) :=
  if check = true ∧ w.1 = false then 7 else 3

def book : EvidenceBook ideas W Bool where
  idea v k := ideas.idea (about v k)
  about := about

theorem decoded (v : W) (k : Bool) : book.correct v k := ideas.faithful _

/-- The positive grounds are all correctly decoded. Consulting
only the image licenses a mistake by lack of a defeater, although
the same observer's first view settles bodily presence. -/
theorem suggested :
    let denial := fun v => ¬ frame.holds v 4
    let prompt := (· = ideas.idea 3)
    let view := observer (fun _ => 0)
    view.sees (book.idea start false) ∧
    book.mistaken (fun stock => stock = (· = false)) prompt false denial start ∧
    ¬ book.assents (fun _ => True) prompt false denial start := by
  intro denial prompt view
  refine ⟨II.p12 view ground (registered _) 4 rfl 3 ⟨rfl,rfl⟩,⟨⟨rfl,?_⟩,
    fun absent => absent ⟨rfl,Nat.le_refl _⟩⟩,?_⟩
  · rintro ⟨_,rfl,licensed⟩
    exact licensed (false,0) (by rintro _ rfl; exact decoded start false)
      (fun on => Bool.false_ne_true on.1)
  · apply noAssent ground (evidence (fun _ => 0)) (e := 3) ⟨rfl,rfl⟩
      (by rintro _ rfl; exact ⟨by decide,rfl⟩) book (stock := (· = true))
      trivial (fun k _ => decoded start k)
    intro v same
    have eq : 3 = about v true := same true rfl
    refine Prod.ext ?_ rfl
    change true = v.1
    cases hv : v.1 <;> simp [about,hv] at eq ⊢

end Ethica.Proofs.III.ExcludingIdeaTests
