import Ethica.Proofs.ReversalTests
import Ethica.Proofs.StrengthTests
import Ethica.Proofs.EchoTests

namespace Ethica.Proofs.III.RehearsingTests

open PartIII Affect StrengthTests StrivingTests ReversalTests ImitationTests
  EndeavourTests Recruitment

noncomputable section

/-- One loss from baseline, one gain for each of two signs. -/
def scene : Scene Nat := { trial 1 with
  option b := if b then 0 else 1
  different := by decide }

open Classical in
def progress : Disposition Bool where
  State := Nat
  a := OutlookTests.expanding
  state input := if input true then (if input false then 3 else 2) else 1
  fixed _ _ := rfl

def meeting : Rehearsal where
  toDisplay := { EchoTests.display true with
    own := progress
    depicted := progress
    sameBody := fun _ => rfl }
  alike _ := ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  accurate c _ := EchoTests.shownBoth true c
  openMarks _ _ := id

theorem start : meeting.start = 1 := by
  simp only [Rehearsal.start,Disposition.number,meeting,progress,ite_false]
  rfl

theorem finish : meeting.finish = 3 := by
  have all (c) : meeting.shown c := EchoTests.shownBoth true c
  change progress.number meeting.shown = 3
  simp only [Disposition.number,progress,all true,all false,ite_true]
  rfl

/-- Person 3 is the original sender. A witness (person 5) can
bring back either the first sign alone or both signs. -/
def witness (both : Bool) : Testimony meeting (1 : Nat) 3 where
  different := by decide
  now := 1
  acted _ := False
  explains _ _ := False
  direct _ := True
  memory _ := Sum.elim (· = (5 : Nat)) (fun c => c = true ∨ both = true)

def encounter (both : Bool) : Exchange Nat Choice where
  c := scene
  d := meeting
  sameSelf := HEq.rfl
  sameOther := HEq.rfl
  who x := x = (1 : Nat)
  r := witness both
  clear _ _ := Or.inl trivial
  unearned := by rintro _ _ ⟨_,_,bad,_⟩; exact bad
  harm := project false
  help := project true
  tests := [1]
  retreat := Or.inl rfl
  threat := body false
  targeted := peace.targeted
  notices := peace.notices
  hostile := registers _
  receptive _ := gain
  sensitivity := 1
  active := Nat.zero_lt_one
  episode := peace.episode
  exclude := peace.exclude
  now := 1

variable (both aid : Bool)

theorem hate : (encounter both).hated :=
  (scene.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).2.mpr (by change 0 < 2; decide)

theorem welcomeBack : (encounter both).incoming true := by
  apply (withCausesIff _ _ _ true).mpr
  have more : meeting.start < meeting.finish := by rw [start,finish]; decide
  exact ⟨(meeting.depicted.direction meeting.shown).2.2.1.mpr ((meeting.depicted.direction _).1.mpr more),rfl⟩

theorem fit : (encounter both).matching 3 := ⟨start.symm,finish.symm,rfl⟩

def actions (assign : Nat → Nat) : Recruitment scene Claim := { program 1 assign with }

theorem distinct (b : Bool) (x : Nat) : (actions id).separate b x := by
  refine ⟨fun i _ => ⟨i,rfl⟩,fun i j _ _ eq => ?_⟩
  have same : partner b i = partner b j := Option.some.inj (congrArg Prod.snd eq)
  cases b <;> simp [StrengthTests.partner] at same <;> omega

def contestOf : Contest (encounter both) Claim where
  finish := 3
  fit := fit both
  acts := actions id
  production := I.Witness.production
  laws := laws
  mark b _ x := x = (4 : Nat) ∧ (b = false ∨ aid = true)
  power b := if b then 2 else 1
  count := by
    rintro (_|_)
    · exact (actions id).measure laws false 0 (by change 0 < 1; decide)
        (fun _ => Or.inl rfl) (distinct _ _)
    · exact (actions id).measure laws true 3 (by change 0 < 2; decide)
        (by simp) (distinct _ _)

theorem linked (b : Bool) :
    (contestOf both aid).paired b ↔ b = false ∨ aid = true := by
  let k := contestOf both aid
  constructor
  · rintro ⟨_,_,⟨_,_,_,hit⟩,_⟩
    exact hit
  · intro yes
    obtain ⟨f,inside,_⟩ := (k.count b).1
    have pos : 0 < k.power b := by cases b <;> exact Nat.zero_lt_succ _
    exact ⟨(4 : Nat),0,⟨_,inside ⟨0,pos⟩,rfl,yes⟩,Nat.zero_lt_one,
      Or.inl ⟨rfl,Or.inr rfl⟩,Or.inl ⟨rfl,Or.inl rfl⟩⟩

theorem quiet : ¬ (encounter both).reminder := ReversalTests.quiet welcome HEq.rfl HEq.rfl

theorem decisive :
    (contestOf both aid).power false < (contestOf both aid).power true := Nat.lt_succ_self _

theorem clear : (contestOf both false).erased :=
  ((contestOf both false).victory (hate both) (welcomeBack both) (decisive both false)).2.mpr
    ⟨quiet both,fun paired => ((linked both false true).mp paired).elim
      (Ne.symm Bool.false_ne_true) Bool.false_ne_true⟩

/-- The very act of helping can recall a hurt in the absence of
any external reminder. Neither the forces nor the signs change. -/
theorem sameVictory :
    let k := contestOf both true
    ¬ (encounter both).reminder ∧ k.prevails true ∧ ¬ k.prevails false ∧
    k.state.love scene.object true ∧ k.state.hate scene.object false ∧
    (contestOf both false).erased := by
  intro k
  obtain ⟨love,test,_⟩ := k.outcomes (hate both) (welcomeBack both)
  have wins := (test true).mpr (Nat.le_of_lt (decisive both true))
  have again := k.replayIff.mpr (Or.inr ⟨true,wins,(linked both true true).mpr (Or.inr rfl)⟩)
  exact ⟨quiet both,wins,fun h => Nat.not_le_of_gt (decisive both true) ((test false).mp h),
    love,((encounter both).retained (hate both) _).mpr again,clear both⟩

theorem tieBroken :
    let k := contestOf both false
    k.acts.fresh true 2 3 ∧ ¬ k.prevails false := by
  intro k
  have tie := (actions id).measure laws true 2 (by change 0 < 1; decide) (by simp) (distinct _ _)
  have test := (((rehearsedReply _ (hate both)).2 (welcomeBack both)).2.2.2 k).2.2.2.1 2
    (by change 0 < 1; decide) (by change 1 < 2; decide) tie
  have lost : ¬ k.prevails false :=
    fun h => Nat.not_le_of_gt (decisive both false) (h.2 true
      ((encounter both).projects (hate both) (welcomeBack both)).2.1)
  exact ⟨test.mp lost,lost⟩

/-- Everyone can offer the familiar gesture (cue 4). When a
different gesture (cue 6) is available for every helpful act,
erasure becomes possible. The familiar choice remains possible. -/
def options (alternative : Bool) (_ : Claim) (view : Nat → Prop) :=
  view = (· = 4) ∨ alternative = true ∧ view = (· = 6)

theorem canReconcile (alternative : Bool) :
    let k := contestOf both true
    (∃ way, k.admissible (options alternative) way ∧ (k.usingCues way).erased) ↔
      alternative = true := by
  intro k
  refine ((((rehearsedReply _ (hate both)).2 (welcomeBack both)).2.2.2 k).2.2.2.2
    (decisive both true) (options alternative)).trans ?_
  constructor
  · rintro ⟨_,all⟩
    obtain ⟨f,inside,_⟩ := (k.count true).1
    obtain ⟨view,allowed,safe⟩ := all _ (inside ⟨0,Nat.zero_lt_succ _⟩)
    rcases allowed with rfl | ⟨yes,_⟩
    · exact (safe (4 : Nat) 0 rfl Nat.zero_lt_one
        (Or.inl ⟨rfl,Or.inr rfl⟩) (Or.inl ⟨rfl,Or.inl rfl⟩)).elim
    · exact yes
  · intro yes
    refine ⟨quiet both,fun _ _ => ⟨(fun x : Nat => x = 6),Or.inr ⟨yes,rfl⟩,?_⟩⟩
    rintro x t rfl _ ((⟨_,bad|bad⟩)|⟨_,bad,_⟩) <;>
      first | exact False.elim ((by decide : (6 : Nat) ≠ 2) bad) | exact False.elim ((by decide : (6 : Nat) ≠ 4) bad)

/-- If both gains call for the very same move, III.37 no longer
gives a strict victory. The hostile plan replays the hurt. -/
def repeated : Contest (encounter false) Claim := { contestOf false false with
  acts := actions (fun _ => 0)
  power _ := 1
  count := by
    intro b
    let r := actions (fun _ => 0)
    let x := if b then 3 else 0
    have pos : 0 < scene.magnitude b x := by
      cases b
      · change 0 < 1; decide
      · change 0 < 2; decide
    have hit : scene.affected b x (if b then 2 else 1) := by
      rw [scene.affectedIff]
      cases b <;> decide
    apply CapacityTests.single (r.move b 0)
    · exact (r.engagedIff laws b x pos (fun _ => Or.inl rfl) _).mpr
        ⟨⟨0,rfl⟩,_,hit,rfl⟩
    · intro a active
      obtain ⟨_,_,_,eq⟩ := (r.engagedIff laws b x pos (fun _ => Or.inl rfl) a).mp active
      exact eq.symm }

theorem collision :
    repeated.prevails false ∧ repeated.prevails true ∧ ¬ repeated.erased ∧
    ¬ repeated.acts.fresh true 2 3 ∧ (contestOf false false).erased := by
  have h := repeated.outcomes (hate false) (welcomeBack false)
  have attack := (h.2.1 false).mpr (Nat.le_refl _)
  have pair : repeated.paired false := by
    obtain ⟨f,inside,_⟩ := (repeated.count false).1
    exact ⟨(4 : Nat),0,⟨_,inside ⟨0,Nat.zero_lt_one⟩,rfl,Or.inl rfl⟩,Nat.zero_lt_one,
      Or.inl ⟨rfl,Or.inr rfl⟩,Or.inl ⟨rfl,Or.inl rfl⟩⟩
  refine ⟨attack,(h.2.1 true).mpr (Nat.le_refl _),fun gone =>
    Nat.lt_irrefl _ ((h.2.2.mp gone).2.1 pair),?_,clear false⟩
  rintro ⟨_,_,_,_,novel⟩
  exact novel 2 ((scene.affectedIff true 2 2).mpr ⟨Nat.lt_succ_self _,Nat.le_refl _⟩) rfl

theorem signs (xs : List Nat) (c : Bool) :
    (witness both).residue xs c ↔ 5 ∈ xs ∧ (c = true ∨ both = true) := by
  constructor
  · rintro ⟨_,_,x,mem,_,_,_,eq,hit⟩
    exact ⟨(show x = 5 from eq) ▸ mem,hit⟩
  · rintro ⟨mem,hit⟩
    exact ⟨EchoTests.shownBoth true c,(encounter both).unearned c (EchoTests.shownBoth true c),
      (5 : Nat),mem,by decide,0,Nat.zero_lt_one,rfl,hit⟩

theorem levels (xs : List Nat) :
    meeting.depicted.number ((witness both).residue xs) =
      if 5 ∈ xs then (if both then 3 else 2) else 1 := by
  change progress.number ((witness both).residue xs) = _
  by_cases mem : 5 ∈ xs <;> cases both <;>
    simp [Disposition.number,progress,signs,mem] <;> rfl

theorem witnessJoy : (encounter both).r.alternative := by
  refine ⟨[(5 : Nat)],by change (3 : Nat) ∉ [5]; decide,true,?_,?_⟩
  · exact (meeting.depicted.direction meeting.shown).1.mpr
      (by change meeting.start < meeting.finish; rw [start,finish]; decide)
  · apply (meeting.depicted.direction _).1.mpr
    change meeting.start < meeting.depicted.number ((witness both).residue [(5 : Nat)])
    rw [levels,start]
    cases both <;> decide

theorem replacement : (contestOf both false).substitute ↔ both = true := by
  constructor
  · rintro ⟨xs,_,win⟩
    change List Nat at xs
    change meeting.start + 1 < meeting.depicted.number ((witness both).residue xs) at win
    rw [start,levels] at win
    cases both
    · split at win <;> contradiction
    · rfl
  · rintro rfl
    refine ⟨[(5 : Nat)],by change (3 : Nat) ∉ [5]; decide,?_⟩
    change meeting.start + 1 < meeting.depicted.number ((witness true).residue [(5 : Nat)])
    rw [start,levels]
    decide

/-- Either witness can bring joy. Only one can displace revenge.
Credit by contribution and credit by necessity then diverge. -/
theorem reconciliation :
    let k := contestOf both false
    let e := encounter both
    k.erased ∧ e.r.alternative ∧
      e.d.response.joy < scene.directedChange 3 (e.names k.contributes) true ∧
      (e.d.response.joy < scene.directedChange 3 (e.names k.essential) true ↔ both = false) := by
  intro k e
  have sep : k.distinct := fun b => distinct b _
  have h := winningContest k (hate both) (welcomeBack both) rfl sep (decisive both false) (clear both)
  refine ⟨clear both,witnessJoy both,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1.trans ?_⟩
  rw [replacement]
  cases both <;> decide

/-- Change the retaliatory gesture alone. With cue 6 instead
of cue 4 it no longer brings back the injury. -/
def detached : Contest (encounter both) Claim := { contestOf both false with
  mark b _ x := x = (6 : Nat) ∧ b = false }

theorem unlinked (b : Bool) : ¬ (detached both).paired b := by
  rintro ⟨x,t,⟨_,_,here,_⟩,_,hit,_⟩
  change x = (6 : Nat) at here
  subst x
  rcases hit with ⟨_,bad|bad⟩|⟨_,bad,_⟩ <;>
    first | exact (by decide : (6 : Nat) ≠ 2) bad | exact (by decide : (6 : Nat) ≠ 4) bad

theorem creditForWhat :
    let k := detached both
    let e := encounter both
    k.erased ∧ k.contributes scene.object ∧ ¬ k.relieves scene.object ∧
    e.d.response.joy < scene.directedChange 3 (e.names k.contributes) true ∧
    ¬ e.d.response.joy < scene.directedChange 3 (e.names k.relieves) true ∧
    (contestOf both false).relieves scene.object := by
  intro k e
  have win : k.power false < k.power true := decisive both false
  have sep : k.distinct := fun b => distinct b _
  have gone := (k.victory (hate both) (welcomeBack both) win).2.mpr
    ⟨quiet both,unlinked both true⟩
  have h := winningContest k (hate both) (welcomeBack both) rfl sep win gone
  have left := (k.reliefIff (quiet both) (unlinked both true) scene.object).mp
  have regular := ((contestOf both false).victory (hate both) (welcomeBack both)
    (decisive both false)).2.mp (clear both)
  exact ⟨gone,(k.source (hate both) (welcomeBack both) sep).2.1 win,
    fun yes => unlinked both false (left yes).1,h.2.2.2.2.2.2.2.1,
    fun more => unlinked both false (h.2.2.2.2.2.2.2.2.2.1.mp more),
    ((contestOf both false).reliefIff regular.1 regular.2 _).mpr
      ⟨(linked both false false).mpr (Or.inl rfl),
        ((contestOf both false).source (hate both) (welcomeBack both)
          (fun b => distinct b _)).2.1 (decisive both false)⟩⟩

/-- With the nonlinear mental scale of the earlier example, the
helpful joy is twice the pain. Each recruits just one response. -/
def curved : Recruitment fall Claim := { program 1 id with }

theorem steps (b : Bool) (x : Choice) : curved.separate b x := by
  refine ⟨fun i _ => ⟨i,rfl⟩,fun i j _ _ eq => ?_⟩
  have same : StrengthTests.partner b i = StrengthTests.partner b j :=
    Option.some.inj (congrArg Prod.snd eq)
  cases b <;> simp [StrengthTests.partner] at same <;> omega

def narrow : Contest peace Claim where
  finish := high
  fit := ReversalTests.fit
  acts := curved
  production := I.Witness.production
  laws := laws
  mark b _ x := x = (4 : Nat) ∧ b = false
  power _ := 1
  count := by
    rintro (_|_)
    · exact curved.measure laws false low (by change 0 < 1; decide)
        (fun _ => Or.inl rfl) (steps _ _)
    · exact curved.measure laws true high (by change 0 < 2; decide) (by simp) (steps _ _)

theorem scaleMatters :
    narrow.distinct ∧ peace.old.pain < peace.d.response.joy ∧ peace.erased ∧
    narrow.prevails true ∧ narrow.prevails false ∧ ¬ narrow.erased := by
  have h := narrow.outcomes prior (friendly false)
  have pair : narrow.paired false := by
    obtain ⟨f,inside,_⟩ := (narrow.count false).1
    exact ⟨(4 : Nat),0,⟨_,inside ⟨0,Nat.zero_lt_one⟩,rfl,rfl⟩,Nat.zero_lt_one,
      Or.inl ⟨rfl,Or.inr rfl⟩,Or.inl ⟨rfl,Or.inl rfl⟩⟩
  exact ⟨fun b => steps b _,wins false,memory.2.2.2,(h.2.1 true).mpr (Nat.le_refl _),
    (h.2.1 false).mpr (Nat.le_refl _),fun gone => Nat.lt_irrefl _ ((h.2.2.mp gone).2.1 pair)⟩

/-- IV.46. The same act of generosity is received with the same
joy. What the recipient recalls while helping changes the result. -/
theorem generosity :
    IV.generous (negative 1) 2 (positive 2) ∧
      ¬ (contestOf both true).erased ∧
      2 < scene.directedChange 3 ((encounter both).names (contestOf both false).contributes) true := by
  have chosen := (IV.selection (negative 1) (positive 2) 2).mpr rfl
  have image : meeting.response = positive 2 := by
    have joy : meeting.response.joy = 2 := by rw [meeting.amounts.2,finish,start]; rfl
    have up : 0 < meeting.response.joy := by rw [joy]; decide
    have no := Nat.eq_zero_of_not_pos fun pain =>
      Nat.lt_asymm ((meeting.own.direction meeting.received).2.2.1.mp up)
        ((meeting.own.direction meeting.received).2.2.2.mp pain)
    exact Affect.mk.injEq .. |>.mpr ⟨joy,no⟩
  have h := (IV.received _ _ _ chosen (encounter both) rfl (hate both) (welcomeBack both) image).2.2 (M := Claim)
  have bad := h (contestOf both true) (decisive both true)
  have good := h (contestOf both false) (decisive both false)
  exact ⟨chosen,fun gone => (bad.1.mp gone).2 ((linked both true true).mpr (Or.inr rfl)),
    good.2 (clear both) rfl (fun b => distinct b _)⟩

end
end Ethica.Proofs.III.RehearsingTests
