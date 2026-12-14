import Ethica.Proofs.SharedBookingTests
import Ethica.Proofs.RivalryTests
import Ethica.Proofs.CounteringAffect

namespace Ethica.Proofs.IV.SharedBookingTests

open I II III PartII PartIII Affect BodilyDispositions Imagery ImaginedAffection
open III.PowerVariation III.HelpfulImage III.AwareEffort III.ActualEssence III.Sustaining
open III.PursuingImages III.SupportForImages III.FavouredBelief III.PromotingAction
open III.ApprovalEffort III.ApprovalEffort.Audience III.FellowFeeling

variable (b : Bool)

def panel (e : Nat) := e = task b

private theorem onlyWork {e req} (law : Rule e req) (eq : e = task b) :
    req = pair (person b) 4 := by
  cases law with
  | ordinary => cases b <;> simp [task,person] at eq <;> contradiction
  | root | control | observe => cases b <;> contradiction
  | _ => rename_i c; cases b <;> cases c <;>
      simp [impact,person,task,deed,feeling] at eq <;> rfl

theorem onlyThought {e req} (law : Rule e req) (eq : e = task b + 20) :
    req = pair (mind b) 24 := by
  cases law with
  | ordinary => cases b <;> simp [task,person] at eq <;> contradiction
  | root | control | observe => cases b <;> contradiction
  | _ => rename_i c; cases b <;> cases c <;>
      simp [impact,person,task,deed,feeling] at eq <;> rfl

theorem need : requiresBody account (person b) (panel b) := by
  intro e check req law
  rw [onlyWork b law check]
  exact .inl rfl

theorem power (n) : TrialsOfPower (atTime (d b) n) account (panel b) := by
  have ev : event n (person b) (deed b) := ⟨b,rfl,.inl rfl⟩
  refine ⟨⟨fun _ => laws b n,⟨(),_,ev,(d b).represented ground (reg b) _ _ ev⟩,
    fun no => (no rfl).elim⟩,?_,?_⟩
  · rintro e ⟨(rfl : e = task b),_,hit⟩
    have yes : n % 4 = 2 := by
      have now := occurs hit
      cases b <;> exact now
    exact ⟨(),b,rfl,.inr (.inr (.inr ⟨yes,.inl rfl⟩))⟩
  rintro _ e (rfl : e = task b) _
  refine ⟨4,by cases b <;> simp [observer,frame,live,person],?_⟩
  intro z ne on
  change z ≠ mind b at ne
  change acts _ z (task b + 20) at on
  change acts 4 z (task b + 20)
  cases b <;> simp [task,person,acts,mind] at ne on ⊢ <;> grind

theorem controlled (w : Nat) (liveAt : w < 4) :
    apart account 2 w 4 (task b) ∧ apart account 2 w 24 (task b + 20) := by
  constructor <;> intro z ne on
  all_goals cases b <;> simp [account,acts,task,person] at on ⊢ <;>
    rcases on with ⟨rfl,_⟩|bad <;> first | exact .inl ⟨rfl,.inl liveAt⟩ | grind

def display : Form.Display (observer b) where
  write := Eq
  read := by
    intro s t eq
    exact (show t = s from (congrFun eq s).mp rfl).symm

theorem small (n) : DetectsOmissions (d b) (person b) n := by
  apply detectsOfBounded (d b) (Witness.labelTests rfl)
  refine ⟨[0,1,2,3,4,6,11,13,21,24,31],?_⟩
  intro z _ u key
  simp only [IdeaOrder,ideas.faithful] at key
  change edge u z at key
  simp [edge,pair,triple] at key
  simp
  omega

theorem picture (n) (after : turn b ≤ n) (late : 2 ≤ n % 4) :
    presents (d b) (person b) (signature ideas) (fun _ _ => False) (turn b) (feeling b) n 2 := by
  have clear : ¬ veto (d b) (person b) (fun _ _ => False) n 2 :=
    by rintro ⟨_,_,no⟩; exact no
  have meet : contact event account (d b).date (turn b) (person b) 2 (feeling b) :=
    by cases b; exact touch false; exact touch true
  apply (presentationIff (d b) ground (reg b) meet after clear (small b n)).mpr
  intro u key
  refine ⟨4,⟨b,rfl,.inr (.inr (.inl ⟨late,rfl⟩))⟩,?_⟩
  simp only [IdeaOrder,ideas.faithful] at key ⊢
  cases b <;> simp [frame,edge,triple,pair,feeling,person] at key ⊢ <;> omega

/-- Each episode of conatus involves the agent and the shared
control. The two scopes use the same dates of engagement. -/
def group (z : Nat) := pair (mind b) 24 z
def other (z : Nat) := mind b + 24 - z

def scope : Scope frame Nat where
  present z v _ := group b z ∧ (v = 2 ∨ v = 3)
  direct _ _ := False
  via y z := group b z ∧ y = other b z

theorem partner {z} (mem : group b z) : group b (other b z) ∧ other b (other b z) = z ∧
    Link (scope b) (other b z) z := by
  refine ⟨?_,?_,?_,fun sub => ?_,⟨mem,rfl⟩,?_⟩
  all_goals rcases mem with rfl|rfl <;> cases b
  all_goals try exact (by decide : other _ _ ≠ 0) (only sub)
  all_goals simp [group,frame,edge,other,pair,mind,person]

theorem minimal (z) (mem : group b z) : indispensable (scope b) (group b) z := by
  rintro xs sub ⟨u,hu⟩ supply
  obtain ⟨y,hy,link⟩ := supply u hu
  have opp : y = other b u := link.2.2.1.2
  subst y
  have both : z = u ∨ z = other b u := by
    have key := sub _ hu
    unfold group pair at mem key
    unfold other
    omega
  exact both.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hy)

def name (z : Nat) (_ : Nat) := z
def send : Output Nat Unit Prop := fun z _ _ => some (other b z)

theorem sustained : Laws (scope b) name SupportForImagesTests.quiet (send b) (mind b) (group b) where
  dates := ⟨fun _ _ _ _ no => no.elim,fun _ _ edge _ _ here => ⟨edge.1,here.2⟩⟩
  live := fun _ _ z _ here =>
    .inr ⟨_,(partner b here.1).2.2,(partner b here.1).1,here.2⟩
  attack := ⟨fun _ _ no => no.elim⟩
  supply := fun _ yes => ⟨_,(partner b yes).1,(partner b yes).2.2⟩
  needed := minimal b _ (.inl rfl)
  own := .inl rfl
  register := by
    intro y link
    have eq : mind b = other b y := link.2.2.1.2
    exact ⟨(),fun _ => congrArg some ((congrArg (other b) eq).trans
      (partner b link.2.2.1.1).2.1)⟩
  mode := ⟨fun sub => (by cases b <;> decide : mind b ≠ 0) (only sub),
    fun all => (by decide : ¬ (0 = 2 ∨ 0 = 3)) (all 0 0).2⟩
  step := fun _ _ _ _ _ u _ _ _ _ now _ => ⟨u,rfl,rfl,now,now⟩
  earlier := fun _ _ _ _ here => here


def powers : Production frame where
  express x a := ideas.aspect x = a
  articulate _ _ _ _ := ⟨_,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

/-- One history for both agents. The control takes either
contribution and each person's test reads the control. -/
def circuit (x : Nat) := x = 21 ∨ x = 31 ∨ x = 24
def wire (y x : Nat) := (pair 21 31 x ∧ y = 24) ∨ (x = 24 ∧ pair 21 31 y)
def signal (v x : Nat) := circuit x ∧ v = 2

def history : History frame Nat Prop where
  initial := 0
  source _ := 0
  divine _ := by
    obtain ⟨g,rooted⟩ := I.root ground
    exact only rooted.1.1.1 ▸ rooted.1.1
  present _ _ := True
  acts v x a := a = signal v x
  event x _ := x
  precedes v := EventOrder frame (fun x _ => x) (fun x a => a = signal v x)

def mechanism : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses u v := wire u.1 v.1
  causal := by
    intro u v link
    change edge u.1 v.1
    unfold edge
    unfold wire at link
    grind
  answer _ x _ states := ∃ y, wire y x ∧ states y () True
  localAnswer := by
    intro _ _ _ _ _ same
    exact propext (exists_congr fun y => and_congr_right fun key => same y () key _)

theorem operation : Operation powers history mechanism where
  law := by
    intro v x a
    have fixed : signal v x =
        mechanism.answer (history.source v) x () (Readout history mechanism v) := by
      apply propext
      change (circuit x ∧ v = 2) ↔ ∃ y, wire y x ∧ ∃ c, c = signal v y ∧ c = True
      constructor
      · rintro ⟨rfl|rfl|rfl,rfl⟩
        · exact ⟨24,.inl ⟨.inl rfl,rfl⟩,_,rfl,eq_true ⟨.inr (.inr rfl),rfl⟩⟩
        · exact ⟨24,.inl ⟨.inr rfl,rfl⟩,_,rfl,eq_true ⟨.inr (.inr rfl),rfl⟩⟩
        exact ⟨21,.inr ⟨rfl,.inl rfl⟩,_,rfl,eq_true ⟨.inl rfl,rfl⟩⟩
      rintro ⟨y,key,_,rfl,hit⟩
      exact ⟨by unfold wire pair at key; unfold circuit; omega,(of_eq_true hit).2⟩
    exact ⟨fun eq => ⟨trivial,fun _ => (show a = signal v x from eq).trans fixed⟩,
      fun fit => (fit.2 ()).trans fixed.symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨mechanism.answer g x () u,fun _ => rfl⟩
  separate _ _ all := all ()
  manifest _ _ _ := trivial

theorem common : background (d b) (feeling b) 2 2 := by
  intro u req ne diff z _
  change u ≠ person b at diff
  have eq : u = 0 := by
    cases b <;> simp [frame,edge,pair,feeling,person] at req diff <;> omega
  exact .inl eq

theorem carrier {z} (ev : event 2 (person b) z) (origin : IncludesNature frame z 2) : z = 4 := by
  have hit := ownEvent b ev
  have key := origin.1
  simp at hit
  rcases hit with rfl|rfl|rfl|⟨_,rfl⟩
  · cases b <;> simp [frame,edge,pair,deed,person] at key
  · rfl
  · cases b <;> simp [frame,edge,pair,task,person] at key
  simp [frame,edge,pair] at key

theorem joint : partners (d b) (atTime (d b) 0) account (panel b) (group b) 2 := by
  rintro y ⟨⟨⟨e,(rfl : e = task b),rfl⟩,_⟩,_⟩ req law _ _ z hz
  rw [onlyThought b law rfl] at hz
  exact hz

private theorem idleControl : apart account 0 3 24 (task b + 20) := by
  intro z ne on
  cases b <;> simp [account,acts,person,task] at on ⊢ <;>
    obtain ⟨rfl,_⟩ := on <;> exact ⟨rfl,.inl (by decide)⟩

def comparison (up idle : Bool) : III.FavouredBelief.Occasion (d b) account (panel b) 2 (task b) up where
  base := if up then 0 else if idle then turn b - 1 else turn b + 1
  date := if up then turn b + 1 else turn b + 2
  start := turn b
  e := feeling b
  vetoes _ _ := False
  depicted := picture b _ (by cases b <;> cases up <;> decide) (by cases b <;> cases up <;> decide)
  K := Unit
  Act := Prop
  N := Nat
  q := scope b
  t := history
  m := mechanism
  out := send b
  p := powers
  op := operation
  members := group b
  nature := name
  world := SupportForImagesTests.quiet
  view := display b
  dates := dated _
  law := sustained b
  within := by
    intro v same _
    have eq := ((display b).same 1 _ _).mp same
    change (d b).date (if up then turn b + 1 else turn b + 2) = v at eq
    subst v
    cases up
    · cases b <;> exact ⟨.inl rfl,.inr rfl⟩
    cases b <;> exact ⟨.inl rfl,.inl rfl⟩
  positive := by
    rintro rfl
    refine ⟨earlier (d b) (small b _),by cases b; exact common false; exact common true,?_,
      by cases b; exact joint false; exact joint true,minimal b⟩
    intro z ev origin
    have same : event 2 (person b) z := by cases b <;> exact ev
    rw [carrier b same origin]
    cases b
    · exact (controlled false 0 (by decide)).2
    exact (controlled true 0 (by decide)).2
  J := Nat
  archive := Coactivation.imprint (fun j z => j = turn b + 1 ∧ z = 4) 2
  keys := RecallReliefTests.keys
  negative := by
    rintro rfl
    refine ⟨4,4,turn b + 1,?_,?_,minimal b _ (.inr rfl),
      ⟨(),rfl,?_,?_⟩,by cases b <;> decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id,?_⟩
    · cases idle
      · cases b
        · exact (controlled false 3 (by decide)).2
        exact (controlled true 3 (by decide)).2
      cases b; exact idleControl false; exact idleControl true
    · cases b
      · exact (partner false (z := 24) (.inr rfl)).2.2
      exact (partner true (z := 24) (.inr rfl)).2.2
    · cases b <;> intro _ <;> rfl
    · intro w act here now
      change act = signal w (mind b) at now
      subst act
      have dates : w = 2 ∨ w = 3 := here.2
      cases b <;> simp [mechanism,signal,circuit,account,acts,ideas,task,mind,person] <;> omega
    intro w
    change 2 ≤ w ∧ w ≠ 6 → ¬ (w = 1 ∨ w = 6)
    omega

abbrev claim (up : Bool) := comparison b up false

open III.Rivalry
open III.RivalryTests (place single theirs)
open III.PromotingActionTests (plan)
open III.ReciprocatedHatred III.SharedPreference OpposedRivals

def tickets (who : Nat) := if who = 1 then plan else theirs

theorem available (up : Bool) (who : Nat) : Ready (claim b up) (tickets who) := by
  refine ⟨⟨?_,?_,?_,?_,?_,need b,power b _,power b _,?_⟩,?_⟩
  · intro y k via
    have eq : y = 24 := by
      have same := (Option.some.inj (via.2 True)).symm
      cases b <;> exact same
    subst y
    refine ⟨4,by unfold tickets; split <;> rfl,rfl,.edge ?_⟩
    simp only [IdeaOrder,ideas.faithful]
    cases b <;> simp [frame,ideas,observer,person,edge,triple,pair]
  · intro u key on
    have eq : u = 4 := by unfold tickets at key; split at key <;> exact key
    subst u
    have yes : (d b).date (claim b up).date = 2 ∨ (d b).date (claim b up).date = 3 := on.2
    change 2 ≤ (d b).date (claim b up).date ∧ (d b).date (claim b up).date ≠ 6
    omega
  · exact fun u _ hit => (dated u _).mp hit
  · exact (show CausalReading frame from fun _ _ req => .edge req).onTargets _
  · intro u key _ here
    have eq : u = 4 := by unfold tickets at key; split at key <;> exact key
    subst u
    exact ⟨b,rfl,.inr (.inr (.inl ⟨here.1,rfl⟩))⟩
  · intro u key
    have eq : u = 4 := by unfold tickets at key; split at key <;> exact key
    subst u
    cases up
    · cases b; exact controlled false 3 (by decide); exact controlled true 3 (by decide)
    cases b; exact controlled false 0 (by decide); exact controlled true 0 (by decide)
  intro u key
  have eq : u = 4 := by unfold tickets at key; split at key <;> exact key
  subst u
  unfold tickets
  split
  · exact PromotingActionTests.critical
  refine ⟨⟨_,⟨rfl,rfl⟩,fun _ hit ne => hit.resolve_left ne⟩,?_⟩
  rintro _ ⟨_,rfl⟩ _
  exact .inl rfl

theorem path : ApprovalEffort.ready (d b) account (task b) 24 2 := by
  obtain ⟨req,law,on⟩ := account.covers 2 (task b + 20) (by cases b <;> rfl)
  rw [onlyThought b law rfl] at on
  exact ⟨_,Rule.thought b,.inl rfl,.inr rfl,fun z key _ => on z key⟩
theorem sole (n) : ¬ bypass (d b) account (task b) 24 n := by
  rintro ⟨req,law,_,no,_⟩
  rw [onlyThought b law rfl] at no
  exact no (.inr rfl)

noncomputable section

theorem site : ApprovalEffort.isolated (audience b).own (audience b).signs (2 : Nat) := by
  intro x ne pos neg law
  cases b
  · change (ReturnedJoyTests.constitution false 1 0).rule x pos neg at law
    rcases law with ⟨⟨j,_⟩,_⟩|⟨⟨j,h⟩,_⟩
    · exact Fin.elim0 j
    exact (ne (h.trans (by have := j.isLt; omega))).elim
  change (ReturnedJoyTests.constitution false 0 1).rule x pos neg at law
  rcases law with ⟨⟨j,h⟩,_⟩|⟨⟨j,_⟩,_⟩
  · exact (ne (h.trans (by have := j.isLt; omega))).elim
  exact Fin.elim0 j

open Classical in
/-- Read the movement rule directly. This test needs neither the
pictured sign of the affect nor the conclusion of imitation. -/
theorem switchAt (input : Bool → Prop) :
    (audience b).own.body.available input (2 : Nat) ↔
      (if input false then highCount b else lowCount b) = 1 := by
  let k : Nat := if input false then highCount b else lowCount b
  have test : (audience b).own.body.available input (2 : Nat) ↔ ReturnedJoyTests.entry k 2 := by
    cases b <;> exact ⟨fun hit => (hit.resolve_right (fun bad => bad.1 rfl)).2,
      fun mem => .inl ⟨rfl,mem⟩⟩
  have small : k ≤ 1 := by unfold k; split <;> cases b <;> decide
  rw [test]
  change ReturnedJoyTests.entry k 2 ↔ k = 1
  constructor
  · rintro ⟨j,_⟩; have := j.isLt; omega
  intro one
  exact ⟨⟨0,by omega⟩,rfl⟩

open Classical in
theorem calibrated : Response (audience b) (claim b b) 24 (2 : Nat) := by
  have seen : (audience b).signs false := by
    obtain ⟨hit,_,req,law,_,key,_⟩ := (audience b).hit
    exact ⟨id,_,hit,(d b).represented ground (reg b) _ _ hit,
      .via (ground.cognition _ _ (account.produces _ req law _ key)) (.self _)⟩
  refine ⟨site b,?_,rfl⟩
  unfold ApprovalEffort.tracks
  rw [switchAt b, switchAt b, ite_eq_left seen,ite_eq_right (show ¬ False from id)]
  cases b
  · exact ⟨iff_of_true (.inr ⟨rfl,.inl rfl⟩) rfl,
      iff_of_false (by change ¬ acts 3 24 36; simp [acts]) (by decide)⟩
  exact ⟨iff_of_false (by change ¬ acts 0 24 26; simp [acts]) (by decide),
    iff_of_true (.inr ⟨rfl,.inl rfl⟩) rfl⟩

abbrev paul := audience true
abbrev peter := audience false
abbrev gain := claim true true
abbrev loss := claim true false
abbrev answer := claim false false

theorem named : identifies paul paul.names 2 := by
  rintro v ⟨_,diff,req,rule,_,key,_⟩
  have row : ∀ {req} e, Rule e req → e = 13 → req = pair 11 2 := by
    intro req e law eq
    cases law with
    | ordinary => contradiction
    | root | control | observe => contradiction
    | _ => rename_i c; cases c <;> simp [task,person,impact,deed,feeling] at eq <;> rfl
  rw [row _ rule rfl] at key
  exact congrArg some (key.resolve_left (Ne.symm diff))

theorem compared : Comparison paul gain loss place 24 where
  fromGain := rfl
  supplier := iff_of_false (by change ¬ acts 3 24 26; simp [acts])
    (fun yes => place.blocks paul.distinct single yes.2)
  rest := (controlled true 3 (by decide)).2

def convey (n : III.FavouredBelief.Occasion (d true) account (panel true) 2 6 false) :
    Message paul n peter where
  names := id
  paul := rfl
  peter := rfl
  before _ := (levels false).1
  after _ := (levels false).2

abbrev message := convey loss

/-- With a baseline where the exercise is already absent there is
no decline. The two implications in Message still accept the same
report. They alone cannot certify transmission of a grievance. -/
theorem silent :
    let n := comparison true false true
    n.base < n.date ∧ ¬ n.feels ∧ Nonempty (Message paul n peter) ∧
    ¬ (grievance paul n place).hate (11 : Nat) () ∧ avoids peter.response := by
  let n := comparison true false true
  have none : ¬ n.feels := by
    rintro ⟨⟨_,_,hit⟩,_⟩
    exact (by decide : (0 : Nat) ≠ 2) (occurs hit)
  exact ⟨by decide,none,⟨convey n⟩,fun hate => none hate.1,peter.copy (sign false)⟩

abbrev story := fromContact peter

def memory : Reading.Memory peter where
  view := display false
  dates := dated _
  back n _ := (n % 4 : Nat)

theorem prior : memory.earlier (15 : Nat) 0 :=
  ⟨⟨false,rfl,.inl rfl⟩,by decide,rfl,fun _ _ => rfl⟩

/-- State 6 keeps the performance but removes Paul. In particular
it retains every contribution from a cause of 3 other than Paul. -/
theorem withoutPaul : omission peter := by
  refine ⟨(6 : Nat),?_,?_,?_⟩
  · exact (by simp [live] : ¬ live 6 1)
  · exact (by simp [live] : ¬ live 6 3)
  intro z cause ne _
  change edge z 3 at cause
  change @Ne Nat z 1 at ne
  have key : z = (0 : Nat) ∨ z = (2 : Nat) := by
    simp [edge,pair] at cause
    exact cause.imp_right (fun alternatives => alternatives.resolve_left ne)
  change acts 6 z 3
  rcases key with rfl|rfl <;> simp [acts,live]

theorem priorSpared : independent memory := by
  refine ⟨pair 1 2,⟨Rule.touch true,?_⟩,?_⟩
  · change ∀ z, pair 1 2 z → acts 1 z 3
    rintro _ (rfl|rfl) <;> simp [acts,live]
  intro a t was
  have ev := ownEvent false was.1
  rintro (rfl | rfl) <;> simp [person,deed,feeling,impact,task] at ev

theorem heard : Hearing story memory [(15 : Nat)] := by
  apply hearing withoutPaul priorSpared
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨0,prior⟩

/-- Paul's exercise 6 is an indispensable contributor to the event
registered on Peter. The control and Peter's own exercise are not
substitutes in the rule producing 8. -/
def pickup : Pickup (d false) account 6 8 where
  row := pair 11 6
  rule := Rule.observe
  required := by
    have all {e req} (law : Rule e req) (eq : e = 8) : req 6 := by
      cases law with
      | ordinary => contradiction
      | root | control => contradiction
      | observe => exact .inr rfl
      | _ => rename_i c; cases c <;> simp [task,person,impact,deed,feeling] at eq
    exact fun _ law => all law rfl
  available := by
    rintro t z key ne
    rw [key.resolve_right ne]
    exact .inl (Nat.mod_lt _ (by decide))
  active := fun _ => id
  recorded := fun _ yes => ⟨false,rfl,.inr (.inr (.inr ⟨yes,.inr ⟨rfl,rfl⟩⟩))⟩

theorem sensor (t) :
    account.exerts ((d false).date t) 24 36 ↔ frame.holds ((d false).date t) 8 := by
  change acts (t % 4) 24 36 ↔ t % 4 = 2
  simp [acts]
  omega

def observe (idle : Bool) : Receipt (comparison true false idle)
    (comparison false false idle) 24 where
  record := 8
  pickup := pickup
  same _ _ := rfl
  first := by cases idle <;> exact fun _ _ _ _ => Iff.rfl
  last := by cases idle <;> exact fun _ _ _ _ => Iff.rfl
  sensor := sensor

abbrev receipt := observe false

/-- Peter's exercise 16 is perfectly correlated with Paul's exercise
6. Its actual rule uses the shared control instead of Paul. No choice
of observation rule for 16 can meet the indispensability test. -/
theorem coincidence :
    (∀ t, ((d false).during t).sees (ideas.idea 16) ↔
      ((d false).during t).sees (ideas.idea 8)) ∧
    ¬ Nonempty (Pickup (d false) account 6 16) := by
  constructor
  · intro t
    rw [← pickup.received ground (reg false) t]
    constructor
    · exact fun seen => (d false).fidelity t 16 (ReflectiveOrder.firstSettlement _ seen _ rfl)
    intro yes
    exact (d false).represented ground (reg false) t 16
      ⟨false,rfl,.inr (.inr (.inr ⟨yes,.inl rfl⟩))⟩
  rintro ⟨s⟩
  have key := s.required _ (Rule.work false)
  exact (by decide : ¬ ((6 : Nat) = 11 ∨ 6 = 4)) key

/-- Under the same observation rule a different choice of baseline
changes the listener's later input. Neither test uses the listener's
affective response as evidence about the speaker. -/
theorem detected (idle : Bool) :
    let n := comparison true false idle
    let reply := comparison false false idle
    (account.exerts ((d false).date reply.base) 24 36 ∧
      ¬ account.exerts ((d false).date reply.date) 24 36) ↔ n.feels :=
  (observe idle).supplierIff ground (reg false) rfl (need true) (power true _) (power true _)

/-- All hypotheses of IV.34 hold together. The two attempted
settings need not both succeed. Each separate claim is feasible. -/
theorem exchange :
    encounter account 1 11 ∧ encounter account 11 1 ∧
    (episode paul paul.names).love 2 () ∧ Begins gain plan ∧
    (grievance paul loss place).hate (11 : Nat) () ∧ story.reply.hate (1 : Nat) () ∧
    refuses paul loss theirs ∧ revenge paul answer plan ∧
    ¬ Compatible (claims place 2) 1 11 ∧ ¬ Compatible (claims place 2) 11 1 := by
  obtain ⟨_,_,_,both,love,start,hate,reply,deny,back,conflict⟩ :=
    IV.p34 paul gain loss place tickets ground (reg true) (sign true) named
      (calibrated true) (path true) (sole true _) compared (place.blocks paul.distinct single)
      ⟨11,rfl,rfl⟩ (sole true _) (available true true _) (available true false _)
      memory withoutPaul priorSpared answer (reg false) (calibrated false) (path false)
      (sole false _) people receipt (fun y _ => available false false y)
  exact ⟨both.1,both.2,love,start,hate,reply,deny,back,conflict place id⟩

/-- Peter could also imagine the performance sufficient by itself.
Retain all of his earlier explanations and add just this one. -/
def performanceAlone : Reading peter where
  story k req := story.story k req ∨
    (shown peter.frame peter.mark peter.feeling k ∧ req = (· = (2 : Nat)))
  scene := story.scene
  fits := by
    intro k test
    constructor
    · rintro ⟨req,law,on⟩
      rcases law with physical|extra
      · exact (story.fits k test).mp ⟨req,physical,on⟩
      exact extra.1
    intro yes
    obtain ⟨req,law,on⟩ := (story.fits k test).mpr yes
    exact ⟨req,.inl law,on⟩

theorem spurious {y : Nat} (ne : y ≠ 2) :
    performanceAlone.without y = shown peter.frame peter.mark peter.feeling := by
  funext k
  apply propext
  constructor
  · rintro ⟨_,(law|law),_⟩ <;> exact law.1
  intro yes
  refine ⟨_,.inr ⟨yes,rfl⟩,?_⟩
  rintro _ rfl
  exact ⟨(by simp [acts,live] : acts 1 2 3),Ne.symm ne⟩

/-- Same remembered deed, judged innocence and copied sadness.
A single extra explanation defeats the return. The comparison
state with Peter at the performance rules out its physical truth. -/
theorem changedAttribution :
    memory.earlier (15 : Nat) 0 ∧
    (frame.holds 6 11 ∧ frame.holds 6 2 ∧ ¬ frame.holds 6 1 ∧ ¬ frame.holds 6 3) ∧
    ¬ OpposedRivals.working peter (· = (2 : Nat)) ∧ story.unearned memory false ∧
    performanceAlone.unearned memory false ∧ avoids peter.response ∧
    story.reply.hate (1 : Nat) () ∧ ¬ performanceAlone.reply.hate (1 : Nat) () := by
  have good : story.reply.hate (1 : Nat) () := exchange.2.2.2.2.2.1
  refine ⟨prior,by simp [frame,live],fun on => ?_,heard.free,?_,good.1,good,?_⟩
  · exact (by decide : (1 : Nat) ≠ 2) (required withoutPaul on)
  · intro a t was credit
    have ne : a ≠ (2 : Nat) := by
      have ev := ownEvent false was.1
      rintro rfl
      simp [person,deed,feeling,impact,task] at ev
    apply credit.2.2
    rw [spurious ne]
    exact (FellowFeeling.echo peter.like
      (input := shown peter.frame peter.mark peter.feeling)
      (source := shown peter.frame peter.mark peter.feeling)
      (fun _ _ => Iff.rfl)).2.1.mpr (sign false)
  have report : (incoming peter (· = (11 : Nat))).hate (11 : Nat) () :=
    ⟨sign false,_,rfl,rfl⟩
  intro back
  apply (performanceAlone.exactTest (b := false) report).mp back
  unfold Reading.survives
  rw [show peter.spectator = (1 : Nat) from rfl,spurious (by decide)]
  exact sign false

/-- Trial indices order the exchange. The calendar deliberately
reuses a physical configuration when the performance recurs. -/
theorem sequence :
    paul.start < gain.date ∧ gain.date = loss.base ∧ loss.base < loss.date ∧
    loss.date < peter.start ∧ peter.start < answer.base ∧ answer.base < answer.date ∧
    (d true).date loss.date = (d false).date answer.date ∧
    (d true).date loss.date ≠ (d false).date peter.start := by
  decide

/-- Each person retains their own contribution. Replaying it with
the previous outside inputs restores the missing exercise. The same
external contribution is lost in every working rule. -/
theorem interrupted :
    let n := claim b false
    n.feels ∧ Withdrawal.replay (d b) account (panel b) n.base n.date (task b) ∧
    Withdrawal.broken (d b) account n.base n.date (task b) ∧
    IdeaEvents.input account ((d b).date n.base) 4 (task b) ∧
    ¬ account.exerts ((d b).date n.date) 4 (task b) := by
  let n := claim b false
  have before : (d b).date n.base = 2 := by unfold n; cases b <;> decide
  have after : (d b).date n.date = 3 := by unfold n; cases b <;> decide
  have prior : frame.holds ((d b).date n.base) (task b) := by
    rw [before]
    cases b <;> rfl
  have later : ¬ frame.holds ((d b).date n.date) (task b) := by
    rw [after]
    cases b <;> exact (by decide : (3 : Nat) ≠ 2)
  have lost := isolate (r := account) prior later
    (show apart account ((d b).date n.base) ((d b).date n.date) 4 (task b) by
      rw [before,after]; exact (controlled b 3 (by decide)).1)
  have yes : bodily (atTime (d b) n.base) account (panel b) (task b) :=
    ⟨rfl,(),member (need b) rfl prior⟩
  have kept : account.exerts ((d b).date n.date) (person b) (task b) := by
    rw [after]
    cases b <;> exact .inl ⟨rfl,.inl (by decide)⟩
  refine ⟨?_,(Withdrawal.replayIff (need b) yes).mpr kept,?_,lost.1,lost.2.1⟩
  · change KindsOfAffect.thoughts (d b) account (panel b) n.base n.date false (task b)
    rw [KindsOfAffect.parallelChange ground (need b) (power b _) (power b _)]
    exact ⟨yes,fun ⟨_,_,hit⟩ => later (occurs hit)⟩
  intro req law works
  exact ⟨4,lost.2.2 req law works,by cases b <;> decide,lost.2.1⟩

theorem difference :
    let quiet := comparison true false true
    let reply := comparison false false true
    receipt.witnessed ∧ ¬ (observe true).witnessed ∧
    account.exerts ((d false).date answer.base) 24 36 ∧
    ¬ account.exerts ((d false).date reply.base) 24 36 ∧
    (d false).date answer.date = (d false).date reply.date ∧
    Nonempty (Message paul quiet peter) ∧ ¬ Nonempty (Receipt quiet answer 24) := by
  have drop := (interrupted true).1
  have old := (detected false).mpr drop
  have no := silent.2.1
  refine ⟨(receipt.witnessIff ground (reg false) rfl (available true false 11)).mpr drop,
    ?_,old.1,fun hit => no ((detected true).mp ⟨hit,old.2⟩),rfl,silent.2.2.1,?_⟩
  · intro shown
    have early := (d false).fidelity 0 8 (ReflectiveOrder.firstSettlement _ shown.2.2.2.1 _ rfl)
    exact (by decide : (0 : Nat) ≠ 2) early
  rintro ⟨msg⟩
  exact no ((msg.supplierIff ground (reg false) rfl (need true)
    (power true _) (power true _)).mp old)

/-- The observation depends on Paul's exercise. But even changing
the choice of record cannot get us from that observation to Peter's
exercise or its control, in either order of II.7. -/
theorem noContinuation {e : Nat} (seen : Pickup (d false) account 6 e) :
    frame.cause 6 e ∧
    ∀ y,
      ¬ Path frame.cause e y ∧
      ¬ Path (IdeaOrder frame ideas) (ideas.idea e) (ideas.idea y) := by
  have cause := account.produces e seen.row seen.rule 6 (seen.required _ seen.rule)
  refine ⟨cause,?_⟩
  have eq : e = 8 := by simpa [frame,edge,pair,triple] using cause
  subst e
  have stop (y) : ¬ frame.cause 8 y := by simp [frame,edge,pair,triple]
  intro y
  have absent : ¬ Path frame.cause 8 y := by
    rintro (hit|⟨hit,_⟩)
    · exact stop _ hit
    exact stop _ hit
  have back : CausalReading frame := fun _ _ req => .edge req
  exact ⟨absent,mt (II.byAnalysis ground.cognition ideas
    (back.onTargets (fun _ => True)) 8 y trivial).mpr absent⟩

/-- Tracking and even actual perception can hold without a
continuation to the listener's exercise in the causal order. -/
theorem trackingWithoutPath :
    receipt.witnessed ∧ avoids peter.response ∧
    (∀ t, account.exerts ((d false).date t) 24 36 ↔ frame.holds ((d false).date t) 8) ∧
    ¬ Path frame.cause 8 16 ∧
    ¬ Path (IdeaOrder frame ideas) (ideas.idea 8) (ideas.idea 16) :=
  ⟨difference.1,(receipt.responseIff ground (reg false) rfl
    (available true false 11) (calibrated false)).mpr (interrupted true).1,
    sensor,(noContinuation pickup).2 16⟩

/-- The two operations really start on distinct sides of the
same control. Each is tested against its own exercise. -/
theorem opposedSettings :
    Starts gain plan 4 ∧ Starts loss theirs 4 ∧ Starts answer plan 4 ∧
    account.exerts ((d true).date gain.date) 4 6 ∧
    ¬ account.exerts ((d true).date loss.date) 4 6 ∧
    ¬ account.exerts ((d false).date answer.date) 4 16 := by
  obtain ⟨_,_,_,⟨a,start,_⟩,_,_,⟨c,stop,_⟩,⟨e,reply,_⟩,_⟩ := exchange
  have one : a = 4 := start.1
  have two : c = 4 := stop.1
  have three : e = 4 := reply.1
  subst a c e
  exact ⟨start,stop,reply,start.2.2.2.2.2.2.2.1.mpr rfl,
    (interrupted true).2.2.2.2,(interrupted false).2.2.2.2⟩


open III.StrengthOfDesire CounteringAffect

/-- Read the contribution of the shared control in the same
history and with the same mechanism used by both attempts. -/
def readings : Circuit (d b) account (panel b) where
  K := Unit
  Act := Prop
  N := Nat
  q := scope b
  t := history
  m := mechanism
  out := send b
  p := powers
  ground := ground
  op := operation
  reg := reg b
  need := need b
  members := group b
  nature := name
  world := SupportForImagesTests.quiet
  view := display b
  dates := dated _
  law := sustained b
  wire _ := ()
  source _ := 4
  partner _ := 24
  via := by
    intro _ _
    cases b
    · exact ⟨⟨(partner false (z:=24) (.inr rfl)).2.2,
        .edge (partner false (z:=31) (.inl rfl)).2.2⟩,fun _ => rfl⟩
    exact ⟨⟨(partner true (z:=24) (.inr rfl)).2.2,
        .edge (partner true (z:=21) (.inl rfl)).2.2⟩,fun _ => rfl⟩
  reads := by
    rintro e (rfl : e = task b) w act here now
    change act = signal w (mind b) at now
    subst act
    have dates : w = 2 ∨ w = 3 := here.2
    cases b <;> simp [mechanism,signal,circuit,account,acts,ideas,task,mind,person] <;> omega

theorem trial (n) (period : n % 4 = 2 ∨ n % 4 = 3) : (readings b).Trial n where
  power := power b n
  event := ⟨_,b,rfl,.inl rfl⟩
  within := by
    intro v same _
    have eq : (d b).date n = v := ((display b).same 1 _ _).mp same
    subst v
    exact ⟨.inl rfl,period⟩
  readable := by
    intro _ _ v same
    have eq : (d b).date n = v := ((display b).same 1 _ _).mp same
    subst v
    rfl
  standBy := by
    rintro e (rfl : e = task b)
    refine ⟨_,Rule.thought b,.inl rfl,.inr rfl,?_⟩
    intro z key ne
    rw [key.resolve_right ne]
    cases b <;> exact .inl ⟨rfl,.inl (Nat.mod_lt _ (by decide))⟩
  sole := by
    rintro e (rfl : e = task b)
    exact sole b _

/-- A negative answer occurs in a real circuit. For any circuit
on these very trials the exact observer excludes III.59's two
indistinguishable failures. Every registered event at the loss can
also accompany the threatened exercise, excluding IV.30's pressure. -/
theorem limits :
    let n := claim b false
    n.feels ∧ (readings b).calls n.base n.date false (task b) ∧
    Withdrawal.broken (d b) account n.base n.date (task b) ∧
    (∀ c : Circuit (d b) account (panel b), ActiveJoy.active c n.date (task b) ∧
      ¬ ActiveLimit.alternatives c n.date (task b)) ∧
    ∀ z, event n.date (person b) z →
      Compatible (CounteringAffect.exercises account (person b)) z (task b) ∧
      ¬ crowds account (person b) z (task b) := by
  let n := claim b false
  have first : n.base % 4 = 2 := by unfold n; cases b <;> decide
  have last : n.date % 4 = 3 := by unfold n; cases b <;> decide
  have old := trial b n.base (.inl first)
  have now := trial b n.date (.inr last)
  have keeps : account.exerts ((d b).date n.date) (person b) (task b) := by
    change acts (n.date % 4) _ _
    rw [last]
    cases b <;> exact .inl ⟨rfl,.inl (by decide)⟩
  have lost := (interrupted b).1
  have checks := OpposedRivals.passive n (readings b) old now lost keeps
  have gone : ¬ frame.holds ((d b).date n.date) (task b) := by
    change ¬ live (n.date % 4) _
    rw [last]
    cases b <;> exact (by decide : (3 : Nat) ≠ 2)
  refine ⟨lost,?_,checks.2.1,?_,?_⟩
  · apply ((readings b).callsIff old now rfl).mpr
    have shift : KindsOfAffect.thoughts (d b) account (panel b) n.base n.date false (task b) := lost
    rw [KindsOfAffect.parallelChange ground (need b) old.power now.power] at shift
    exact shift
  · intro c
    have insight := ActiveJoy.exactView c n.date (task b) (fun _ => id)
    exact ⟨insight,fun ways => (ActiveLimit.failedAnswer c gone ways).2 insight⟩
  have subset : ∀ z, event n.date (person b) z → event n.base (person b) z := by
    intro z ev
    have choice := ownEvent b ev
    rw [last] at choice
    refine ⟨b,rfl,?_⟩
    rw [first]
    simp at choice ⊢
    exact choice.imp_right .inl
  have earlier : frame.holds ((d b).date n.base) (task b) := by
    change live (n.base % 4) _
    rw [first]
    cases b <;> rfl
  intro z hit
  have oldInput := member (o := observer b) (panel := panel b) (need b) (e := task b) rfl earlier
  have both : Compatible (CounteringAffect.exercises account (person b)) z (task b) := by
    refine ⟨task b,⟨⟨_,oldInput⟩,?_⟩,⟨⟨_,oldInput⟩,fun _ => id⟩⟩
    intro w on
    have eq : w = 2 := by cases b <;> exact occurs on
    have same : (d b).date n.base = w := first.trans eq.symm
    rw [← same]
    exact ((reg b).laws n.base).active _ _ rfl (subset z hit)
  exact ⟨both,fun pressure => (CounteringAffect.excludes pressure).2 both⟩

/-- The two claims are incompatible. Neither person's negative
answer needs to be passive in the informational sense, and neither
loss requires the arrival of an incompatible bodily event. -/
theorem separation :
    ¬ Compatible (claims place 2) 1 11 ∧ ¬ Compatible (claims place 2) 11 1 ∧
    ∀ side : Bool, let n := claim side false
      n.feels ∧ ActiveJoy.active (readings side) n.date (task side) ∧
      ∀ z, event n.date (person side) z →
        Compatible (CounteringAffect.exercises account (person side)) z (task side) := by
  obtain ⟨_,_,_,_,_,_,_,_,left,right⟩ := exchange
  refine ⟨left,right,?_⟩
  intro side
  obtain ⟨lost,_,_,clear,all⟩ := limits side
  exact ⟨lost,(clear _).1,fun z ev => (all z ev).1⟩

end
end Ethica.Proofs.IV.SharedBookingTests
