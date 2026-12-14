import Ethica.Proofs.ContributionTests
import Ethica.Proofs.DatedOrderTests
import Ethica.Proofs.DatedWillTests
import Ethica.Proofs.IntellectualContent
import Ethica.Proofs.Conception

/-! One interpretation of the primary Part I signatures. World presence
means occurrence at some date. Dates distinguish continuous and interrupted
activity even though every individual occurs in every world. -/
namespace Ethica.Proofs.I.JointPartOne

open Witness ContributionTests.Paired EssenceProduction Contribution
open Acting Determination Cancellation DatedOrder ThoughtForm

abbrev F := constantFrame
abbrev P : Production F := ⟨system.express, system.articulate, system.efficacy⟩

def D : EssenceProduction.Account P (Nat → Prop) where
  constitution := profiles F
  unique _ _ h := h
  makes := book.makes
  transfer _ _ _ edge := constantGround.cognition _ _ edge
  compose := book.compose
  rules := rules
  actual := book.actual
  productive := book.productive
  coverage := book.coverage

/-- Generation tests the production rules independently of world presence. -/
theorem transport {r : Rules Nat Nat} {x a : Nat} :
    Generated P r x a ↔ Generated system r x a := by
  constructor <;> intro path <;> induction path with
  | source s hit => exact .source s hit
  | apply mode rule _ ih => exact .apply mode rule ih

theorem prior {a x u} : Prior P rules a x u ↔ Prior system rules a x u :=
  ⟨fun h y inU => ⟨(h y inU).1,transport.mp (h y inU).2⟩,
   fun h y inU => ⟨(h y inU).1,transport.mpr (h y inU).2⟩⟩

theorem localSupply : Local P D.rules :=
  fun a y mode u v hu hv => locality a y mode u v (prior.mp hu) (prior.mp hv)

theorem essential : Irredundant P D.rules :=
  fun keep ok _ x _ mode => needed keep (fun a y mo req r h => ok a y mo req r (prior.mpr h)) true x (.inr rfl) mode

/-- Actor 1 is direct. Actor 2 is mediated by 1. Beyond them each
actor consults its successor on the dates on which the tail acts. -/
def Q : Scope F Bool where
  present x w u := x ≤ 2 ∨ u = w
  direct a x := a = 0 ∧ x = 1
  via y x := (y = 1 ∧ x = 2) ∨ (3 ≤ x ∧ y = x+1)

def M : Mechanism F Prop Bool Prop where
  test b _ := b
  enabled _ _ := True
  uses i j := (3 ≤ j.1 ∧ i.1 = j.1+1) ∧ i.2 = false
  causal _ _ e := .inr ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) e.1.1),.inl e.1.2⟩
  answer _ x k u := x ≤ 2 ∨ k = false ∨ u (x+1) false True
  localAnswer := by
    intro _ x k u v agree
    apply propext
    by_cases small : x ≤ 2
    · simp [small]
    exact or_congr Iff.rfl (or_congr Iff.rfl
      (agree _ _ ⟨⟨by omega,rfl⟩,rfl⟩ True))

def acts (i : Bool × Bool) (x : Nat) (a : Prop) :=
  Q.present x i.1 i.2 ∧ a = True

def T : History F (Bool × Bool) Prop where
  initial := (true,true)
  source _ := 0
  divine _ := Witness.divine
  present i x := Q.present x i.1 i.2
  acts := acts
  event x _ := x
  precedes i := EventOrder F (fun x _ => x) (acts i)

theorem law : Governed T M := by
  rintro ⟨w,u⟩ x b
  by_cases small : x ≤ 2
  · simp [T,acts,Q,Fits,M,small]
  have large : ¬ x+1 ≤ 2 := by omega
  have yes : ∃ a : Prop, a := ⟨True,trivial⟩
  by_cases day : u = w <;> simp [T,acts,Q,Fits,M,Readout,small,large,Bool.forall_bool,yes,day]

theorem work : DatedExercise Q T M := by
  refine ⟨law,?_,?_,fun _ _ same => same false,?_,?_⟩
  · rintro i x a ⟨here,_⟩ k y j ⟨⟨big,_⟩,_⟩
    exact ⟨True,.inr (here.resolve_left (Nat.not_le_of_lt big)),rfl⟩
  · exact fun _ _ _ => ⟨fun h => ⟨True,h,rfl⟩,fun ⟨_,h,_⟩ => h⟩
  · intro i x a yes
    refine ⟨a,fun k => (((law _ _ _).mp yes).2 k).trans ?_⟩
    apply M.localAnswer
    intro y j edge z
    have ne : y ≠ x := fun same => Nat.succ_ne_self x (edge.1.2.symm.trans same)
    exact ⟨fun hit => ⟨ne,hit⟩,And.right⟩
  · rintro x ⟨_,edges⟩
    exact Nat.succ_ne_self x (edges 0).1.2.symm

theorem laws : DatedLaws Q where
  absolute := by rintro _ _ _ _ ⟨_,rfl⟩ _ _ _ _; exact .inl (by decide)
  transmits := by
    intro y x edge w u yes
    change (y = 1 ∧ x = 2) ∨ (3 ≤ x ∧ y = x+1) at edge
    exact yes.imp_left (fun small => by omega)

theorem origin : Origin Q := by
  intro x mode
  have ne : x ≠ 0 := fun e => mode (e.symm ▸ sub)
  by_cases one : x = 1
  · exact .inl ⟨0,rfl,one⟩
  by_cases two : x = 2
  · subst x
    exact .inr ⟨1,by decide,fun h => Nat.one_ne_zero (only h),.inl ⟨rfl,rfl⟩,
      .inr ⟨by decide,.inr (.inl rfl)⟩⟩
  exact .inr ⟨x+1,by omega,fun h => Nat.succ_ne_zero x (only h),
    .inr ⟨by omega,rfl⟩,.inr ⟨ne,.inl rfl⟩⟩

theorem classified : Classified Q M := by
  rintro y x _ ⟨j,k,e⟩
  exact .inr ⟨fun s => Nat.succ_ne_zero x (e.1.2.symm.trans (only s)),.inr e.1⟩

theorem complete : Complete P Q := fun _ _ _ _ w => ⟨w,.inr rfl⟩

theorem cover (x) : Covers M.uses (Direct M) x := by
  intro c _ steps
  refine ⟨1,fun _ _ _ => ?_⟩
  have first : (c 1).2 = false := (steps 0).2
  simp [M,first]

def concepts : Formation Nat Nat Nat where
  key := id
  conceive a stock := stock a
  form x stock := ∃ a, P.express x a ∧ stock a

theorem exchange : Exchangeable F concepts.key concepts.conceive := by
  intro _ a _ _ _ perm _ fixed u yes
  change u (perm (concepts.key a))
  rw [fixed]
  exact yes
theorem omitAid : Omission F concepts.key concepts.conceive := DatedWillTests.omitAid
theorem access : Bearer F concepts :=
  fromPresentations fun _ s a _ _ yes => ⟨a,.inl (only s),yes⟩
theorem modal : Modal F P.express concepts :=
  fun _ a _ via _ need _ yes => need _ ⟨a,via,yes⟩

abbrev ops := DatedWillTests.operations
theorem distinct (x) (will : DatedWillTests.willing x) :
    Discerns (concepts.form x) ops x := by
  rintro u ⟨a,via,ha⟩ y same
  have eq : a = 0 := by
    change x = 0 ∨ pair x a at via
    unfold pair at via
    unfold DatedWillTests.willing at will
    omega
  subst a
  simpa [ops,DatedWillTests.operations] using same 0 ha

theorem expression : Volition.Expression P Q where
  seed := by rintro _ _ ⟨rfl,rfl⟩; exact .inr (.inl rfl)
  pass := by
    intro a y x edge all hit
    have present : y ≤ 2 ∨ false = true := all true false
    change y = 0 ∨ pair y a at hit
    change x = 0 ∨ pair x a
    obtain ⟨_,_,via,_⟩ := edge
    change (y = 1 ∧ x = 2) ∨ (3 ≤ x ∧ y = x+1) at via
    unfold pair at hit ⊢
    simp at present
    omega

theorem closed : ClosedAnswers M.test := by
  intro answers finite
  obtain ⟨a,h⟩ := finite [false,true]
  exact ⟨a,funext fun k => h k (by cases k <;> simp)⟩

theorem capacity : Conception.Proof D.constitution M (D.constitution.essence 0) 2 := by
  refine .byInputs (fun _ _ => trivial) (fun _ _ => False)
    (fun _ _ bad => bad.elim) (fun _ _ bad => bad.elim) ?_
  exact fun _ _ _ _ _ => ⟨True,fun _ _ => propext ⟨fun _ => .inl (by decide),fun _ => trivial⟩⟩

theorem perception : Perceives F F.has Eq := by
  intro x a
  exact ⟨fun h => ⟨a,h,rfl⟩,by rintro ⟨_,h,rfl⟩; exact h⟩

theorem sight : Distinctive (@Eq Nat) := fun a => ⟨a,rfl,fun _ h => h⟩

theorem positive : Substance F 0 → ¬ Intellect.Account Eq (fun _ => True)
    (F.has 0) (fun _ => False) := by
  intro _ h
  obtain ⟨_,bad,_⟩ := h.2 0 trivial ((perception 0 0).mp (.inl rfl))
  exact bad

theorem agrees : Substance F 0 → Intellect.Account Eq (fun _ => True)
    (F.has 0) (F.has 0) := fun _ => ⟨fun _ h => h,fun _ _ h => h⟩


/-- Existential consistency certificate. No state is empty, a mode is
present without interruption, a second follows by mediation and the
remaining modes have genuine gaps. All mechanisms share the same frame. -/
structure Realization where
  frame : Frame Nat Nat Bool
  ground : Ground frame
  a5 : A5 frame
  discern : Discernible frame
  accountMeaning : Nat → Nat → Prop
  content : Perceives frame accountMeaning Eq
  sees : Distinctive (@Eq Nat)
  richer : PartI.Reality.Enriches (accountMeaning 1) (accountMeaning 0)
  sourcePresent : frame.holds true 0
  source : Substance frame 0
  prod : Production frame
  growth : FiniteGrowth prod.express
  account : EssenceProduction.Account prod (Nat → Prop)
  meaning : accountMeaning = account.constitution.essence
  localRule : Local prod account.rules
  indispensable : Irredundant prod account.rules
  clock : Scope frame Bool
  events : History frame (Bool × Bool) Prop
  mechanism : Mechanism frame Prop Bool Prop
  exercise : DatedExercise clock events mechanism
  manifest : ∀ i x a, events.acts i x a → frame.holds i.1 x
  tracks : TracksOrder events
  dates : DatedLaws clock
  origins : Origin clock
  inputs : Classified clock mechanism
  allOccur : Complete prod clock
  covered : ∀ x, Covers mechanism.uses (Direct mechanism) x
  seed : clock.direct 0 1
  next : Link clock 1 2
  mode : ModeOf frame 2 0
  finite : ModeWithGap clock 3
  on : clock.present 3 true true
  off : ¬ clock.present 3 true false
  shifted : clock.present 3 false false
  form : Formation Nat Nat Nat
  exchangeable : Exchangeable frame form.key form.conceive
  omission : Omission frame form.key form.conceive
  bearer : Bearer frame form
  modal : Modal frame prod.express form
  operations : Operations Nat Nat Prop Prop
  distinguishes : Discerns (form.form 2) operations 2
  contrast : Contrast operations 2 0
  another : ∃ b, form.key b ≠ 0
  passes : Volition.Expression prod clock
  nonempty : Substance frame 0 → ¬ Intellect.Account Eq (fun _ => True)
    (accountMeaning 0) (fun _ => False)
  correct : Substance frame 0 → Intellect.Account Eq (fun _ => True)
    (accountMeaning 0) (accountMeaning 0)
  can : Conception.Proof account.constitution mechanism (account.constitution.essence 0) 2
  closedAnswers : ClosedAnswers mechanism.test

def witness : Realization where
  frame := F
  ground := constantGround
  a5 := fun _ _ no => (no trivial).elim
  discern := Witness.labelTests rfl
  accountMeaning := D.constitution.essence
  content := perception
  sees := sight
  richer := ⟨fun _ _ => .inl rfl,1,.inl rfl,by change ¬ F.has 1 1; simp [F,constantFrame,frame]⟩
  sourcePresent := trivial
  source := sub
  prod := P
  growth := many
  account := D
  meaning := rfl
  localRule := localSupply
  indispensable := essential
  clock := Q
  events := T
  mechanism := M
  exercise := work
  manifest := fun _ _ _ _ => trivial
  tracks := fun _ => rfl
  dates := laws
  origins := origin
  inputs := classified
  allOccur := complete
  covered := cover
  seed := ⟨rfl,rfl⟩
  next := ⟨by decide,fun s => Nat.one_ne_zero (only s),.inl ⟨rfl,rfl⟩,
    .inr ⟨by decide,.inr (.inl rfl)⟩⟩
  mode := ⟨sub,by decide,.inr rfl,.inl rfl⟩
  finite := ⟨fun s => (by decide : 3 ≠ 0) (only s),fun h => by
    have := h true false
    simp [Q] at this⟩
  on := .inr rfl
  off := by simp [Q]
  shifted := .inr rfl
  form := concepts
  exchangeable := exchange
  omission := omitAid
  bearer := access
  modal := modal
  operations := ops
  distinguishes := distinct 2 (.inr rfl)
  contrast := DatedWillTests.contrast (.inr rfl)
  another := DatedWillTests.different
  passes := expression
  nonempty := positive
  correct := agrees
  can := capacity
  closedAnswers := closed

theorem consistent : Nonempty Realization := ⟨witness⟩

namespace Realization
variable (r : Realization)

theorem rootZero : Root r.frame 0 := by
  obtain ⟨g,rg⟩ := root r.ground
  exact (rg.1.2 0 r.source).symm ▸ rg

theorem viaTwo : FromNature r.clock 0 2 :=
  fun _ step seed => step _ _ r.next (seed 0 1 (r.rootZero.1.1.2.1 _) r.seed)

theorem alwaysTwo : Unbounded r.clock 2 :=
  (p22 r.ground r.clock r.next).1 r.dates ((p21 r.ground r.clock r.seed).2.2 r.dates)

theorem universal : CausalPower.Universal r.account.constitution
    (r.account.constitution.essence 0) := by
  obtain ⟨g,h,_,_,test⟩ := p34 r.ground r.prod
  exact (test r.account.constitution r.account.unique _).mpr
    (congrArg r.account.constitution.essence (h.1.2 0 r.source))

/-- The 36 conclusions on a common interpretation. Local case hypotheses
remain implications. The record supplies concrete instances for I.30–32
and I.35, while the claims quantify over every admissible case. -/
def Claims (s : SubstanceReasons r.frame) : Prop :=
  -- I.1
  (∀ {x s : Nat}, ModeOf r.frame x s → PartI.Prior r.frame.needs s x) ∧
  -- I.2
  (∀ {x y : Nat}, Substance r.frame x → Substance r.frame y → x ≠ y → ¬PartI.Shares r.frame.has x y
    → ¬Overlap r.frame x y) ∧
  -- I.3
  (∀ {x y : Nat}, ¬r.frame.common x y → ¬r.frame.cause x y) ∧
  -- I.4
  (∀ (x y : Nat), x ≠ y → ¬(PartI.SameProfile
    r.frame.has x y ∧ PartI.SameProfile (Modifications r.frame) x y)) ∧
  -- I.5
  (∀ {x y : Nat}, Substance r.frame x → Substance r.frame y → PartI.Shares r.frame.has x y → x = y)
    ∧
  -- I.6
  (∀ {x y : Nat}, Substance r.frame y → x ≠ y → ¬r.frame.cause x y) ∧
  -- I.7
  (∀ {x : Nat}, Substance r.frame x → s.inner x ∧ Necessary r.frame x) ∧
  -- I.8
  (∀ {x : Nat}, Substance r.frame x → Necessary r.frame x ∧ InfiniteInKind r.frame x ∧
    NoIndependentLimit r.frame x) ∧
  -- I.9
  (∀ {x y : Nat}, PartI.Reality.Enriches (r.accountMeaning x) (r.accountMeaning y) → PartI.Reality.Enriches
    (r.frame.has x) (r.frame.has y)) ∧
  -- I.10
  (∀ {x b : Nat}, Substance r.frame x → r.frame.has x b → (∀ (c : Nat), Indispensable
    (r.form.conceive b) c → c = r.form.key b) ∧ ((∃ xs : List Nat, r.form.conceive b fun c => c ∈ xs) → Combine
    (r.form.conceive b) → (∀ (u v : Nat → Prop), (∀ (c : Nat), u c → v c) → r.form.conceive b u →
    r.form.conceive b v) → r.form.conceive b fun c => c = r.form.key b)) ∧
  -- I.11
  (∃ g, Divine r.frame g ∧ Necessary r.frame g) ∧
  -- I.12
  (∀ {x : Nat}, Substance r.frame x → ∀ (a : Nat), r.frame.has x a → ¬DivisibleUnder r.frame x a) ∧
  -- I.13
  ((∃ g, Divine r.frame g) ∧ ∀ (g : Nat), Divine r.frame g → Necessary r.frame g ∧ ∀ (parts : Nat →
    Prop) (w : Bool), Pieces r.frame g parts w → (∀ (x : Nat), parts x → ModeOf r.frame x g) ∧
    ¬FromPieces r.frame parts ∧ ¬Exhausts r.frame g parts w) ∧
  -- I.14
  (∃ g, Sole r.frame g ∧ Necessary r.frame g) ∧
  -- I.15
  (∃ g, Sole r.frame g ∧ ∀ (x : Nat), r.frame.inside x g ∧ (x = g ∨ r.frame.needs x g) ∧ ∀ (w :
    Bool), r.frame.holds w x → r.frame.holds w g) ∧
  -- I.16
  (∃ g, Root r.frame g ∧ Necessary r.frame g ∧ (Articulate r.frame r.prod.express ↔ ∀ (x : Nat),
    Effects r.prod.express (r.frame.has g) x) ∧ (FiniteGrowth r.prod.express → ManyWays
    r.prod.express (r.frame.has g))) ∧
  -- I.17
  (∃ g, Root r.frame g ∧ (∀ (x : Nat), r.frame.cause g x → Effects r.prod.express (r.frame.has g) x)
    ∧ ∀ (y : Nat), r.frame.cause y g → y = g) ∧
  -- I.18
  (∃ g, Root r.frame g ∧ ∀ (x : Nat), r.frame.cause g x ∧ r.frame.inside x g) ∧
  -- I.19
  (∃ g, Root r.frame g ∧ Necessary r.frame g ∧ ∀ (a : Nat), EternalAspect r.frame g a) ∧
  -- I.20
  (∃ g, Root r.frame g ∧ r.account.constitution.essence g = r.account.constitution.existence g) ∧
  -- I.21
  (∀ {b x : Nat}, r.clock.direct b x → Consequence r.clock b x) ∧
  -- I.22
  (∀ {x y : Nat}, Link r.clock y x → (DatedLaws r.clock → Unbounded r.clock y → Unbounded r.clock x)
    ∧ ∀ (a : Nat), FromAttribute r.clock a y → Consequence r.clock a x) ∧
  -- I.23
  (∀ {x g : Nat}, ModeOf r.frame x g → FromNature r.clock g x → Root r.frame g ∧ ∃ a, EternalAspect
    r.frame g a ∧ Consequence r.clock a x ∧ (r.clock.direct a x ∨ ∃ y, ModeOf r.frame y g ∧ Link
    r.clock y x ∧ Consequence r.clock a y)) ∧
  -- I.24
  (∀ {g x : Nat}, r.frame.cause g x → g ≠ x → ¬Intrinsic r.frame x ∧ ∀ (w : Bool) (available : Nat →
    Prop), Admissible r.frame w available x → available g) ∧
  -- I.25
  (∃ g, Root r.frame g ∧ ∀ (x : Nat), r.frame.cause g x ∧ r.account.makes g x) ∧
  -- I.26
  (∃ g, Root r.frame g ∧ ∀ (w : Bool × Bool) (x : Nat) (a : Prop), (r.events.acts w x a ↔ Directs
    r.events r.mechanism r.account.makes w g x a) ∧ (Directs r.events r.mechanism r.account.makes w
    g x a → Determines r.events w g x a) ∧ (¬Directs r.events r.mechanism r.account.makes w g x a →
    ¬Determines r.events w x x a)) ∧
  -- I.27
  (∀ {g x : Nat} {w v : Bool × Bool} {b : Prop}, Determines r.events w g x b → r.events.source w =
    r.events.source v → Outside r.events r.mechanism w v x → Determines r.events v g x b) ∧
  -- I.28
  (∀ {w u : Bool} {x : Nat}, ModeWithGap r.clock x → r.clock.present x w u → ∃ g, Root r.frame g ∧ ∃
    s, s 0 = x ∧ RegressLaws r.clock s ∧ ∀ (i : Nat), ModeWithGap r.clock (s i) ∧ r.clock.present (s
    i) w u ∧ Link r.clock (s (i + 1)) (s i) ∧ ¬Intrinsic r.frame (s i) ∧ (∃ b, r.events.acts (w, u)
    (s i) b) ∧ (∀ (b : Prop), r.events.acts (w, u) (s i) b → Directs r.events r.mechanism
    r.account.makes (w, u) g (s i) b) ∧ ∃ j k z, r.mechanism.uses (s (i + 1), j) (s i, k) ∧ From
    r.events r.mechanism r.account.makes (w, u) g (s (i + 1)) j z) ∧
  -- I.29
  (∃ g, Root r.frame g ∧ Necessary r.frame g ∧ (∀ (x : Nat), r.frame.inside x g ∧ Follows r.prod g x
    ∧ r.frame.cause g x) ∧ (∀ (w u : Bool) (x : Nat), (r.clock.present x w u ↔ ∃ a, Directs r.events
    r.mechanism r.account.makes (w, u) g x a ∧ ∀ (b : Prop), Directs r.events r.mechanism
    r.account.makes (w, u) g x b → b = a) ∧ ∀ (a : Prop), (r.events.acts (w, u) x a ↔ Directs
    r.events r.mechanism r.account.makes (w, u) g x a) ∧ (¬Directs r.events r.mechanism
    r.account.makes (w, u) g x a → ¬Determines r.events (w, u) x x a) ∧ (Directs r.events
    r.mechanism r.account.makes (w, u) g x a → ∀ (v : Bool), Outside r.events r.mechanism (w, u) (v,
    u) x → Determines r.events (v, u) g x a)) ∧ ∀ (u : Bool), (∀ (w v : Bool), DatedNecessity.Meets
    r.events r.mechanism (w, u) (v, u)) ↔ ∀ (w v : Bool) (x : Nat), (r.clock.present x w u ↔
    r.clock.present x v u) ∧ r.events.acts (w, u) x = r.events.acts (v, u) x) ∧
  -- I.30
  (∀ (field claim : Nat → Prop) (x : Nat) (w : Bool), r.frame.holds w x →
    (Substance r.frame x → ¬ Intellect.Account Eq field (r.accountMeaning x) (fun _ => False)) →
    (Substance r.frame x → Intellect.Account Eq field (r.accountMeaning x) claim) →
    ∃ g, Root r.frame g ∧ r.frame.holds w g ∧ (x = g ∧ (∃ u, Intellect.Includes claim u
    ∧ Intellect.Account Eq field (r.accountMeaning g) u ∧ (∃ k, u k) ∧ (∀ (k : Nat), u k → ∃ a,
    field a ∧ r.frame.has g a ∧ a = k) ∧ ∀ (a : Nat), field a → r.frame.has g a ∧ Appears Eq u a) ∧
    (Intellect.Expressed Eq field (r.accountMeaning g) claim ↔ Intellect.Minimal Eq
    field (r.accountMeaning g) claim ∧ Intellect.Common Eq field
    (r.accountMeaning g)) ∨ ModeOf r.frame x g ∧ (∀ (v : Bool), r.frame.holds v x → r.frame.holds v g) ∧
    ∀ (v : Bool) (stock : Nat → Prop), Admissible r.frame v stock x → stock g)) ∧
  -- I.31
  (∀ (x thought : Nat), Discerns (r.form.form x) r.operations x →
    Contrast r.operations x thought → (∃ b, r.form.key b ≠ thought) →
    ∃ g, Root r.frame g ∧ ModeOf r.frame x g ∧ ¬Substance r.frame x ∧ Follows r.prod g x ∧
    r.frame.cause g x ∧ ¬Intrinsic r.frame x ∧ (∀ (v : Bool), r.frame.holds v x → r.frame.holds v g)
    ∧ (∀ (v : Bool) (u : Nat → Prop), Admissible r.frame v u x → u g) ∧ (∃ u, r.form.form x u ∧ u thought)
    ∧ (∀ (j : Nat), Indispensable (r.form.form x) j ↔ j = thought) ∧ (∃ a, r.form.key a = thought ∧
    r.prod.express x a ∧ EternalAspect r.frame g a ∧ InfiniteInKind r.frame g) ∧ ∀ (a : Nat),
    r.prod.express x a → r.form.key a = thought) ∧
  -- I.32
  (∀ (x thought : Nat), Discerns (r.form.form x) r.operations x →
    Contrast r.operations x thought → (∃ b, r.form.key b ≠ thought) →
    ∀ (w u : Bool), r.clock.present x w u →
    ∃ g, Root r.frame g ∧ ModeOf r.frame x g ∧ ¬FromItself r.frame x ∧ ¬FreeCause r.events x ∧
    Volition.AtExercise r.events (w, u) x g ∧ (∀ (v l : Bool), r.clock.present x v l ↔
    Volition.AtExercise r.events (v, l) x g) ∧ (∀ (a : Prop), r.events.acts (w, u) x a →
    Directs r.events r.mechanism r.account.makes (w, u) g x a ∧ ∀ (v : Bool), Outside r.events
    r.mechanism (w, u) (v, u) x → Determines r.events (v, u) g x a) ∧ (DatedLaws r.clock
    → Classified r.clock r.mechanism → ¬Unbounded r.clock x → Volition.Chain r.clock r.events
    r.mechanism r.account.makes (w, u) g x) ∧ (DatedLaws r.clock → Volition.Expression r.prod
    r.clock → FromNature r.clock g x → ∃ a, r.form.key a = thought ∧ EternalAspect r.frame g a ∧
    r.prod.express x a ∧ Consequence r.clock a x ∧ (r.clock.direct a x ∨ ∃ y, Link r.clock y x ∧
    r.prod.express y a ∧ Consequence r.clock a y) ∧ ∀ (v : Bool × Bool) (b : Prop), r.events.acts v
    x b → r.events.event x b = x ∨ Link r.clock x (r.events.event x b) → Consequence r.clock a
    (r.events.event x b) ∧ r.prod.express (r.events.event x b) a ∧ Determines r.events v g x b)) ∧
  -- I.33
  (∃ g, Root r.frame g ∧ Necessary r.frame g ∧ (∀ (x : Nat), Follows r.prod g x ∧ ∃ a, ∀ (w : Bool),
    (∃ u, Directs r.events r.mechanism r.account.makes (w, u) g x a) ∧ ∀ (b : Prop), Occurs r.events
    w x b ↔ b = a) ∧ (∀ (w v : Bool), ProductionOrder r.events w = ProductionOrder r.events v) ∧
    (TracksOrder r.events → ∀ (seen : Nat → Prop), DatedOrder.Crosses (feeds r.mechanism) seen →
    (SameDay r.clock r.events ↔ Synchronized r.clock seen))) ∧
  -- I.34
  (∃ g, Root r.frame g ∧ Power r.frame g = Follows r.prod g ∧ PowersOf r.prod g = r.frame.has g ∧ ∀
    {N : Type} (c : Constitution r.frame N), Individuates c → ∀ (n : N), CausalPower.Universal c n ↔
    n = c.essence g) ∧
  -- I.35
  (∀ (n : Nat → Prop) (x : Nat), CausalPower.Universal r.account.constitution n →
    Conception.Proof r.account.constitution r.mechanism n x →
    Necessary r.frame x ∧ ∀ (i : Bool × Bool), ∃ a, r.events.acts i x a) ∧
  -- I.36
  (∃ g, Root r.frame g ∧ CausalPower.Universal r.account.constitution
    (r.account.constitution.essence g) ∧ ∀ (w : Bool) (x : Nat), r.frame.holds w x → ∃ y a,
    r.frame.cause x y ∧ r.frame.needs y x ∧ r.prod.express x a ∧ r.prod.express y a ∧ PowersOf
    r.prod g a ∧ r.account.makes g x ∧ r.account.makes g y ∧ (¬Substance r.frame x → x ≠ y ∧
    ContributionAt r.prod r.account.rules x y a))

theorem results (s : SubstanceReasons r.frame) : r.Claims s :=
  let f := r.frame
  let h := r.ground
  let a := h.cognition
  let d := r.account
  let e := r.exercise
  let c := r.form
  let p := r.prod
  And.intro (@p1 _ _ _ f) <|
  And.intro (@p2 _ _ _ f) <|
  And.intro (fun {x y : Nat} => p3 f a r.a5 (x := x) (y := y)) <|
  And.intro (fun x y => p4 f (P := fun _ => True) (fun i j _ _ => r.discern i j) x y trivial trivial) <|
  And.intro (fun {x y : Nat} => p5 f h.distinction h.unity h.fixed (x := x) (y := y)) <|
  And.intro (fun {x y : Nat} => p6 f a (source := x) (target := y)) <|
  And.intro (fun {x : Nat} (sx : Substance f x) => p7 f a s sx (h.realized sx)) <|
  And.intro (fun {x : Nat} (sx : Substance f x) =>
    p8 f a s h.distinction h.unity h.fixed sx (h.realized sx)) <|
  And.intro (fun {x y : Nat} => p9 f r.accountMeaning Eq r.content r.sees (x := x) (y := y)) <|
  And.intro (fun {x b : Nat} => p10 f c.key c.conceive r.exchangeable r.omission (s := x) (a := b)) <|
  And.intro (p11 f h.classification a h.existing s h.distinction h.unity h.fixed
    h.abundant h.joint h.endowed) <|
  And.intro (fun {x : Nat} (sx : Substance f x) =>
    p12 f h.classification a s h.distinction h.unity h.fixed sx (h.realized sx)) <|
  And.intro (p13 f h.classification a h.existing s h.distinction h.unity h.fixed
    h.abundant h.joint h.endowed) <|
  And.intro (p14 f h.classification a h.existing s h.distinction h.unity h.fixed
    h.abundant h.joint h.endowed) <|
  And.intro (p15 f h.classification a h.existing s h.distinction h.unity h.fixed
    h.abundant h.joint h.endowed) <|
  And.intro (p16 h p.express) <|
  And.intro (p17 h p.express p.articulate) <|
  And.intro (p18 h p) <|
  And.intro (p19 h) <|
  And.intro (p20 h d.constitution d.unique) <|
  And.intro (fun {b x : Nat} => p21 h r.clock (a := b) (x := x)) <|
  And.intro (fun {x y : Nat} => p22 h r.clock (x := x) (y := y)) <|
  And.intro (fun {x g : Nat} => p23 h r.clock (x := x) (g := g)) <|
  And.intro (fun {g x : Nat} => p24 a (g := g) (x := x)) <|
  And.intro (p25 h p d.constitution d.unique d.makes d.transfer d.compose d.rules
    d.actual d.productive d.coverage) <|
  And.intro (p26 h p d e.law e.supply) <|
  And.intro (fun {g x : Nat} {w v : Bool × Bool} {b : Prop}
    (yes : Determines r.events w g x b) (same : r.events.source w = r.events.source v)
    (ext : Outside r.events r.mechanism w v x) =>
    p27 e.law yes same ext (e.ready w x b yes.1) (e.stop x)) <|
  And.intro (fun {w u : Bool} {x : Nat} =>
    p28 h p d e.law e.supply e.dates r.dates r.inputs (e.ready (w,u)) (x := x)) <|
  And.intro (p29 h p d e.law e.supply e.dates e.separate e.ready e.stop) <|
  And.intro (fun field claim x w => p30 h r.accountMeaning Eq (fun y _ => r.content y)
    field claim (x := x) (w := w)) <|
  And.intro (fun x thought => p31 h p c r.exchangeable r.omission r.bearer r.modal
    r.operations (x := x) (thought := thought)) <|
  And.intro (fun x thought discerns contrast other w u =>
    p32 h p d e c r.exchangeable r.omission r.bearer r.modal r.operations
      (x := x) (thought := thought) discerns contrast other (w := w) (u := u)) <|
  And.intro (p33 h p d e r.allOccur r.covered) <|
  And.intro (p34 h p) <|
  And.intro (fun n x power proof => p35 h p d.constitution d.unique (n := n) (x := x)
    power proof (Conception.enacts e.law)
    r.closedAnswers Prod.fst (fun w => ⟨(w,true),rfl⟩) r.manifest)
    (p36 h p d r.localRule r.indispensable)

end Realization

/-- An inhabited interpretation and the conclusions, with no outside
parameters. In particular the same reason scheme serves I.7 through I.15. -/
theorem allThirtySix : ∃ r : Realization, ∃ s : SubstanceReasons r.frame, r.Claims s := by
  obtain ⟨s⟩ := witness.ground.reasons
  exact ⟨witness,s,witness.results s⟩

/-- In the same witness, the I.28 regress never repeats an actor.
The order is fixed by I.33 even though one and the same date sees
different activity in the two worlds. -/
theorem regressAndOrder :
    (∃ s : Nat → Nat, s 0 = 3 ∧ Function.Injective s ∧ ∀ n,
      ModeWithGap Q (s n) ∧ Link Q (s (n+1)) (s n) ∧
      ∃ b, Directs T M D.makes (true,true) 0 (s n) b) ∧
    (∀ w v, ProductionOrder T w = ProductionOrder T v) ∧
    ¬ SameDay Q T := by
  obtain ⟨g,r,s,start,_,steps⟩ := p28 constantGround P D work.law
    work.supply work.dates laws classified (work.ready (true,true)) witness.finite witness.on
  have eq (n) : s n = 3+n := by
    induction n with
    | zero => exact start
    | succ n ih =>
      have via := (steps n).2.2.1.2.2.1
      change (s (n+1) = 1 ∧ s n = 2) ∨ (3 ≤ s n ∧ s (n+1) = s n+1) at via
      omega
  obtain ⟨_,_,_,_,same,_⟩ := p33 constantGround P D work complete cover
  refine ⟨⟨s,start,fun i j h => ?_,?_⟩,same,?_⟩
  · rw [eq i,eq j] at h
    omega
  · intro n
    obtain ⟨finite,_,link,_,⟨b,yes⟩,all,_⟩ := steps n
    exact ⟨finite,link,b,only r.1.1.1 ▸ all b yes⟩
  · exact fun sync => witness.off (((sync false false true).1 3).mp witness.shifted)

/-- In every realization, world presence agrees with occurrence on some
date. This also ties the I.35 world projection to the I.33 calendar. -/
theorem occurrence (r : Realization) (w : Bool) (x : Nat) :
    r.frame.holds w x ↔ ∃ u a, r.events.acts (w,u) x a := by
  constructor
  · intro _
    obtain ⟨g,rooted,_,all,_⟩ := p33 r.ground r.prod r.account r.exercise r.allOccur r.covered
    obtain ⟨u,on⟩ := r.allOccur g x rooted.1.1 (all x).1 w
    exact ⟨u,(r.exercise.dates x w u).mp on⟩
  · rintro ⟨u,a,yes⟩
    exact r.manifest (w,u) x a yes

/-- I.35 distinguishes an always exercisable capacity from a mode
which occurs in both worlds but cannot answer on every date. -/
theorem capacityBoundary :
    (∀ i, ∃ a, T.acts i 2 a) ∧ Necessary F 3 ∧
    ¬ Conception.Proof D.constitution M (D.constitution.essence 0) 3 := by
  have supply {x} (pr : Conception.Proof D.constitution M (D.constitution.essence 0) x) :=
    p35 constantGround P D.constitution D.unique witness.universal pr
      (Conception.enacts law) closed Prod.fst (fun w => ⟨(w,true),rfl⟩) witness.manifest
  refine ⟨(supply capacity).2,fun w => (occurrence witness w 3).mpr
    ⟨w,True,.inr rfl,rfl⟩,?_⟩
  exact fun pr => witness.off ((work.dates 3 true false).mpr ((supply pr).2 (true,false)))

/-- Test I.27 with an actual external supplier and two different histories. -/
theorem persistence :
    M.uses (4,false) (3,true) ∧ Determines T (false,false) 0 3 True ∧
    Determines T (true,true) 0 3 True := by
  have first : Determines T (false,false) 0 3 True := ⟨⟨.inr rfl,rfl⟩,.inl rfl⟩
  have unchanged : Outside T M (false,false) (true,true) 3 := by
    intro _ _ _ _ _ _
    simp [Readout,T,acts,Q]
  exact ⟨⟨⟨by decide,rfl⟩,rfl⟩,first,
    p27 law first rfl unchanged (work.ready _ _ _ first.1) (work.stop 3)⟩

/-- These antecedents cannot be jointly demanded as extra facts.
I.2 tests a hypothetical pair. In this frame even the weaker test of
having nothing in common from I.3 has no instance. -/
theorem absentCases :
    (¬ ∃ x y, Substance F x ∧ Substance F y ∧ x ≠ y) ∧ ∀ x y, F.common x y := by
  refine ⟨?_,fun _ _ => trivial⟩
  rintro ⟨x,y,sx,sy,ne⟩
  exact ne ((only sx).trans (only sy).symm)

end Ethica.Proofs.I.JointPartOne
