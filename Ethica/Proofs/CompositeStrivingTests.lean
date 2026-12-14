import Ethica.Proofs.CompositeStriving
import Ethica.Proofs.PartKnowledgeTests

namespace Ethica.Proofs.III.CompositeStrivingTests

open I II PartII PartIII IdeaParts PartKnowledge ActualEssence CompositeStriving
open IdeaPartTests (parts children)
open OtherObjectTests (occurs candidates)

-- Extend the replacement example of II.24. Keep independent choices
-- of the occupant of slot 8, the transmissions and the last date.
structure State where
  base : PartKnowledgeTests.W
  route : Nat → Bool
  reserve : Nat

def start : State := ⟨(true,true),fun _ => true,0⟩
def swapped : State := { start with base := (true,false) }
def changed : State := { start with route := fun x => x ≠ 8 }

def exchange (x y : Nat) := (x = 2 ∧ y = 21) ∨ (x = 21 ∧ y = 2)

-- Give the returning mode its own formation from 8 and 9. This
-- makes both readings of the body's boundary testable at two levels.
-- The two ideas can also exchange inputs in the order of formal
-- causes. Whether an operation uses these edges is a separate issue.
def added (x y : Nat) := exchange x y ∨ ((x = 8 ∨ x = 9) ∧ y = 21) ∨
  (x = 32 ∧ y = 51) ∨ (x = 51 ∧ y = 32)

def frame : Frame Nat Nat State where
  inside := PartKnowledgeTests.frame.inside
  common := PartKnowledgeTests.frame.common
  limitedBy := PartKnowledgeTests.frame.limitedBy
  has := PartKnowledgeTests.frame.has
  cause x y := PartKnowledgeTests.frame.cause x y ∨ added x y
  needs y x := PartKnowledgeTests.frame.cause x y ∨ added x y
  holds s := PartKnowledgeTests.frame.holds s.base

theorem rootCause (x : Nat) : frame.cause 0 x := .inl (PartKnowledgeTests.rootCause x)

theorem source : Substance frame 0 := by
  refine ⟨.inl rfl,?_⟩
  rintro x (old|(⟨_,bad⟩|⟨_,bad⟩)|⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩)
  · exact PartKnowledgeTests.source.2 _ old
  · cases bad
  · cases bad
  · cases bad
  · cases bad
  · cases bad

theorem onlyRoot {x} (sub : Substance frame x) : x = 0 :=
  (sub.2 0 (rootCause x)).symm

def account : CausalAccount frame where
  rule y req := ∀ x, req x ↔ frame.cause x y ∧ x ≠ y
  exerts w _ _ := w.base.1 = true
  produces _ _ rule _ mem := ((rule _).mp mem).1
  external _ _ rule _ mem := ((rule _).mp mem).2
  present _ _ _ on := .inr on
  covers := by
    intro w y here
    refine ⟨fun x => frame.cause x y ∧ x ≠ y,fun _ => Iff.rfl,?_⟩
    intro x active
    rcases here with rfl|yes
    · exact (active.2 (source.2 x active.1)).elim
    · exact yes
  sufficient := by
    intro y req rule w active
    by_cases zero : y = 0
    · exact .inl zero
    · exact .inr (active 0 ((rule 0).mpr ⟨rootCause y,Ne.symm zero⟩))

theorem ground : Ground frame where
  classification := by
    intro x
    by_cases eq : x = 0
    · exact .inl (eq.symm ▸ source)
    · exact .inr ⟨0,source,eq,.inr rfl,rootCause _⟩
  cognition _ _ edge := edge
  existing := ⟨start,1,.inr rfl,fun _ _ => .inr rfl⟩
  reasons := ⟨account.reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [onlyRoot sx,onlyRoot sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint := fun _ _ => ⟨0,source,.inl rfl,.inl rfl⟩
  endowed := fun _ sub => ⟨0,.inl (onlyRoot sub)⟩

def powers : Production frame where
  express := PartKnowledgeTests.production.express
  articulate _ _ _ _ := ⟨1,.inl rfl⟩
  efficacy _ _ _ s _ _ := by rw [onlyRoot s]; exact rootCause _

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := PartKnowledgeTests.ideas.idea
  object := PartKnowledgeTests.ideas.object
  faithful := PartKnowledgeTests.ideas.faithful
  aspect := PartKnowledgeTests.ideas.aspect
  thinking := PartKnowledgeTests.ideas.thinking

def observer : Observer ideas Bool where
  act y := y = ideas.idea 2
  before _ _ := False
  asymmetric _ _ bad := bad.elim
  thinking := ⟨_,rfl⟩
  now := start
  actual _ _ := .inr rfl
  fidelity _ _ := .inr rfl
  subject := 2
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+30 = 2+30 at eq; omega
  absent := ⟨{start with base := (false,true)},fun h => h.elim (by decide) Bool.false_ne_true⟩
  object := (· = 2)
  includes := rfl
  view _ s := s.base.1

theorem registered : Registration observer account (occurs true) where
  dated x e mem hit s := (PartKnowledgeTests.registered false).dated x e mem hit s.base
  active := by
    intro x e mem hit
    refine ⟨fun z => frame.cause z e ∧ z ≠ e,fun _ => Iff.rfl,
      ⟨.inl (.inl (.inl (.inr hit))),?_⟩,fun _ _ => rfl⟩
    rcases hit with ⟨(eq|eq),yes⟩|⟨eq,_,yes⟩ <;> omega
  stable _ _ _ _ _ _ _ same := same.symm

theorem allowed : OtherObjects.A5 ideas observer.sees := by
  rintro e _ ⟨⟨x,member,_,_,path⟩,_⟩
  change x = 2 at member
  subst x
  rw [ideas.faithful] at path
  have analysis : FiniteAnalysis frame (· = e) :=
    analysisCost.mpr (fun _ _ _ _ _ edge => .edge edge)
  have chain := (II.byAnalysis ground.cognition ideas analysis 2 e rfl).mpr path
  have notFive {z y} (route : Path frame.cause z y) (eq : y = 5) :
      z = 0 ∨ z = 4 ∨ z = 9 := by
    induction route with
    | edge edge =>
      simp only [frame,added,exchange,PartKnowledgeTests.frame,PartKnowledgeTests.causes,
        IdeaPartTests.world,IdeaPartTests.extra,occurs,candidates] at edge
      omega
    | step edge _ ih =>
      have := ih eq
      simp only [frame,added,exchange,PartKnowledgeTests.frame,PartKnowledgeTests.causes,
        IdeaPartTests.world,IdeaPartTests.extra,occurs,candidates] at edge
      omega
  have ne : e ≠ 5 := fun eq => (by decide : ¬ ((2:Nat) = 0 ∨ 2 = 4 ∨ 2 = 9)) (notFive chain eq)
  unfold OtherObjects.Allowed
  by_cases big : 30 ≤ e
  · exact .inr (by simp [ideas,PartKnowledgeTests.ideas,big])
  · exact .inl (by simp [ideas,PartKnowledgeTests.ideas,big,ne])

def evidence : BodyEvidence observer powers account 2 Unit where
  event := occurs true
  domain := candidates
  q := OtherObjectTests.probe true
  reg := registered
  locality := fun u v e agree =>
    (PartKnowledgeTests.evidence false).locality u v e (fun x hit => agree x (.inl hit))
  readable := by
    intro _ _ u v left right equal a _
    obtain ⟨g,rt⟩ := root PartKnowledgeTests.ground
    exact (PartKnowledgeTests.evidence false).readable g rt u v left right equal a
      (fun _ _ => .inl (.inl (.inl (PartKnowledgeTests.onlyRoot rt.1.1.1))))
  covered _ eq := .inl eq
  realized := by
    intro x e mem diff
    obtain ⟨hit,no⟩ := (PartKnowledgeTests.evidence false).realized x e mem diff
    exact ⟨hit,fun sub => no ((onlyRoot sub).symm ▸ PartKnowledgeTests.source)⟩
  extended := rfl
  felt := ⟨3,.inl ⟨.inl rfl,rfl⟩,
    II.p12 _ ground registered 2 rfl 3 (.inl ⟨.inl rfl,rfl⟩)⟩
  vary no := (no rfl).elim
  a5 := allowed
  add := OtherObjectTests.additive true
  channels := (PartKnowledgeTests.evidence false).channels
  identify := (PartKnowledgeTests.evidence false).identify

-- The new input into 2 is a background condition of the rule,
-- with the same level as 2. All the original pieces stay below it.
def rank (x : Nat) := if x = 21 then 3 else PartKnowledgeTests.rank x

theorem ordered (x y : Nat) (need : frame.needs y x) : rank x ≤ rank y := by
  rcases need with old|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl|rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases same : x = 21
    · simp [PartKnowledgeTests.frame,PartKnowledgeTests.causes,IdeaPartTests.world,
        IdeaPartTests.extra,occurs,candidates,same] at old
    have le := PartKnowledgeTests.ordered _ _ old
    unfold rank
    split <;> try contradiction
    split
    · rename_i eq
      subst y
      exact Nat.le_trans le (by decide)
    · exact le
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

def liftAssembly {y : Nat} {xs : Bool → Nat}
    (a : Assembly PartKnowledgeTests.account y xs)
    (physical : y < 30) (old : y ≠ 21) (small : ∀ j, xs j ≠ 21)
    (levels : a.level = PartKnowledgeTests.rank) :
    Assembly account y xs where
  many := a.many
  distinct := a.distinct
  background x := a.background x ∨ added x y
  separate j := by
    rintro (hit|(⟨_,bad⟩|⟨bad,_⟩)|⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩)
    · exact a.separate j hit
    · exact old bad
    · exact small j bad
    · exact old bad
    · omega
    · omega
  joint := by
    intro x
    have eq := a.joint x
    change (a.background x ∨ ∃ j, xs j = x) ↔ _ at eq
    change ((a.background x ∨ added x y) ∨ ∃ j, xs j = x) ↔ _
    rw [or_right_comm,eq]
    change _ ↔ (PartKnowledgeTests.frame.cause x y ∨ added x y) ∧ x ≠ y
    constructor
    · rintro (⟨link,ne⟩|link)
      · exact ⟨.inl link,ne⟩
      · exact ⟨.inr link,by unfold added exchange at link; omega⟩
    · rintro ⟨old|added,ne⟩
      · exact .inl ⟨old,ne⟩
      · exact .inr added
  needed := by
    intro req rule j
    obtain ⟨hit,ne⟩ := (a.joint _).mp (.inr ⟨j,rfl⟩)
    exact (rule _).mpr ⟨.inl hit,ne⟩
  level := rank
  ordered := ordered
  lower := by
    intro j
    simpa only [levels,rank,ite_eq_right (small j),ite_eq_right old] using a.lower j

def assembly := liftAssembly PartKnowledgeTests.assembly (by decide) (by decide)
  (by intro j; cases j <;> decide) rfl

def sub (j) := liftAssembly (PartKnowledgeTests.childBuild j) (by cases j <;> decide) (by cases j <;> decide)
  (by intro k; cases j <;> cases k <;> decide) rfl

theorem dates : Agreement ideas 2 parts :=
  ⟨fun s => PartKnowledgeTests.agreement.1 s.base,
    fun j s => PartKnowledgeTests.agreement.2 j s.base⟩

theorem nestedDates (j k) : IdeaEvents.agrees ideas (children j k) :=
  fun s => PartKnowledgeTests.agree j k s.base

theorem analysis : atWhole frame 2 := localCost.mpr fun _ edge => .edge edge

theorem strict (j) : Strict ideas (ideas.idea (parts j)) (ideas.idea 2) := by
  obtain ⟨_,main,_⟩ := II.p15Strict observer ground powers evidence assembly dates sub nestedDates analysis
  obtain ⟨_,_,_,_,_,_,all⟩ := main
  exact (all j).2.2

-- A true motion goes to the body, a false motion elsewhere.
-- The old occupant of slot 8 changes direction after removal.
abbrev Key := Bool × Bool
abbrev Value := Nat × Bool
abbrev Act := Key → Value

def profile : Profile State Nat (Nat × Bool) Bool Value where
  occupant s x := (x,if x = 8 then s.base.2 else true)
  motion s u := if u.1 = 8 ∧ u.2 ≠ s.base.2 then !(s.route u.1) else s.route u.1
  role u direction := (u.1,direction)

def form (s : State) := profile.form children s

theorem swap : profile.Exchange children start swapped where
  before := fun _ _ eq => congrArg Prod.fst eq
  after := fun _ _ eq => congrArg Prod.fst eq
  kind _ _ := rfl
  transmitted := by
    intro j k
    cases j <;> cases k <;> decide

theorem leaves : profile.Leaves 8 start swapped := by
  refine ⟨fun y eq => ?_,by decide⟩
  have eq' : 8 = y := congrArg Prod.fst eq
  subst y
  exact (by decide : true ≠ false) (congrArg Prod.snd eq)

theorem replaceable : Replaceable frame 2 profile children (fun _ => ()) start := by
  intro j
  refine ⟨!j,swapped,.inr rfl,rfl,swap,?_⟩
  cases j <;> exact leaves

theorem ignorance : Missing (observer.view 32) (profile.individual children start) start := by
  have limited : ByForm frame 2 profile children (fun _ => ()) (observer.view 32) start :=
    fun _ live _ _ => (live.resolve_left (by decide)).symm
  exact (II.p24 observer ground powers evidence assembly.toFormation (fun j => (sub j).toFormation)
    replaceable limited).2.2.2

def group (x : Nat) := x = 2 ∨ x = 21

def calendar : Scope frame Nat where
  present x s n := frame.holds s x ∧
    if x = 4 ∨ x = 5 then n = s.reserve else n ≤ s.reserve
  direct _ _ := False
  via x y := exchange x y ∨ (x = 4 ∧ y = 5)

theorem laws : DatedLaws calendar := by
  refine ⟨fun _ _ _ _ no => no.elim,?_⟩
  rintro x y ((⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩) s n <;>
    simp [calendar,frame,PartKnowledgeTests.frame]

theorem live (s : State) (on : frame.holds s 2) : calendar.present 2 s 0 :=
  ⟨on,Nat.zero_le _⟩

theorem partner : Link calendar 2 21 :=
  ⟨by decide,fun sub => (by decide : (2 : Nat) ≠ 0) (onlyRoot sub),
    .inl (.inl ⟨rfl,rfl⟩),.inr (.inl (.inl ⟨rfl,rfl⟩))⟩

theorem giver : Link calendar 21 2 :=
  ⟨by decide,fun sub => (by decide : (21 : Nat) ≠ 0) (onlyRoot sub),
    .inl (.inr ⟨rfl,rfl⟩),.inr (.inl (.inr ⟨rfl,rfl⟩))⟩

theorem sourceOnly {y} (edge : Link calendar y 2) : y = 21 := by
  rcases edge.2.2.1 with (bad|hit)|bad
  · cases bad.2
  · exact hit.1
  · cases bad.2

theorem supply : Sustaining.supplied calendar group := by
  rintro _ (rfl|rfl)
  · exact ⟨21,.inr rfl,giver⟩
  · exact ⟨2,.inl rfl,partner⟩

theorem withdrawal : Sustaining.withdrawal calendar group 2 := by
  intro rest inside work retained
  obtain ⟨z,mem,edge⟩ := work _ (retained 21 (.inr rfl) giver)
  exact (show z = 2 from (inside z mem).resolve_right edge.1) ▸ mem

def world : World Nat where
  internalTo x y := x = y ∨ (y = 2 ∧ ∃ j, parts j = x)
  canDestroy y x := y = 4 ∧ x = 2
  expressesPower _ := True
  resists _ _ := False

def nature (_ : Nat) (s : State) := form s

theorem threat : ExternalDestruction.Exercise calendar nature world := by
  constructor
  rintro _ _ ⟨rfl,rfl⟩
  have gap : ModeWithGap calendar 2 :=
    ⟨partner.2.1,fun all => (by decide : ¬ 1 ≤ 0) (all start 1).2⟩
  refine ⟨start,0,1,5,by decide,gap,live start (.inr rfl),⟨.inr rfl,rfl⟩,
    ⟨by decide,fun s => (by decide : (4 : Nat) ≠ 0) (onlyRoot s),
      .inr ⟨rfl,rfl⟩,.inl (.inl (.inl (.inr (.inr ⟨rfl,rfl,rfl⟩))))⟩,?_,?_,?_⟩
  · apply ExternalDestruction.byReserve (fun s _ => s.reserve) (fun _ => 1) 0
    · exact fun _ hit => Nat.le_of_eq (Eq.symm hit.2)
    · intro z link s on
      obtain rfl := sourceOnly link
      exact on.2
    · exact fun _ _ => by decide
  · intro u z link _
    obtain rfl := sourceOnly link
    intro s n _ _ _ present _
    exact ⟨{u with base := (true,u.base.2),reserve := n+1},rfl,rfl,
      ⟨.inr rfl,Nat.zero_le _⟩,⟨.inr rfl,Nat.le_refl _⟩⟩
  · rintro a z (rfl|⟨rfl,j,rfl⟩) s
    · exact Iff.rfl
    · cases j <;> simp [parts,calendar,frame,PartKnowledgeTests.frame]

private theorem destination {z} (edge : Link calendar 2 z) : z = 21 := by
  rcases edge.2.2.1 with (hit|bad)|bad
  · exact hit.2
  · cases bad.1
  · cases bad.1

theorem challenged :
    world.canDestroy 4 2 ∧ ¬ world.resists 2 4 ∧
    ∃ w v n t, n < t ∧ nature 2 w = nature 2 v ∧
      II.Loss calendar 2 w n t ∧
      II.Loss calendar 21 w n t ∧
      calendar.present 2 v t ∧ ¬ calendar.present 4 v n := by
  obtain ⟨_,_,test⟩ := III.p6 ground powers laws threat supply withdrawal
  obtain ⟨_,_,z,w,v,n,t,edge,_,lt,_,gone,same,loss,other,_,_,yes⟩ := test 4 ⟨rfl,rfl⟩
  exact ⟨⟨rfl,rfl⟩,id,w,v,n,t,lt,same,loss,destination edge ▸ other,yes,gone⟩

-- A separate law of action, on the same causes. Each question
-- consults the corresponding question of the other participant.
def other (x : Nat) := if x = 2 then 21 else 2

def response (s : State) (x : Nat) (k : Key) : Value :=
  if x = 2 ∨ x = 21 then (children k.1 k.2,s.route (children k.1 k.2))
  else (0,false)

noncomputable def history : History frame State Act where
  initial := start
  source _ := Classical.choose (I.root ground)
  divine _ := (Classical.choose_spec (I.root ground)).1.1
  present _ _ := True
  acts s x b := b = response s x
  event x _ := x
  precedes s := EventOrder frame (fun x _ => x) (fun x b => b = response s x)

noncomputable def rule : Mechanism frame Act Key Value where
  test a k := a k
  enabled _ _ := True
  uses i j := group j.1 ∧ i.1 = other j.1 ∧ i.2 = j.2
  causal := by
    rintro i j ⟨active,eq,_⟩
    apply Or.inr
    apply Or.inl
    rw [eq]
    rcases active with h|h <;> rw [h] <;> simp [exchange,other]
  answer _ x k r := if x = 2 ∨ x = 21 then Classical.epsilon (r (other x) k) else (0,false)
  localAnswer := by
    intro _ x k u v same
    by_cases pair : x = 2 ∨ x = 21
    · have eq : u (other x) k = v (other x) k :=
        funext fun a => propext (same _ _ ⟨pair,rfl,rfl⟩ a)
      rw [eq]
    · simp [pair]

private theorem fits (s x) : I.Fits history rule s x (response s x) := by
  intro k
  change response s x k = if x = 2 ∨ x = 21 then
    Classical.epsilon (Readout history rule s (other x) k) else (0,false)
  split
  · rename_i active
    have yes : ∃ z, Readout history rule s (other x) k z :=
      ⟨_,response s (other x),rfl,rfl⟩
    obtain ⟨b,act,eq⟩ := Classical.epsilon_spec yes
    change b = response s (other x) at act
    subst b
    change response s (other x) k = _ at eq
    rcases active with rfl|rfl <;> exact eq
  · rename_i off
    simp [response,off]

theorem operation : Operation powers history rule where
  law := by
    intro s x b
    change b = response s x ↔ _
    constructor
    · rintro rfl
      exact ⟨trivial,fits s x⟩
    · exact fun ok => funext fun k => (ok.2 k).trans (fits s x k).symm
  realizes _ _ _ := trivial
  represent g x _ r := ⟨fun k => rule.answer g x k r,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

def send : Output Nat Key Value := fun x _ _ =>
  if x = 2 then some 21 else if x = 21 then some 2 else none

theorem reports : communicates profile children history rule 21 := by
  intro s b act j k
  change b = response s 21 at act
  subst b
  change response s 21 (j,k) = _
  by_cases eq : children j k = 8 <;> simp [response,Profile.form,profile,eq]

theorem through : I.Covers rule.uses (fun i => i.1 = 21) 2 := by
  intro c first steps
  refine ⟨1,?_⟩
  change (c 1).1 = 21
  rw [(steps 0).2.1,first]
  rfl

theorem back : I.Covers rule.uses (AnswerPaths.decisive (reported calendar send 2)) 21 := by
  intro c first steps
  have eq : (c 1).1 = 2 := by rw [(steps 0).2.1,first]; rfl
  exact ⟨1,fun _ _ off _ => (off ⟨eq,21,⟨partner,.edge giver⟩,rfl⟩).elim⟩

theorem byForm (s : State) (on : frame.holds s 2) :
    striving calendar history rule send 2 start = striving calendar history rule send 2 s ↔
      form start = form s :=
  formIff ground operation reports through back (live start (.inr rfl)) (live s on)

/-- There is a detectable contribution. Changing a transmission
changes it, replacing the occupant need not, and neither observation
settles all the old occupants' motions. -/
theorem distinction :
    (∃ k z, striving calendar history rule send 2 start 21 k z ∧
      DifferentOutput (probe calendar history rule send start) 2 21) ∧
    striving calendar history rule send 2 start = striving calendar history rule send 2 swapped ∧
    striving calendar history rule send 2 start ≠ striving calendar history rule send 2 changed ∧
    Missing (observer.view 32) (profile.individual children start) start ∧
    Missing (striving calendar history rule send 2) (profile.individual children start) start := by
  have register : ∀ y, feeds calendar 2 y → ∃ k, ∀ v, send 2 k v = some y := by
    intro y path
    obtain rfl := destination path.1
    exact ⟨(false,false),fun _ => rfl⟩
  obtain ⟨⟨y,k,z,mark,diff,_⟩,_⟩ := III.p7 ground operation laws supply withdrawal send
    register (live start (.inr rfl))
  have toPartner : y = 21 := by
    obtain ⟨_,rfl,path,_⟩ := mark
    exact destination path.1
  subst y
  refine ⟨⟨k,z,mark,diff⟩,(byForm swapped (.inr rfl)).mpr (Profile.retained swap),?_,
    ignorance,CompositeStriving.replacement ground operation reports through back
    (live start (.inr rfl)) live replaceable⟩
  intro eq
  have same := (byForm changed (.inr rfl)).mp eq
  exact (by decide : true ≠ false) (congrArg Prod.snd (congrFun (congrFun same true) false))

theorem properParts :
    (∀ j, ¬ Link calendar 2 (parts j)) ∧
    ¬ PartnerActivity.agreement powers calendar rule.uses send 2
      (fun z => ∃ j, parts j = z) 0 := by
  refine ⟨fun j => noRecipient ground.cognition (strict j),?_⟩
  intro uniform
  have ne : start ≠ changed :=
    fun eq => (by decide : true ≠ false) (congrArg (fun s => s.route 8) eq)
  obtain ⟨_,_,⟨a,all⟩,_⟩ := rigidity ground operation (i := ideas)
    (by rintro _ ⟨j,rfl⟩; exact strict j) ⟨(0,true),(0,false),by decide⟩ ne
    (live start (.inr rfl)) (live changed (.inr rfl)) uniform
  have same : response start 2 = response changed 2 :=
    ((all start).2 _ rfl).trans ((all changed).2 _ rfl).symm
  exact (by decide : true ≠ false) (congrArg Prod.snd (congrFun same (true,false)))

-- Keep the calendar, form, inputs, answer law and output destinations.
-- Choose solutions of the mutual consultation equations by the identity
-- of the occupant at 8. The new histories still have unique acts.
def byOccupant (s : State) : State :=
  {s with route := if s.base.2 then start.route else changed.route}

noncomputable def alternative : History frame State Act :=
  {history with
    acts s := history.acts (byOccupant s)
    precedes s := history.precedes (byOccupant s)}

theorem alternativeLaw : Operation powers alternative rule where
  law s := operation.law (byOccupant s)
  realizes := operation.realizes
  represent := operation.represent
  separate := operation.separate
  manifest s := operation.manifest (byOccupant s)

theorem unreported :
    ¬ communicates profile children alternative rule 21 ∧
    form start = form swapped ∧
    striving calendar alternative rule send 2 start ≠ striving calendar alternative rule send 2 swapped ∧
    form start ≠ form changed ∧
    striving calendar alternative rule send 2 start = striving calendar alternative rule send 2 changed := by
  have lost : striving calendar alternative rule send 2 start ≠
      striving calendar alternative rule send 2 swapped := distinction.2.2.1
  refine ⟨fun report => lost ((formIff ground alternativeLaw report through back
    (live start (.inr rfl)) (live swapped (.inr rfl))).mpr (Profile.retained swap)),
    Profile.retained swap,lost,?_,rfl⟩
  exact fun same => distinction.2.2.1 ((byForm changed (.inr rfl)).mpr same)

-- Compare two classifications of exactly the same exercised inputs.
-- The carrier has two subcomponents shared with the original body.
def carrier : Formation account 21 (children true) where
  many := (sub true).many
  distinct := (sub true).distinct
  background x := x = 0 ∨ x = 2
  separate := by intro k; cases k <;> decide
  joint := by
    intro x
    simp [frame,added,exchange,PartKnowledgeTests.frame,PartKnowledgeTests.causes,
      IdeaPartTests.world,IdeaPartTests.extra,occurs,candidates,children]
    omega
  needed := by
    intro req law k
    apply (law _).mpr
    refine ⟨.inr (.inr (.inl ⟨?_,rfl⟩)),?_⟩ <;> cases k <;> decide

def branches : Option Bool → Bool → Nat
  | some j => children j
  | none => children true

def layers : ∀ j, Formation account (enlarge parts 21 j) (branches j)
  | some j => (sub j).toFormation
  | none => carrier

/-- The background/part distinction changes, while the physical
rule, the observer and both directions of supply stay fixed. -/
theorem boundary :
    Composed account ideas start (ideas.idea 2) parts assembly.background ∧
    assembly.background 21 ∧
    (∃ b : Formation account 2 (enlarge parts 21),
      (∀ z, b.background z ↔ assembly.background z ∧ z ≠ 21) ∧
      Composed account ideas start (ideas.idea 2) (enlarge parts 21) b.background ∧
      Composed account ideas start (ideas.idea 21) (children true) carrier.background) ∧
    feeds calendar 2 21 ∧ ¬ Strict ideas (ideas.idea 21) (ideas.idea 2) ∧
    ¬ Nonempty (Assembly account 2 (enlarge parts 21)) := by
  have bg : assembly.background 21 := .inr (.inl (.inr ⟨rfl,rfl⟩))
  obtain ⟨b,same⟩ := (adjoinIff assembly.toFormation bg).mpr
    (fun _ law => (law 21).mpr ⟨giver.2.2.2,giver.1⟩)
  obtain ⟨_,_,_,original,_⟩ := II.byFormationRules observer ground powers evidence assembly.toFormation
    (fun j => (sub j).toFormation)
  obtain ⟨_,_,_,more,_,_,_,all⟩ := II.byFormationRules observer ground powers evidence b layers
  have no : ¬ Strict ideas (ideas.idea 21) (ideas.idea 2) :=
    fun prior => noRecipient ground.cognition prior partner
  exact ⟨original,bg,⟨b,same,more,(all none).2.1⟩,⟨partner,.edge giver⟩,no,
    fun ⟨ranked⟩ => no (ranked.strict ground.cognition ideas none)⟩

/-- The very replacement at 8 still witnesses ignorance when
the returning supplier counts as a part. There is no strict assembly
for these pieces, so the stronger proof cannot be used here. -/
theorem feedbackLoss :
    Missing (observer.view 32) (profile.individual branches start) start ∧
    ¬ Nonempty (Assembly account 2 (enlarge parts 21)) := by
  obtain ⟨_,_,⟨b,_⟩,_,_,impossible⟩ := boundary
  have exchanged : profile.Exchange branches start swapped := by
    refine ⟨swap.before,swap.after,?_,?_⟩
    · rintro (_|j) k
      · exact swap.kind true k
      · exact swap.kind j k
    · rintro (_|j) k
      · exact swap.transmitted true k
      · exact swap.transmitted j k
  have replace : Replaceable frame 2 profile branches (fun _ => ()) start := by
    rintro (_|j)
    · exact ⟨false,swapped,.inr rfl,rfl,exchanged,leaves⟩
    · refine ⟨!j,swapped,.inr rfl,rfl,exchanged,?_⟩
      cases j <;> exact leaves
  have limited : ByForm frame 2 profile branches (fun _ => ()) (observer.view 32) start :=
    fun _ live _ _ => (live.resolve_left (by decide)).symm
  exact ⟨(II.p24 observer ground powers evidence b layers replace limited).2.2.2,impossible⟩

end Ethica.Proofs.III.CompositeStrivingTests
