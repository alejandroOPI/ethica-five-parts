import Ethica.Proofs.MutualReason
import Ethica.Proofs.AgreeingPowerTests
import Ethica.Proofs.JudgingDesireTests

namespace Ethica.Proofs.IV.MutualReasonTests

open I II III III.OriginOfAction II.ConsequentIdeas II.BodilyDispositions
open II.DurationKnowledgeTests II.ExternalDurationTests III.ExternalDestructionTests
open II.ConstitutiveAnswerTests (book fit)
open RationalSources AgreeingPower AgreeingPowerTests MutualReason

/-- The participants have different bodies and constitutive ideas.
At each body a separate encounter discloses a common property. -/
def viewer (n : Nat) : Observer ideas Bool where
  act y := y = ideas.idea (n+1)
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  now := start
  actual := fun _ _ => .inr rfl
  fidelity _ _ := .inr rfl
  subject := n+1
  a3 := by rintro _ rfl no; exact (no (congrArg ideas.idea (ideas.faithful _))).elim
  focus := by
    intro z eq
    exact (ideas.faithful z).symm.trans ((congrArg ideas.object eq).trans (ideas.faithful _))
  absent := ⟨(false,0),by simp [frame,Witness.frame]⟩
  object := (· = n+1)
  includes := rfl
  view _ w := w.1

def encounter : CausalAccount frame where
  rule e req := req = fun y => SecondOrderTests.inputs e y ∨ 1 < e ∧ e = y+1
  exerts w _ _ := w.1 = true
  produces := by
    rintro _ _ rfl _ (key|⟨pos,eq⟩)
    · exact DurationKnowledgeTests.account.produces _ _ rfl _ key
    exact .inr ⟨by omega,.inr (.inl eq)⟩
  external := by
    rintro _ _ rfl _ (key|⟨_,eq⟩)
    · exact DurationKnowledgeTests.account.external _ _ rfl _ key
    omega
  present _ _ _ yes := .inr yes
  covers := by
    intro v e here
    refine ⟨_,rfl,?_⟩
    rintro _ (key|⟨pos,_⟩)
    · exact here.resolve_left key.1
    exact here.resolve_left (by omega)
  sufficient := by
    rintro e _ rfl v yes
    exact DurationKnowledgeTests.account.sufficient e _ rfl v (fun y key => yes y (.inl key))

def event (n : Nat) : Trials (viewer n) Nat where
  date _ := start
  actual _ := (viewer n).actual
  fidelity _ := (viewer n).fidelity
  event _ x e := x = n+1 ∧ e = n+2

theorem hit (n) : contact (event n).event encounter (event n).date 0 (n+1) (n+3) (n+2) :=
  ⟨⟨rfl,rfl⟩,by omega,_,rfl,.inr ⟨by omega,rfl⟩,.inl ⟨by omega,.inl rfl⟩,fun _ _ => rfl⟩

theorem reg (n) : (event n).Registered encounter (n+1) := by
  have each (t) : Registration ((event n).during t) encounter ((event n).event t) := by
    constructor
    · rintro _ _ _ ⟨_,rfl⟩ v
      change 3*(n+2)+3 = 0 ∨ v.1 = true ↔ n+2 = 0 ∨ v.1 = true
      simp
    · rintro _ _ _ ⟨rfl,rfl⟩
      exact ⟨_,rfl,.inr ⟨by omega,rfl⟩,fun _ _ => rfl⟩
    exact fun _ _ _ _ _ _ _ same => same.symm
  exact ⟨each,⟨0,n+2,⟨rfl,rfl⟩,II.p12 _ ground (each 0) _ rfl _ ⟨rfl,rfl⟩⟩,
    fun no => (no rfl).elim⟩

def stock (_ : Unit) (w : W) := w.1

theorem base (n) : ∀ j, Reason (viewer n) (stock j) := by
  intro j
  have feature : CommonFeatures.Perceived (event n) encounter (n+1) 0 (n+3) (n+2)
      (fun w _ => w.1) :=
    ⟨rfl,ExternalPresence.origin _ ground (reg n) (hit n),
      (II.p16 ground.cognition (physical _ _ _ _) (hit n)).1,rfl,fun _ eq => eq,fun _ eq => eq⟩
  exact .internal (event n) rfl feature

def pool (w : W) (g : Nat → Prop) := w.1 = true ∧ choices g

theorem source : From stock pool :=
  .infer stock (fun readings g => readings () = true ∧ choices g) .read

theorem arranged : organized network (pool start) := by
  rintro g ⟨_,rfl|rfl⟩
  · exact ⟨cycle _ (.inl rfl),fun _ mem => necessary mem⟩
  exact ⟨cycle _ (.inr (.inl rfl)),fun _ mem => necessary mem⟩

theorem read (n) (v : W) (agree : book.agrees start v (· = false)) :
    view (viewer n) start = view (viewer n) v :=
  congrArg Prod.fst (CertaintyTests.access v agree)

theorem accept {x a b : Nat} (yes : better network (pool start) x a b) :
    ¬ book.excluded (II.EncounterJudgment.alone false)
      (fun v => better network (pool v) x a b = True) start := by
  rintro ⟨ks,can,excluded⟩
  exact excluded start (FullAccount.consulted _ _ _ ground fit ks can) (eq_true yes)

theorem mental : ideas.aspect (book.idea start false) = ideas.thought := rfl
theorem mode : ¬ Substance frame (book.idea start false) :=
  fun sub => (by decide : (12 : Nat) ≠ 0) (Witness.only sub)

theorem rational (x a b : Nat) :
    Reason (viewer x) (fun w => better network (pool w) (x+1) a b) :=
  origin (base x) (MutualReason.infer source _ _ _ _)

/-- 4 can work with 3 or with 5. 3 does not belong to the second
group. Only the former distinguishes provider 3 from provider 6. -/
theorem compatible :
    better network (pool start) 4 3 6 ∧
    common (pool start) 4 3 3 6 ∧
    ∃ g, pool start g ∧ g 4 ∧ ¬ g 3 := by
  refine ⟨(test arranged).mpr ⟨?_,pair 3 4,⟨rfl,.inl rfl⟩,.inr rfl,.inl rfl,by unfold pair; decide⟩,
    ?_,pair 4 5,⟨rfl,.inr rfl⟩,.inl rfl,by unfold pair; decide⟩
  · rintro g ⟨_,rfl|rfl⟩ _ bad <;> unfold pair at * <;> omega
  rintro g ⟨_,rfl|rfl⟩ diff
  · exact iff_of_true (.inr rfl) (.inl rfl)
  exact (diff (iff_of_false (by unfold pair; decide) (by unfold pair; decide))).elim

theorem stable :
    Reason (viewer 3) (fun w => better network (pool w) 4 3 6) ∧
    Reason (viewer 2) (fun w => better network (pool w) 3 3 6) ∧
    PassiveAgreement.agree (view (viewer 3)) (view (viewer 2)) start start
      (fun w => better network (pool w) 4 3 6) (fun w => better network (pool w) 3 3 6) ∧
    shared network 4 3 ∧ helps network 4 3 0 start ∧ helps network 3 4 0 start := by
  have second := (origin (base 2) source).settled
  obtain ⟨_,_,agree,share,left,right,_⟩ := p35 ground dates threat
    (base 3) source fit (keys := (· = false)) (fun _ eq => eq) (read 3) false rfl mental mode
    (accept compatible.1) arranged compatible.2.1 (view (viewer 2)) second
    (show network.present 4 start 0 from .inr ⟨rfl,by decide⟩)
  exact ⟨rational 3 3 6,rational 2 3 6,agree,share,left,right⟩

def option (up : Bool) : Nat := if up then 3 else 5

theorem privateInterest (up : Bool) :
    better network (pool start) (option up) (option up) (option (!up)) := by
  apply (test arranged).mpr
  refine ⟨fun _ _ me _ => me,?_⟩
  cases up
  · exact ⟨pair 4 5,⟨rfl,.inr rfl⟩,.inr rfl,.inr rfl,by unfold pair; decide⟩
  exact ⟨pair 3 4,⟨rfl,.inl rfl⟩,.inl rfl,.inl rfl,by unfold pair; decide⟩

theorem decided (up : Bool) :
    better network (pool start) (option up) (option up) (option (!up)) := by
  exact truth ground (base (option up - 1)) source fit (keys := (· = false))
    (fun _ eq => eq) (read _) false rfl mental mode (accept (privateInterest up))

/-- Even mutual help through 4 and two rationally settled
assessments need not yield a common ranking of 3 against 5. -/
theorem rivals :
    helps network 3 5 0 start ∧ helps network 5 3 0 start ∧
    Reason (viewer 2) (fun w => better network (pool w) 3 3 5) ∧
    Reason (viewer 4) (fun w => better network (pool w) 5 5 3) ∧
    better network (pool start) 3 3 5 ∧ better network (pool start) 5 5 3 ∧
    ¬ common (pool start) 3 5 3 5 ∧
    ¬ PassiveAgreement.agree (view (viewer 2)) (view (viewer 4)) start start
      (fun w => better network (pool w) 3 3 5) (fun w => better network (pool w) 5 3 5) := by
  have reverse (x y) (share : shared network x y) : shared network y x := by
    obtain ⟨g,on,one,two,left,right⟩ := share
    exact ⟨g,on,two,one,right,left⟩
  have link : overlap network 5 3 :=
    ⟨4,reverse _ _ (two 4 (.inr (.inl rfl))),reverse _ _ (two 3 (.inl rfl))⟩
  have back := (IV.p31 ground.cognition dates threat link).2.2.2.2
  have left := decided true
  have right := decided false
  refine ⟨linked.2.2.1,(back _ _).mpr linked.2.2.2.2.1,
    rational 2 3 5,rational 4 5 3,left,right,?_,?_⟩
  · exact fun share => exclusive right (carry arranged share left).1
  exact fun agree => exclusive right (Eq.mp (agree _ _ rfl rfl) left)

/-- Self is always a maximum for self. On the available
organizations 4 is a maximum for both. 3 need not be. -/
theorem maxima :
    best network (pool start) 3 3 ∧ ¬ best network (pool start) 5 3 ∧
    best network (pool start) 3 4 ∧ best network (pool start) 5 4 := by
  have all : best network (pool start) 4 4 := (maximum arranged).mpr fun _ _ hit => hit
  have member (x : Nat) : ∀ g, pool start g → g x → g 4 := by
    rintro _ ⟨_,rfl|rfl⟩ _
    · exact .inr rfl
    exact .inl rfl
  exact ⟨(maximum arranged).mpr fun _ _ hit => hit,
    fun yes => (by unfold pair; decide : ¬pair 4 5 3)
      ((maximum arranged).mp yes _ ⟨rfl,.inr rfl⟩ (.inr rfl)),
    maximalForOther arranged (member 3) all,maximalForOther arranged (member 5) all⟩

open III.FavouredBeliefTests III.PromotingActionTests III.PromotingAction

/-- The two roles use the booking procedure as an implementation
of a binary choice. Each sign has a genuine bodily attempt under
IV.19. These are separate trials of the booking mechanism. -/
theorem implement (up : Bool) :
    Starts (claim up) plan 4 ∧ JudgingDesire.command (claim up) 4 ∧
    ∀ setting : Bool, (plan.forecast 2 4 up ↔ setting = true) →
      better network (pool start) (option up) (option setting) (option (!setting)) := by
  exact (begins (JudgingDesireTests.trial up) ConsciousValueTests.knows (ready up)
    (JudgingDesireTests.laws up false) option (decided up)).2

/-- The actual comparative proposition is the output of an
active exercise in the corresponding observer. Every contribution
to this exercise is recoverable from the common property. -/
theorem deliberate (n a b : Nat) (yes : better network (pool start) (n+1) a b) :
    let x := ideas.idea (n+1)
    (∀ w, value history mechanism x 0 w = better network (pool w) (n+1) a b) ∧
    action (viewer n) history mechanism x 0 ∧
    From stock (OriginOfAction.account history mechanism x 0) := by
  intro x
  have observed (z) (w : W) : value history mechanism z 0 w = clock.present z w 0 :=
    (readIff ground operation _ _ _ _).mp ⟨_,(actIff w z _).mpr rfl,rfl⟩
  have guided (w) : GuidedLife.guides (readings stock) history mechanism x 0 w := by
    intro z k used v eq
    have key : k = 0 := used.2.2
    subst k
    have flag : w.1 = v.1 := congrFun eq ()
    rw [observed,observed]
    simp [clock,flag]
  refine ⟨?_,GuidedLife.understanding ground operation (origin (base n) (gathered stock))
    (guided _),(globalTest ground operation stock start).mpr guided⟩
  intro w
  rw [observed]
  have ne : x ≠ 0 := by change 3*(n+1)+3 ≠ 0; omega
  apply propext
  constructor
  · intro live
    have flag := (live.resolve_left ne).1
    have eq : pool start = pool w := by funext g; simp [pool,flag]
    exact eq ▸ yes
  intro betterHere
  obtain ⟨g,⟨⟨on,_⟩,_⟩,_⟩ := betterHere.2
  exact .inr ⟨on.1,Nat.zero_le _⟩

theorem bothActive :
    action (viewer 2) history mechanism (ideas.idea 3) 0 ∧
    action (viewer 4) history mechanism (ideas.idea 5) 0 ∧
    (∀ w, value history mechanism (ideas.idea 3) 0 w = better network (pool w) 3 3 5) ∧
    (∀ w, value history mechanism (ideas.idea 5) 0 w = better network (pool w) 5 5 3) := by
  have left := deliberate 2 3 5 (decided true)
  have right := deliberate 4 5 3 (decided false)
  exact ⟨left.2.1,right.2.1,left.1,right.1⟩

end Ethica.Proofs.IV.MutualReasonTests
