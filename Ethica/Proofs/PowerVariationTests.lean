import Ethica.Proofs.PowerVariation
import Ethica.Proofs.IdeaEventTests

namespace Ethica.Proofs.III.PowerVariationTests

open I II IdeaEvents BodilyDispositions PowerVariation PartII
open II.IdeaEventTests (Trial on)

/-- The two independent inputs of II.9's corollary. Body 1 can
produce 9 throughout its life, and 2 when 3 is available. The
ideas of 1, 3, 9 and 2 are 5, 15, 45 and 10 respectively.
25 always accompanies 5. Likewise 35 accompanies 15. -/
def premise (b a e z : Nat) :=
  (e = 2 ∧ (z = 1 ∨ z = 3)) ∨ (e = 9 ∧ (z = 1 ∨ z = 8)) ∨
  (e = 10 ∧ (z = b ∨ z = a)) ∨ (e = 45 ∧ z = 5) ∨
  (e ≠ 0 ∧ e ≠ 2 ∧ e ≠ 9 ∧ e ≠ 10 ∧ e ≠ 45 ∧ z = 0)

def edge (z e : Nat) :=
  z = 0 ∨ premise 5 15 e z ∨ premise 25 35 e z

def frame : Frame Nat Nat Trial :=
  { IdeaEventTests.frame with cause := edge, needs := fun e z => edge z e }

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := 5*x
  object y := y/5
  faithful := by intro x; omega
  aspect y := if y % 5 = 0 then 0 else 1
  thinking := by intro x; simp

theorem dated (e) : agrees ideas e := IdeaEventTests.exactDates e

inductive Wiring where
  | both
  | bypassMind
  | bypassCause

def mind : Wiring → Nat
  | .bypassMind => 25
  | _ => 5

def stimulus : Wiring → Nat
  | .bypassCause => 35
  | _ => 15

def row (c : Wiring) := premise (mind c) (stimulus c)

def account (c : Wiring) : CausalAccount frame where
  rule e req := req = row c e
  exerts w z e := row c e z ∧ if z = 0 then on w e else on w z
  produces := by
    rintro e _ rfl z hit
    rcases hit with a|a|⟨eq,left|right⟩|a|a
    · exact .inr (.inl (.inl a))
    · exact .inr (.inl (.inr (.inl a)))
    · cases c
      · exact .inr (.inl (.inr (.inr (.inl ⟨eq,.inl left⟩))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨eq,.inl left⟩))))
      · exact .inr (.inl (.inr (.inr (.inl ⟨eq,.inl left⟩))))
    · cases c
      · exact .inr (.inl (.inr (.inr (.inl ⟨eq,.inr right⟩))))
      · exact .inr (.inl (.inr (.inr (.inl ⟨eq,.inr right⟩))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨eq,.inr right⟩))))
    · exact .inr (.inl (.inr (.inr (.inr (.inl a)))))
    · exact .inl a.2.2.2.2.2
  external := by
    rintro e _ rfl z hit
    cases c <;> simp only [row,mind,stimulus,premise] at * <;> omega
  present := by
    intro w z e hit
    have actual := hit.2
    split at actual
    · subst z; exact Or.inl rfl
    · exact actual
  covers := by
    intro w e here
    refine ⟨_,rfl,?_⟩
    intro z req
    refine ⟨req,?_⟩
    split
    · exact here
    rcases req with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩ | ⟨_,_,_,_,_,eq⟩
    all_goals cases c <;> simp [frame,IdeaEventTests.frame,on,mind,stimulus] at * <;> grind
  sufficient := by
    rintro e _ rfl w use
    by_cases two : e = 2
    · subst e
      have h := use 1 (.inl ⟨rfl,.inl rfl⟩)
      have k := use 3 (.inl ⟨rfl,.inr rfl⟩)
      simp [frame,IdeaEventTests.frame,on] at *
      exact ⟨h.2,k.2⟩
    by_cases nine : e = 9
    · subst e
      have h := use 1 (.inr (.inl ⟨rfl,.inl rfl⟩))
      simp [frame,IdeaEventTests.frame,on] at *
      exact h.2
    by_cases ten : e = 10
    · subst e
      have h := use (mind c) (.inr (.inr (.inl ⟨rfl,.inl rfl⟩)))
      have k := use (stimulus c) (.inr (.inr (.inl ⟨rfl,.inr rfl⟩)))
      cases c <;> simp [frame,IdeaEventTests.frame,on,mind,stimulus] at * <;> exact ⟨h.2,k.2⟩
    by_cases last : e = 45
    · subst e
      have h := use 5 (.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))))
      simp [frame,IdeaEventTests.frame,on] at *
      exact h.2
    by_cases zero : e = 0
    · subst e; exact .inl rfl
    exact (use 0 (.inr (.inr (.inr (.inr ⟨zero,two,nine,ten,last,rfl⟩))))).2

theorem only {x : Nat} (s : Substance frame x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 := by
    refine ⟨Or.inl rfl,?_⟩
    intro y h
    simp [frame,edge,premise] at h
    exact h
  refine ⟨?_,fun _ _ h => h,⟨(true,true),0,Or.inl rfl,fun _ mode => (mode.2.1
    (only mode.1).symm).elim⟩,⟨(account .both).reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (only sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl rfl⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl

def subject : Observer ideas Trial where
  act y := y = 5
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨5,rfl⟩
  now := (true,false)
  actual := by rintro _ rfl; simp [frame,IdeaEventTests.frame,on]
  fidelity x := (dated x _).mp
  subject := 1
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change 5*z = 5 at eq; omega
  absent := ⟨(false,false),by simp [frame,IdeaEventTests.frame,on]⟩
  object x := x = 1
  includes := rfl
  view _ w := w

def test (e : Nat) := e = 2 ∨ e = 9

def day (b : Bool) : Trials subject Unit where
  date _ := (true,b)
  actual := by rintro _ _ rfl; simp [frame,IdeaEventTests.frame,on]
  fidelity _ x := (dated x _).mp
  event _ x e := x = 1 ∧ test e ∧ on (true,b) e

theorem need (c) : requiresBody (account c) subject.subject test := by
  rintro _ (rfl|rfl) _ rfl
  · exact .inl ⟨rfl,.inl rfl⟩
  · exact .inr (.inl ⟨rfl,.inl rfl⟩)

theorem law (b c) : Registration ((day b).during ()) (account c) ((day b).event ()) := by
  constructor
  · exact fun _ e _ _ => dated e
  · rintro _ e (rfl : _ = 1) ⟨_,check,yes⟩
    exact member (need c) check yes
  · intro x e _ _ z active v eq
    have same : (true,b) = v := eq
    exact same ▸ active

theorem reg (b c) : (day b).Registered (account c) 1 := by
  have yes : (day b).event () 1 9 := ⟨rfl,.inr rfl,by simp [on]⟩
  exact ⟨fun _ => law b c,⟨(),_,yes,II.p12 _ ground (law b c) 1 rfl 9 yes⟩,
    fun no => (no rfl).elim⟩

theorem observed (b c) (e) (act : bodily (day b) (account c) test e) :
    BodilyDispositions.repertoire (day b).event 1 e := by
  obtain ⟨hit,s,use⟩ := act
  exact ⟨s,rfl,hit,occurs use⟩

theorem power (b c) (direct : mind c = 5) :
    TrialsOfPower (day b) (account c) test := by
  refine ⟨reg b c,observed b c,?_⟩
  rintro s _ (rfl|rfl) _
  all_goals
    refine ⟨(false,b),by simp [frame,IdeaEventTests.frame,subject,on],?_⟩
    intro z ne
    simp [subject,ideas,account,day,row,premise,direct] at ne ⊢
    cases c <;> simp [stimulus,mind] at direct ⊢ <;> grind [on]

theorem physical (b b' c) (e) (check : test e) :
    apart (account c) (true,b') (true,b) 3 e := by
  rcases check with rfl|rfl <;> intro z ne <;>
    simp [account,row,premise] <;> grind [on]

theorem controlled (b b') : control (day b) (day b') (account .both) test 3 := by
  intro t e check _
  refine ⟨(),physical b b' _ e check,?_⟩
  rcases check with rfl|rfl <;> intro z ne <;>
    simp [account,row,premise,day,mind,stimulus,ideas] at * <;> grind [on]

theorem first (c e) :
    bodily (day false) (account c) test e ↔ e = 9 := by
  constructor
  · rintro ⟨rfl|rfl,s,hit⟩
    · have h := occurs hit
      simp [frame,IdeaEventTests.frame,day,on] at h
    · rfl
  · rintro rfl
    exact ⟨.inr rfl,(),member (need c) (.inr rfl) (by simp [day,frame,IdeaEventTests.frame,on])⟩

theorem second (c e) :
    bodily (day true) (account c) test e ↔ test e := by
  refine ⟨And.left,fun check => ⟨check,(),member (need c) check ?_⟩⟩
  rcases check with rfl|rfl <;> simp [frame,IdeaEventTests.frame,day,on]

theorem added (c) :
    new (bodily (day false) (account c) test) (bodily (day true) (account c) test) 2 :=
  ⟨(second _ _).mpr (.inl rfl),mt (first _ _).mp (by decide)⟩

theorem gain (c) :
    moreWays (bodily (day false) (account c) test) (bodily (day true) (account c) test) := by
  refine ⟨2,⟨fun j => if j.val = 0 then 2 else 9,?_,?_⟩,?_⟩
  · intro j
    apply (second _ _).mpr
    dsimp
    split <;> simp [test]
  · intro j k eq
    apply Fin.ext
    dsimp at eq
    split at eq <;> split at eq <;> omega
  · rintro ⟨a,ok,inj⟩
    exact (by decide : (0 : Fin 2) ≠ 1)
      (inj (((first _ _).mp (ok 0)).trans ((first _ _).mp (ok 1)).symm))

theorem parallel (x y) : Path frame.cause x y ↔
    Path (IdeaOrder frame ideas) (ideas.idea x) (ideas.idea y) :=
  II.byAnalysis ground.cognition ideas ((show CausalReading frame from
    fun _ _ need => .edge need).onTargets (· = y)) x y rfl

theorem direct :
    moreWays (bodily (day false) (account .both) test) (bodily (day true) (account .both) test) ∧
    moreWays (thinking (day false) (account .both) test) (thinking (day true) (account .both) test) ∧
    new (thinking (day false) (account .both) test) (thinking (day true) (account .both) test) 10 ∧
    input (account .both) (true,true) 5 10 ∧
    decisive (account .both) (true,true) (true,false) 3 2 ∧
    decisive (account .both) (true,true) (true,false) 15 10 := by
  have answer := III.p11 ground (need .both) (power false .both rfl)
    (power true .both rfl) (controlled _ _) (controlled _ _)
  obtain ⟨thought,_,_,_,both⟩ := answer.2.2.1 2 (added .both)
  exact ⟨gain _,answer.1.mp (gain _),thought,both⟩

theorem perception (c) :
    (day true).receives (account c) 1 2 ∧ Fits (day true).able 2 ∧
    (day true).able 10 ∧ ¬ (day false).able 10 := by
  have both (e) (check : test e) : received (day true).event (account c) (day true).date () 1 e := by
    have yes : (day true).event () 1 e :=
      ⟨rfl,check,by rcases check with rfl|rfl <;> simp [on]⟩
    obtain ⟨req,law,body,acts⟩ := (reg true c).laws () |>.active 1 e rfl yes
    change req = row c e at law
    subst req
    rcases check with rfl|rfl
    · exact ⟨3,yes,by decide,_,rfl,body,.inl ⟨rfl,.inr rfl⟩,acts⟩
    · exact ⟨8,yes,by decide,_,rfl,body,.inr (.inl ⟨rfl,.inr rfl⟩),acts⟩
  have many : (day true).receives (account c) 1 2 := by
    refine ⟨fun j => if j.val = 0 then 2 else 9,fun j => ⟨(),both _ ?_⟩,?_⟩
    · dsimp
      split <;> simp [test]
    · intro j k eq
      apply Fin.ext
      dsimp at eq
      split at eq <;> split at eq <;> omega
  obtain ⟨size,yes,_⟩ := II.byRegisteredTrials _ ground (reg true c) many
  refine ⟨many,size,yes 2 ⟨(),rfl,.inl rfl,by simp [on]⟩,?_⟩
  rintro ⟨s,_,z,_,stable⟩
  have actual := stable _ rfl
  simp [Trials.during,day,frame,IdeaEventTests.frame,on] at actual

theorem baseline (c b) : thinking (day b) (account c) test 45 := by
  obtain ⟨req,law,acts⟩ := (account c).covers (true,b) 45
    (by simp [frame,IdeaEventTests.frame,on])
  change req = row c 45 at law
  subst req
  exact ⟨⟨9,.inr rfl,rfl⟩,(),_,rfl,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))),acts⟩

theorem noMind : ¬ input (account .bypassMind) (true,true) 5 10 := by
  rintro ⟨_,rfl,hit,_⟩
  simp [row,premise,mind,stimulus] at hit

/-- Keep the world, all edges, the full II.7 equivalence, II.14
and even direct edges from 5 and 15 to 10. Thought 10 occurs and
is perceived. But 25 rather than 5 supplies its first input. -/
theorem spectator :
    (∀ x y, Path frame.cause x y ↔
      Path (IdeaOrder frame ideas) (ideas.idea x) (ideas.idea y)) ∧
    frame.cause 5 10 ∧ frame.cause 15 10 ∧
    (day true).Registered (account .bypassMind) 1 ∧
    Fits (day true).able 2 ∧ (day true).able 10 ∧ ¬ (day false).able 10 ∧
    moreWays (bodily (day false) (account .bypassMind) test)
      (bodily (day true) (account .bypassMind) test) ∧
    ¬ ReflectiveOrder.Interrupt (account .bypassMind) ideas (true,true) 1 2 ∧
    thinking (day false) (account .bypassMind) test =
      thinking (day true) (account .bypassMind) test := by
  obtain ⟨_,many,yes,no⟩ := perception .bypassMind
  refine ⟨parallel,by simp [frame,edge,premise],by simp [frame,edge,premise],reg _ _,many,yes,no,gain _,?_,?_⟩
  · intro remove
    obtain ⟨s,seen⟩ := yes
    exact noMind (ReflectiveOrder.indispensable _ (e := 2) seen
      (need .bypassMind _ (.inl rfl)) (fun w => (dated _ w).mp) remove).1
  · funext y
    apply propext
    constructor
    · rintro ⟨⟨_,rfl|rfl,rfl⟩,s,hit⟩
      · have here := occurs hit
        simp [day,frame,IdeaEventTests.frame,ideas,on] at here
      · exact baseline _ _
    · rintro ⟨⟨_,rfl|rfl,rfl⟩,s,hit⟩
      · exact (noMind hit).elim
      · exact baseline _ _

theorem noCause : ¬ input (account .bypassCause) (true,true) 15 10 := by
  rintro ⟨_,rfl,hit,_⟩
  simp [row,premise,mind,stimulus] at hit

/-- Here the mind really helps produce the extra thought. Only
the other contributor is replaced by a correlated one, 35. Even
an exact increase of both powers cannot identify that contributor. -/
theorem replacement :
    TrialsOfPower (day false) (account .bypassCause) test ∧
    TrialsOfPower (day true) (account .bypassCause) test ∧
    moreWays (bodily (day false) (account .bypassCause) test)
      (bodily (day true) (account .bypassCause) test) ∧
    moreWays (thinking (day false) (account .bypassCause) test)
      (thinking (day true) (account .bypassCause) test) ∧
    decisive (account .bypassCause) (true,true) (true,false) 3 2 ∧
    input (account .bypassCause) (true,true) 5 10 ∧
    input (account .bypassCause) (true,true) 35 10 ∧
    ¬ input (account .bypassCause) (true,true) 15 10 ∧
    ¬ control (day false) (day true) (account .bypassCause) test 3 := by
  have before := power false .bypassCause rfl
  have after := power true .bypassCause rfl
  have inc := gain .bypassCause
  have change := added .bypassCause
  have need' := need .bypassCause
  have seen := (correspondence ground need' after _).mpr ⟨2,change.1,rfl⟩
  obtain ⟨s,_,eq,_,active⟩ := seen.2
  change _ = row .bypassCause 10 at eq
  subst_vars
  refine ⟨before,after,inc,?_,isolate (by simp [frame,IdeaEventTests.frame,on])
    (by simp [frame,IdeaEventTests.frame,on]) (physical _ _ _ _ (.inl rfl)),
    ⟨_,rfl,.inr (.inr (.inl ⟨rfl,.inl rfl⟩)),active⟩,
    ⟨_,rfl,.inr (.inr (.inl ⟨rfl,.inr rfl⟩)),active⟩,noCause,?_⟩
  · simpa only [moreWays,thresholds ground need' before,thresholds ground need' after] using inc
  · intro same
    obtain ⟨_,_,_,_,_,_,mental⟩ := helped ground need' before after same change
    exact noCause mental.1

end Ethica.Proofs.III.PowerVariationTests
