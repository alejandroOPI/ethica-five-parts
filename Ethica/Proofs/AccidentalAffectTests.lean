import Ethica.Proofs.AccidentalAffect
import Ethica.Proofs.Witness

namespace Ethica.Proofs.III.AccidentalAffectTests
open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect

/-- Trial 1 brings 2 and 3 together. Trial 2 repeats just 2 after
learning, trial 3 before learning. Trials 0 and 4 are the corresponding
controls without either object. A new source 9 is tested on 5 and 6.
The first coordinate removes the subject while keeping the other inputs. -/
abbrev World := Bool × Nat

def cue (n : Nat) := n = 1 ∨ n = 2 ∨ n = 3
def stranger (n : Nat) := n = 5 ∨ n = 6
def linked (n : Nat) := n = 2 ∨ n = 5
def pattern (n : Nat) := n = 1 ∨ linked n

def live (w : World) (x : Nat) :=
  match x % 10 with
  | 1 => w.1 = true
  | 2 | 4 => cue w.2
  | 3 => w.2 = 1
  | 5 => pattern w.2
  | 6 => w.1 = true ∧ pattern w.2
  | 7 => w.1 = true ∧ ¬ pattern w.2
  | 8 | 9 => stranger w.2
  | _ => True

def edge (z e : Nat) := z = 0 ∨
  (e = 4 ∧ (z = 1 ∨ z = 2)) ∨ (e = 8 ∧ (z = 1 ∨ z = 9)) ∨
  (e = 5 ∧ (z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 8)) ∨
  (e = 6 ∧ (z = 1 ∨ z = 5)) ∨ (e = 16 ∧ (z = 11 ∨ z = 15)) ∨
  (e = 7 ∧ z = 1) ∨ (e = 17 ∧ z = 11) ∨ (z = 11 ∧ e = 15) ∨ (z = 15 ∧ e = 11)

def frame : Frame Nat Nat World where
  inside := Witness.frame.inside
  -- The learned pattern retains the analysis of the touch (2 → 4 → 5).
  -- This adds no direct cause and supplies no current contact with 2.
  needs e z := edge z e ∨ (e = 5 ∧ z = 2)
  cause := edge
  common _ _ := True
  holds := live
  has := Witness.frame.has
  limitedBy _ _ := False

theorem reading : CausalReading frame := by
  rintro x y (direct|⟨rfl,rfl⟩)
  · exact .edge direct
  exact .step (middle := 4) (by simp [frame,edge]) (.edge (by simp [frame,edge]))

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+10
  object y := y-10
  faithful := by intro x; omega
  aspect y := if 10 ≤ y then 0 else 1
  thinking := by intro x; simp

theorem dated (e) : IdeaEvents.agrees ideas e := by
  intro w
  simp [frame,ideas,live]

def pair (u v z : Nat) := z = u ∨ z = v

inductive Rule : Nat → (Nat → Prop) → Prop where
  | root : Rule 0 (fun _ => False)
  | other (e) : e ≠ 0 → e ≠ 6 → e ≠ 7 → e ≠ 16 → e ≠ 17 → Rule e (· = 0)
  | touch : Rule 4 (pair 1 2)
  | similar : Rule 8 (pair 1 9)
  | paired : Rule 5 (pair 1 3)
  | repeatCue : Rule 5 (pair 1 4)
  | transfer : Rule 5 (pair 1 8)
  | gain : Rule 6 (pair 1 5)
  | loss : Rule 7 (· = 1)
  | gainIdea : Rule 16 (pair 11 15)
  | lossIdea : Rule 17 (· = 11)

def acts (w : World) (z e : Nat) :=
  live w z ∧
  if e = 6 then z = 1 ∨ z = 5
  else if e = 16 then z = 11 ∨ z = 15
  else if e = 7 then z = 1 ∧ ¬ pattern w.2
  else if e = 17 then z = 11 ∧ ¬ pattern w.2
  else if e = 5 ∧ (z = 4 ∨ z = 8) then linked w.2
  else live w e

def account : CausalAccount frame where
  rule := Rule
  exerts := acts
  produces := by
    intro e req law z hit
    change edge z e
    cases law <;> simp [pair,edge] at * <;> grind
  external := by
    intro e req law z hit
    cases law <;> simp [pair] at * <;> grind
  present := fun _ _ _ h => h.1
  covers := by
    intro w e yes
    change live w e at yes
    by_cases a : e = 0
    · subst e; exact ⟨_,.root,fun _ bad => bad.elim⟩
    by_cases b : e = 6
    · subst e
      change w.1 = true ∧ pattern w.2 at yes
      refine ⟨_,.gain,?_⟩
      rintro _ (rfl|rfl) <;> simp [acts,live,yes]
    by_cases c : e = 7
    · subst e; refine ⟨_,.loss,?_⟩; rintro _ rfl; simpa [live,acts] using yes
    by_cases k : e = 16
    · subst e
      change w.1 = true ∧ pattern w.2 at yes
      refine ⟨_,.gainIdea,?_⟩
      rintro _ (rfl|rfl) <;> simp [acts,live,yes]
    by_cases l : e = 17
    · subst e; refine ⟨_,.lossIdea,?_⟩; rintro _ rfl; simpa [live,acts] using yes
    refine ⟨_,.other _ a b c k l,?_⟩
    rintro _ rfl
    exact ⟨trivial,by simpa [b,c,k,l] using yes⟩
  sufficient := by
    intro e req law w use
    change live w e
    cases law with
    | root => trivial
    | other _ _ b c k l =>
      have yes := (use 0 rfl).2
      simp only [ite_eq_right b,ite_eq_right c,ite_eq_right k,ite_eq_right l] at yes
      simpa using yes
    | touch | similar | paired | repeatCue | transfer => exact (use 1 (.inl rfl)).2
    | gain => exact ⟨(use 1 (.inl rfl)).1,(use 5 (.inr rfl)).1⟩
    | gainIdea => exact ⟨(use 11 (.inl rfl)).1,(use 15 (.inr rfl)).1⟩
    | loss => exact ⟨(use 1 rfl).1,(use 1 rfl).2.2⟩
    | lossIdea => exact ⟨(use 11 rfl).1,(use 11 rfl).2.2⟩

theorem only {x : Nat} (s : Substance frame x) : x = 0 :=
  (s.2 0 (.inl (.inl rfl))).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 := by
    refine ⟨Or.inl rfl,?_⟩
    intro y h
    simp [frame,edge] at h
    exact h
  refine ⟨?_,fun _ _ h => .inl h,⟨(true,0),0,trivial,fun _ mode => (mode.2.1
    (only mode.1).symm).elim⟩,⟨account.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (only sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,.inl (.inl rfl)⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl

def o : Observer ideas World where
  act y := y = 11
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨11,rfl⟩
  now := (true,0)
  actual := by rintro _ rfl; rfl
  fidelity x := (dated x _).mp
  subject := 1
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+10 = 11 at eq; omega
  absent := ⟨(false,0),Bool.false_ne_true⟩
  object x := x = 1
  includes := rfl
  view _ w := w

def topic (b : Bool) : Topic Nat := ⟨3,if b then 6 else 7,b⟩
def panel (b : Bool) (e : Nat) := e = (topic b).effect

def d : Trials o Nat where
  date n := (true,n)
  actual := by rintro _ _ rfl; rfl
  fidelity _ x := (dated x _).mp
  event n x e := x = 1 ∧ (e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8) ∧ live (true,n) e

abbrev day (n : Nat) := atTime d n

theorem need (b) : requiresBody account o.subject (panel b) := by
  rintro _ (rfl : _ = (topic b).effect) req law
  cases b
  · change Rule 7 _ at law
    cases law <;> simp [o] at *
  · change Rule 6 _ at law
    cases law <;> simp [pair,o] at *

theorem laws (n) : Registration (d.during n) account (d.event n) := by
  constructor
  · exact fun _ e _ _ => dated e
  · rintro _ e (rfl : _ = 1) ⟨_,rfl|rfl|rfl|rfl|rfl,yes⟩
    · refine ⟨_,Rule.touch,.inl rfl,?_⟩
      rintro _ (rfl|rfl) <;> exact ⟨by first | exact rfl | exact yes,yes⟩
    · change n = 1 ∨ n = 2 ∨ n = 5 at yes
      rcases yes with rfl|rfl|rfl
      · refine ⟨_,Rule.paired,.inl rfl,?_⟩
        rintro _ (rfl|rfl) <;> exact ⟨rfl,.inl rfl⟩
      · refine ⟨_,Rule.repeatCue,.inl rfl,?_⟩
        rintro _ (rfl|rfl)
        · exact ⟨rfl,.inr (.inl rfl)⟩
        · exact ⟨.inr (.inl rfl),.inl rfl⟩
      · refine ⟨_,Rule.transfer,.inl rfl,?_⟩
        rintro _ (rfl|rfl)
        · exact ⟨rfl,.inr (.inr rfl)⟩
        · exact ⟨.inl rfl,.inr rfl⟩
    · exact member (need true) rfl yes
    · exact member (need false) rfl yes
    · refine ⟨_,Rule.similar,.inl rfl,?_⟩
      rintro _ (rfl|rfl) <;> exact ⟨by first | exact rfl | exact yes,yes⟩
  · intro x e _ _ z active v same
    have eq : d.date n = v := same
    exact eq ▸ active

theorem event (n) : ∃ e, d.event n 1 e := by
  by_cases hp : pattern n
  · exact ⟨6,rfl,.inr (.inr (.inl rfl)),rfl,hp⟩
  exact ⟨7,rfl,.inr (.inr (.inr (.inl rfl))),rfl,hp⟩

theorem reg : d.Registered account 1 := by
  obtain ⟨e,hit⟩ := event 0
  exact ⟨laws,⟨0,e,hit,II.p12 _ ground (laws 0) 1 rfl e hit⟩,fun no => (no rfl).elim⟩

theorem power (n b) : TrialsOfPower (day n) account (panel b) := by
  obtain ⟨e,hit⟩ := event n
  refine ⟨⟨fun _ => laws n,⟨(),e,hit,d.represented ground reg _ _ hit⟩,
    fun no => (no rfl).elim⟩,?_,?_⟩
  · rintro a ⟨check,s,act⟩
    exact ⟨s,rfl,by cases b <;> simp [panel,topic] at check <;> simp [check],occurs act⟩
  · rintro s _ (rfl : _ = (topic b).effect) _
    cases b
    all_goals
      refine ⟨(false,n),Bool.false_ne_true,?_⟩
      intro z ne
      simp [ideas,o,account,day,atTime,d,acts,topic] at ne ⊢
      grind [live]

def excludes (_ _ : Nat) := False
def archive : Archive Nat Nat where
  met t x := t = 1 ∧ (x = 2 ∨ x = 3)
  code := Eq
  nonempty x := ⟨x,rfl⟩
  impacts _ _ := 2
  depth _ := 2
  erased _ _ _ := False

def ink (x z k : Nat) := x = k ∧
  ((x = 2 ∧ (z = 4 ∨ z = 8)) ∨ (x = 3 ∧ z = 5) ∨ (x = 9 ∧ z = 8))

theorem clear (n x) : ¬ veto d 1 excludes n x := by rintro ⟨_,_,bad⟩; exact bad

theorem touch (n) (yes : cue n) : contact d.event account d.date n 1 2 4 := by
  refine ⟨⟨rfl,.inl rfl,yes⟩,by decide,_,Rule.touch,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl) <;> exact ⟨by first | exact rfl | exact yes,yes⟩

theorem fresh (n) (yes : stranger n) : contact d.event account d.date n 1 9 8 := by
  refine ⟨⟨rfl,.inr (.inr (.inr (.inr rfl))),yes⟩,by decide,_,Rule.similar,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl) <;> exact ⟨by first | exact rfl | exact yes,yes⟩

theorem paired : contact d.event account d.date 1 1 3 5 := by
  refine ⟨⟨rfl,.inr (.inl rfl),.inl rfl⟩,by decide,_,Rule.paired,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl) <;> exact ⟨rfl,.inl rfl⟩

theorem mem (n) (past : 1 < n) : Memory d account archive ink 1 n where
  past := past
  met := by
    rintro _ ⟨_,rfl|rfl⟩
    · exact ⟨4,touch 1 (.inl rfl)⟩
    · exact ⟨5,paired⟩
  code := by
    rintro _ ⟨_,rfl|rfl⟩ z ⟨_,_,req,law,body,other,_⟩ k
    all_goals
      change Rule _ _ at law
      cases law <;> simp [pair,archive,ink,o] at *
  cut := fun _ _ => Nat.le_refl _
  keep := fun _ _ _ _ _ => id

theorem fixedOff (b u v) (hu : ¬ pattern u) (hv : ¬ pattern v) :
    fixed d account (panel b) u v := by
  rintro _ (rfl : _ = (topic b).effect) req law z member
  cases b
  · change Rule 7 _ at law
    cases law <;> try contradiction
    subst z
    simp [d,account,acts,live,topic,hu,hv]
  · change Rule 6 _ at law
    cases law <;> simp [pair] at *
    rcases member with rfl|rfl <;> simp [d,account,acts,topic,live,hu,hv]

theorem off (n) (no : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5) : ¬ pattern n := by
  simp [pattern,linked,no]

theorem first (b) : Controls d account (panel b) 0 4 3 2 2 4 where
  off := by change ¬ cue 0; simp [cue]
  absent := by change ¬ cue 4; simp [cue]
  alone := touch 3 (.inr (.inr rfl))
  now := touch 2 (.inr (.inl rfl))
  untrained := power _ _
  single := power _ _
  compare := fixedOff b 0 4 (off _ (by decide)) (off _ (by decide))
  neutral := fixedOff b 4 3 (off _ (by decide)) (off _ (by decide))
  indirect := by
    rintro _ (rfl : _ = (topic b).effect) req law
    cases b
    · change Rule 7 _ at law; cases law <;> simp at *
    · change Rule 6 _ at law; cases law <;> simp [pair] at *

theorem second (b) : Controls d account (panel b) 0 4 6 5 9 8 where
  off := by change ¬ stranger 0; simp [stranger]
  absent := by change ¬ stranger 4; simp [stranger]
  alone := fresh 6 (.inr rfl)
  now := fresh 5 (.inl rfl)
  untrained := power _ _
  single := power _ _
  compare := fixedOff b 0 4 (off _ (by decide)) (off _ (by decide))
  neutral := fixedOff b 4 6 (off _ (by decide)) (off _ (by decide))
  indirect := by
    rintro _ (rfl : _ = (topic b).effect) req law
    cases b
    · change Rule 7 _ at law; cases law <;> simp at *
    · change Rule 6 _ at law; cases law <;> simp [pair] at *

theorem link (n) (ok : linked n) : coupled d 1 archive ink n 2 := by
  intro all x k code active
  change x = k at code
  subst k
  obtain ⟨t,_,kept⟩ := active
  obtain ⟨_,hp,_⟩ := (archive.retainedIff t x n).mp kept
  obtain ⟨y,⟨_,cases⟩,rfl⟩ := hp
  rcases cases with rfl|rfl
  · exact all 2 rfl
  · exact ⟨5,⟨rfl,.inr (.inl rfl),.inr ok⟩,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem controlled (u v b) : control (day u) (day v) account (panel b) (if b then 5 else 1) := by
  rintro _ _ (rfl : _ = (topic b).effect) _
  refine ⟨(),?_ ,?_⟩
  all_goals
    intro z diff actsNow
    cases b <;> simp [ideas,account,topic,day,d,atTime,acts] at diff actsNow ⊢
    all_goals grind [live]

theorem learned (b) : Felt d (day 0) account (panel b) ink excludes 1 1 (topic b) := by
  have mark : ∃ k, ink 3 5 k := ⟨3,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  have old : Image d account ink excludes 1 1 3 :=
    ⟨5,paired,(II.p17 d ground reg paired (.inr rfl) mark (Nat.le_refl _) (clear 1 3)).mpr
      fun _ key => ⟨5,paired.1,key⟩⟩
  obtain ⟨_,_,up,down,_⟩ := III.p11 ground (need b) (power 0 b) (power 1 b)
    (controlled 0 1 b) (controlled 1 0 b)
  refine ⟨old,?_⟩
  cases b
  · have lost : new (bodily (day 1) account (panel false)) (bodily (day 0) account (panel false)) 7 := by
      refine ⟨⟨rfl,(),member (need false) rfl ⟨rfl,off _ (by decide)⟩⟩,?_⟩
      rintro ⟨_,_,used⟩
      exact (show live (true,1) 7 from occurs used).2 (.inl rfl)
    exact ⟨lost,(down _ lost).1⟩
  · have got : new (bodily (day 0) account (panel true)) (bodily (day 1) account (panel true)) 6 := by
      refine ⟨⟨rfl,(),member (need true) rfl ⟨rfl,.inl rfl⟩⟩,?_⟩
      rintro ⟨_,_,used⟩
      exact off 0 (by decide) (show live (true,0) 6 from occurs used).2
    exact ⟨got,(up _ got).1⟩

def budget : HinderingImage.Resource account o.subject 7 where
  limit _ := 1
  load z := if z = 5 then 1 else 0
  cost y := if y = 1 then 1 else 0
  joint := by
    intro w z y active use
    by_cases hz : z = 5
    · subst z
      have yes : pattern w.2 := by simpa [o,account,acts,live] using active.2
      exact (use.2.2 yes).elim
    simp [hz]
    split <;> decide

theorem five {z k} (mark : ink 3 z k) : z = 5 := by simp [ink] at mark; exact mark.2

theorem route (n b) : Route d account ink archive 1 n (topic b) := by
  refine ⟨3,rfl,?_⟩
  cases b
  · change ∃ cost : HinderingImage.Resource account o.subject 7, _
    refine ⟨budget,?_⟩
    intro z _ key req rule
    have eq := five key
    subst z
    exact ⟨1,need false 7 rfl req rule,by change 1 < 1 + 1; decide⟩
  · refine ⟨5,paired,?_,?_⟩
    · exact ((controlled n 1 true) () 6 rfl ⟨rfl,.inl rfl⟩).choose_spec.1
    intro z event key
    have eq := five key
    subst z
    refine ⟨?_,fun _ => ⟨event.2.2,.inr rfl⟩⟩
    intro a _ req rule _
    refine ⟨req,rule,fun u hit => ?_⟩
    by_cases same : u = 5
    · exact .inl same
    exact .inr ⟨same,hit⟩

theorem react (n b) : Responsive d (day 0) account (panel b) archive ink excludes 1 n (topic b) :=
  ⟨clear _ _,need b,power _ _,power _ _,route _ _,_,controlled 0 n b,controlled n 0 b⟩

theorem connection {n e : Nat} (test : (n = 2 ∧ e = 4) ∨ (n = 5 ∧ e = 8)) :
    relay d account archive ink n e 3 := by
  refine ⟨3,rfl,?_⟩
  intro z _ key req rule body used
  have eq := five key
  subst z
  change Rule 5 _ at rule
  cases rule with
  | other => exact absurd (show 1 = 0 from body) (by decide)
  | paired =>
    have yes : n = 1 := (used 3 (.inr rfl)).1
    omega
  | repeatCue =>
    have yes : n = 1 ∨ n = 2 ∨ n = 3 := (used 4 (.inr rfl)).1
    exact .inr (by omega)
  | transfer =>
    have yes : n = 5 ∨ n = 6 := (used 8 (.inr rfl)).1
    exact .inr (by omega)

/-- The ordinary cue 2 acts again, its former companion 3 is
absent, and the learned activity of 4 restores the pattern 5. -/
theorem ordinary (b) :
    Incidental d account (panel b) ink excludes 0 4 3 1 2 2 4 (topic b) :=
  (p15 d ground reg (mem 2 (by decide)) ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩
    (link 2 (.inl rfl)) (react 2 b) (learned b) (first b)
    (fun _ key => ⟨key,.inl ⟨rfl,.inl rfl⟩⟩) (clear _ _) (connection (.inl ⟨rfl,rfl⟩))
    (show 2 ≠ 1 by decide)).2.2

/-- The unpaired source 9 now produces 8 instead of 4. -/
theorem similar (b) :
    Incidental d account (panel b) ink excludes 0 4 6 1 5 9 8 (topic b) :=
  (p15 d ground reg (mem 5 (by decide)) ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩
    (link 5 (.inr rfl)) (react 5 b) (learned b) (second b)
    (fun _ key => ⟨key,.inl ⟨rfl,.inr rfl⟩⟩) (clear _ _) (connection (.inr ⟨rfl,rfl⟩))
    (show 5 ≠ 1 by decide)).2.2

theorem gainsAndLosses :
    moreWays (thinking (day 0) account (panel true)) (thinking (day 2) account (panel true)) ∧
    moreWays (thinking (day 2) account (panel false)) (thinking (day 0) account (panel false)) :=
  ⟨oneQuestion d (ordinary true) (fun _ h => h),oneQuestion d (ordinary false) (fun _ h => h)⟩

def both (e : Nat) := e = 6 ∨ e = 7

private theorem oneSlot {p : Nat → Prop} {a : Nat}
    (present : p a) (only : ∀ z, p z → z = a) : Capacity p 1 := by
  refine ⟨⟨fun _ => a,fun _ => present,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩
  rintro k ⟨family,ok,inj⟩
  apply Nat.le_of_not_lt
  intro many
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,many⟩
  have diff : i ≠ j := fun eq => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val eq)
  exact diff (inj ((only _ (ok i)).trans (only _ (ok j)).symm))

/-- Both local changes are real. The number of thoughts on the
combined panel is unchanged. No net joy or pain follows on it. -/
theorem offset :
    Capacity (thinking (day 0) account both) 1 ∧
    Capacity (thinking (day 2) account both) 1 := by
  have up : new (thinking (day 0) account (panel true)) (thinking (day 2) account (panel true)) 16 :=
    (ordinary true).change.2.2
  have down : new (thinking (day 2) account (panel false)) (thinking (day 0) account (panel false)) 17 :=
    (ordinary false).change.2.2
  constructor
  · refine oneSlot (a := 17) ⟨⟨7,.inr rfl,rfl⟩,down.1.2⟩ ?_
    rintro _ ⟨⟨_,rfl|rfl,rfl⟩,hit⟩
    · exact (up.2 ⟨⟨6,rfl,rfl⟩,hit⟩).elim
    · rfl
  · refine oneSlot (a := 16) ⟨⟨6,.inl rfl,rfl⟩,up.1.2⟩ ?_
    rintro _ ⟨⟨_,rfl|rfl,rfl⟩,hit⟩
    · rfl
    · exact (down.2 ⟨⟨7,rfl,rfl⟩,hit⟩).elim

/-- Test an intact archive against an uncoupled body. The lookup
succeeds, and the ordinary cause produces the same cue, but the
companion pattern and both associated changes are missing. -/
theorem uncoupled (b) :
    Memory d account archive ink 1 3 ∧ archive.imaged 3 2 3 ∧
    Image d account ink excludes 1 3 2 ∧
    ¬ coupled d 1 archive ink 3 2 ∧ ¬ Image d account ink excludes 1 3 3 ∧
    ¬ Felt d (day 0) account (panel b) ink excludes 1 3 (topic b) := by
  have store := mem 3 (by decide)
  have trigger : Image d account ink excludes 1 3 2 :=
    byContact d ground reg store ⟨rfl,.inl rfl⟩ (first b).alone
      (fun _ key => ⟨key,.inl ⟨rfl,.inl rfl⟩⟩) (clear _ _)
  have missing : ¬ Image d account ink excludes 1 3 3 := by
    intro yes
    obtain ⟨z,ev,mark⟩ := RecalledAffect.carrier d ground reg store ⟨rfl,.inr rfl⟩ yes (k := 3) rfl
    have eq := five mark
    subst z
    exact (off 3 (by decide)) ev.event.2.2
  exact ⟨store,replay archive store.past ⟨rfl,.inl rfl⟩ store.cut store.keep _ ⟨rfl,.inr rfl⟩,
    trigger,fun link => missing (companion d ground reg store ⟨rfl,.inl rfl⟩
      ⟨rfl,.inr rfl⟩ link (clear _ _) trigger),missing,fun yes => missing yes.1⟩

/-- Even here a universal quantifier over this frame would be
false. The ever-present source 0 cannot be removed. -/
theorem permanent (b base bare solo t n e) :
    ¬ Incidental d account (panel b) ink excludes base bare solo t n 0 e (topic b) :=
  noRemoval d (fun _ => trivial)

end Ethica.Proofs.III.AccidentalAffectTests
