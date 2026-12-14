import Ethica.Proofs.HelpfulImage
import Ethica.Proofs.Witness

namespace Ethica.Proofs.III.HelpfulImageTests

open I II PartII BodilyDispositions Imagery ImaginedAffection PowerVariation HelpfulImage

/-- At encounter 2 produces pattern 3 with body 1. On recall
pattern 4 carries the same marks although 2 is absent. The tested
acts are a baseline response 5 and a further response 6.
Responses 8 and 9 during fatigue are outside this panel.
III.19 tests what happens when we count these exercises too.
The first coordinate lets us remove this body. A pattern can be
instantiated independently, as on a different surface. -/
inductive Scene where
  | base
  | encounter
  | recall
  | idle
  | fatigue
  deriving DecidableEq

abbrev World := Bool × Scene

def pattern (s : Scene) := s = .recall ∨ s = .idle ∨ s = .fatigue

def live (w : World) (x : Nat) :=
  match x % 10 with
  | 1 => w.1 = true
  | 2 | 3 => w.2 = Scene.encounter
  | 4 => pattern w.2
  | 5 => w.1 = true ∧ w.2 ≠ Scene.fatigue
  | 6 => w.1 = true ∧ (w.2 = Scene.encounter ∨ w.2 = Scene.recall)
  | 7 => w.2 = Scene.fatigue
  | 8 | 9 => w.1 = true ∧ w.2 = Scene.fatigue
  | _ => True

def edge (z e : Nat) :=
  z = 0 ∨ ((e = 3 ∨ e = 4) ∧ (z = 1 ∨ z = 2)) ∨
    (e = 5 ∧ z = 1) ∨ (e = 6 ∧ (z = 1 ∨ z = 3 ∨ z = 4)) ∨
    (e = 15 ∧ z = 11) ∨ (e = 16 ∧ (z = 11 ∨ z = 13 ∨ z = 14)) ∨
    (z = 11 ∧ e = 14) ∨ (z = 14 ∧ e = 11) ∨ (z = 1 ∧ e = 7) ∨
    (z = 1 ∧ (e = 8 ∨ e = 9)) ∨ (z = 11 ∧ (e = 18 ∨ e = 19))

def frame : Frame Nat Nat World where
  inside := Witness.frame.inside
  needs e z := edge z e
  cause := edge
  common _ _ := True
  holds := live
  has := Witness.frame.has
  limitedBy _ _ := False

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
  | general (e) : (e ≠ 0 ∧ e ≠ 8 ∧ e ≠ 9 ∧ e ≠ 18 ∧ e ≠ 19) → e ≠ 5 → e ≠ 6 → e ≠ 15 → e ≠ 16 → Rule e (· = 0)
  | touch : Rule 3 (pair 1 2)
  | trace : Rule 4 (· = 1)
  | plain : Rule 5 (· = 1)
  | loss : Rule 7 (· = 1)
  | rest : Rule 8 (· = 1)
  | withdraw : Rule 9 (· = 1)
  | restIdea : Rule 18 (· = 11)
  | withdrawIdea : Rule 19 (· = 11)
  | echo : Rule 15 (· = 11)
  | old : Rule 6 (pair 1 3)
  | fresh : Rule 6 (pair 1 4)
  | oldIdea : Rule 16 (pair 11 13)
  | freshIdea : Rule 16 (pair 11 14)

/-- During idle recall the pattern occurs and can replace 3 in
the rule, but it does not exercise its power toward 6. -/
def acts (w : World) (z e : Nat) :=
  live w z ∧
  if e = 6 then z = 1 ∨ z = 3 ∨ (z = 4 ∧ w.2 = Scene.recall)
  else if e = 16 then z = 11 ∨ z = 13 ∨ (z = 14 ∧ w.2 = Scene.recall)
  else if e = 5 then z = 1 ∧ w.2 ≠ Scene.fatigue
  else if e = 15 then z = 11 ∧ w.2 ≠ Scene.fatigue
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
    by_cases b : e = 5
    · subst e; refine ⟨_,.plain,?_⟩; rintro _ rfl; simpa [live,acts] using yes
    by_cases c : e = 6
    · subst e
      obtain ⟨body,old|fresh⟩ := (show w.1 = true ∧ (w.2 = Scene.encounter ∨ w.2 = Scene.recall) from yes)
      · refine ⟨_,.old,?_⟩; rintro _ (rfl|rfl) <;> simp [acts,live,body,old]
      · refine ⟨_,.fresh,?_⟩; rintro _ (rfl|rfl) <;> simp [acts,live,body,fresh,pattern]
    by_cases d : e = 15
    · subst e; refine ⟨_,.echo,?_⟩; rintro _ rfl; simpa [live,acts] using yes
    by_cases k : e = 16
    · subst e
      obtain ⟨body,old|fresh⟩ := (show w.1 = true ∧ (w.2 = Scene.encounter ∨ w.2 = Scene.recall) from yes)
      · refine ⟨_,.oldIdea,?_⟩; rintro _ (rfl|rfl) <;> simp [acts,live,body,old]
      · refine ⟨_,.freshIdea,?_⟩; rintro _ (rfl|rfl) <;> simp [acts,live,body,fresh,pattern]
    by_cases v : e = 8
    · subst e; exact ⟨_,.rest,by rintro _ rfl; exact ⟨yes.1,yes⟩⟩
    by_cases t : e = 9
    · subst e; exact ⟨_,.withdraw,by rintro _ rfl; exact ⟨yes.1,yes⟩⟩
    by_cases u : e = 18
    · subst e; exact ⟨_,.restIdea,by rintro _ rfl; exact ⟨yes.1,yes⟩⟩
    by_cases g : e = 19
    · subst e; exact ⟨_,.withdrawIdea,by rintro _ rfl; exact ⟨yes.1,yes⟩⟩
    refine ⟨_,.general _ ⟨a,v,t,u,g⟩ b c d k,?_⟩
    rintro _ rfl
    exact ⟨trivial,by simpa only [ite_eq_right c,ite_eq_right k,ite_eq_right b,ite_eq_right d] using yes⟩
  sufficient := by
    intro e req law w use
    change live w e
    cases law with
    | root => trivial
    | general _ _ b c d k => simpa [acts,b,c,d,k] using (use 0 rfl).2
    | touch => exact (use 2 (.inr rfl)).2
    | loss => exact (use 1 rfl).2
    | trace => exact (use 1 rfl).2
    | rest | withdraw => exact (use 1 rfl).2
    | restIdea | withdrawIdea => exact (use 11 rfl).2
    | plain => exact ⟨(use 1 rfl).1,(use 1 rfl).2.2⟩
    | echo => exact ⟨(use 11 rfl).1,(use 11 rfl).2.2⟩
    | old => exact ⟨(use 1 (.inl rfl)).1,.inl (use 3 (.inr rfl)).1⟩
    | oldIdea => exact ⟨(use 11 (.inl rfl)).1,.inl (use 13 (.inr rfl)).1⟩
    | fresh => exact ⟨(use 1 (.inl rfl)).1,.inr (by simpa [acts] using (use 4 (.inr rfl)).2)⟩
    | freshIdea => exact ⟨(use 11 (.inl rfl)).1,.inr (by simpa [acts] using (use 14 (.inr rfl)).2)⟩

theorem only {x : Nat} (s : Substance frame x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 := by
    refine ⟨Or.inl rfl,?_⟩
    intro y h
    simp [frame,edge] at h
    exact h
  refine ⟨?_,fun _ _ h => h,⟨(true,.base),0,trivial,fun _ mode => (mode.2.1
    (only mode.1).symm).elim⟩,⟨account.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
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

def o : Observer ideas World where
  act y := y = 11
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨11,rfl⟩
  now := (true,.base)
  actual := by rintro _ rfl; rfl
  fidelity x := (dated x _).mp
  subject := 1
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+10 = 11 at eq; omega
  absent := ⟨(false,.base),Bool.false_ne_true⟩
  object x := x = 1
  includes := rfl
  view _ w := w

def panel (a : Nat) := a = 5 ∨ a = 6

def stage : Nat → Scene
  | 0 => .base
  | 1 => .encounter
  | 2 => .recall
  | 3 => .idle
  | _ => .fatigue

def d : Trials o Nat where
  date n := (true,stage n)
  actual := by rintro _ _ rfl; rfl
  fidelity _ x := (dated x _).mp
  event n x e := x = 1 ∧ (e = 3 ∨ e = 4 ∨ e = 7 ∨ panel e) ∧ live (true,stage n) e

theorem need : requiresBody account o.subject panel := by
  rintro _ (rfl|rfl) req law
  all_goals change Rule _ req at law; cases law <;> simp [pair,o] at *

theorem laws (n) : Registration (d.during n) account (d.event n) := by
  constructor
  · exact fun _ e _ _ => dated e
  · rintro _ e (rfl : _ = 1) ⟨_,rfl|rfl|rfl|check,yes⟩
    · refine ⟨_,Rule.touch,.inl rfl,?_⟩
      change stage n = .encounter at yes
      rintro _ (rfl|rfl) <;> simp [Trials.during,d,account,acts,live,yes]
    · exact ⟨_,Rule.trace,rfl,by rintro _ rfl; exact ⟨rfl,yes⟩⟩
    · exact ⟨_,Rule.loss,rfl,by rintro _ rfl; exact ⟨rfl,yes⟩⟩
    · exact member need check yes
  · intro x e _ _ z active v same
    have eq : d.date n = v := same
    exact eq ▸ active

theorem event (n) : ∃ e, d.event n 1 e := by
  by_cases u : stage n = .fatigue
  · exact ⟨4,rfl,.inr (.inl rfl),.inr (.inr u)⟩
  exact ⟨5,rfl,.inr (.inr (.inr (.inl rfl))),rfl,u⟩

theorem reg : d.Registered account 1 := by
  obtain ⟨e,hit⟩ := event 0
  exact ⟨laws,⟨0,e,hit,II.p12 _ ground (laws 0) 1 rfl e hit⟩,fun no => (no rfl).elim⟩

abbrev day (n) := atTime d n

theorem power (n) : TrialsOfPower (day n) account panel := by
  obtain ⟨e,hit⟩ := event n
  refine ⟨⟨fun _ => laws n,⟨(),e,hit,d.represented ground reg _ _ hit⟩,
    fun no => (no rfl).elim⟩,?_,?_⟩
  · rintro a ⟨check,s,act⟩
    exact ⟨s,rfl,.inr (.inr (.inr check)),occurs act⟩
  · rintro s _ (rfl|rfl) _
    all_goals
      refine ⟨(false,stage n),Bool.false_ne_true,?_⟩
      intro z ne
      simp [ideas,o,account,day,atTime,d,acts] at ne ⊢
      grind [live]

theorem finiteStock (n) : bounded d 1 n := by
  refine ⟨[0,1,2,3,4],?_⟩
  rintro _ ⟨_,cases,_⟩ u yes
  simp only [IdeaOrder,ideas.faithful] at yes
  change edge u _ at yes
  unfold edge at yes
  simp
  unfold panel at cases
  omega

theorem small (n) : DetectsOmissions d 1 n :=
  detectsOfBounded d (Witness.labelTests rfl) (finiteStock n)

theorem analysis (n) : FiniteAnalysis frame (d.event n 1) :=
  (show CausalReading frame from fun _ _ edge => .edge edge).onTargets _

theorem hit : contact d.event account d.date 1 1 2 3 := by
  refine ⟨⟨rfl,.inl rfl,rfl⟩,by decide,_,Rule.touch,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl) <;> exact ⟨rfl,rfl⟩

def excludes (_ _ : Nat) := False

theorem image (n) (later : 2 ≤ n) :
    presents d 1 (signature ideas) excludes 1 3 n 2 := by
  have now : pattern (stage n) := by
    match n with
    | 0 | 1 => omega
    | 2 => exact .inl rfl
    | 3 => exact .inr (.inl rfl)
    | _+4 => exact .inr (.inr rfl)
  have clear : ¬ veto d 1 excludes n 2 := by rintro ⟨_,_,bad⟩; exact bad
  apply (presentationIff d ground reg hit (by omega : 1 ≤ n) clear (small _)).mpr
  intro u old
  refine ⟨4,⟨rfl,.inr (.inl rfl),now⟩,?_⟩
  simp only [IdeaOrder,ideas.faithful] at old ⊢
  simpa [frame,edge] using old

theorem actionIff (n a) :
    bodily (day n) account panel a ↔ panel a ∧ live (true,stage n) a := by
  constructor
  · rintro ⟨check,_,hit⟩
    exact ⟨check,occurs hit⟩
  · rintro ⟨check,here⟩
    exact ⟨check,(),member need check here⟩

theorem original : moreWays (bodily (day 0) account panel) (bodily (day 1) account panel) := by
  refine ⟨2,⟨fun j => j.val+5,?_,fun _ _ eq => Fin.ext (Nat.add_right_cancel eq)⟩,?_⟩
  · intro j
    apply (actionIff _ _).mpr
    rcases (show j.val+5 = 5 ∨ j.val+5 = 6 by omega) with eq | eq <;>
      simp [eq,panel,live,stage]
  · rintro ⟨a,yes,inj⟩
    have only (j) : a j = 5 := by
      obtain ⟨eq|eq,on⟩ := (actionIff _ _).mp (yes j)
      · exact eq
      · simp [eq,live,stage] at on
    exact (by decide : (0 : Fin 2) ≠ 1) (inj ((only 0).trans (only 1).symm))

theorem good : Benefit d (day 0) account panel 1 2 3 := by
  refine ⟨hit,original,?_⟩
  rintro a (rfl|rfl) _
  all_goals
    refine ⟨(),?_⟩
    intro z ne
    change acts (true,.encounter) z _ → acts (true,.base) z _
    simp [acts]
    grind [live]

theorem source :
    Path frame.cause 2 6 ∧ ∃ s, decisive account (d.date 1) ((day 0).date s) 3 6 := by
  apply initially d need good
  simp [new,actionIff,day,panel,live,stage]

theorem carrierOnly (n) (later : 2 ≤ n) (z) (ev : d.event n 1 z)
    (origin : IncludesNature frame z 2) : z = 4 := by
  have req : edge 2 z := origin.1
  have eq : z = 3 ∨ z = 4 := by unfold edge at req; omega
  rcases eq with rfl|yes
  · have bad : stage n = .encounter := ev.2.2
    match n with
    | 0 | 1 => omega
    | 2 | 3 | _+4 => cases bad
  · exact yes

theorem replaceable : accepts account panel 3 4 := by
  rintro _ (rfl|rfl) req rule uses
  all_goals
    change Rule _ req at rule
    cases rule <;> simp [pair] at uses
    all_goals try contradiction
  refine ⟨_,Rule.fresh,?_⟩
  rintro _ (rfl|rfl)
  · exact .inr ⟨by decide,.inl rfl⟩
  · exact .inl rfl

theorem together (n) (ok : n = 2 ∨ n = 3) :
    ∀ a, panel a → apart account (d.date 1) (d.date n) 3 a := by
  rintro a (rfl|rfl) z ne
  all_goals
    rcases ok with rfl|rfl <;>
      simp [account,d,stage,acts] <;> grind [live]

theorem useAgain : Replay d account panel 2 3 1 2 := by
  refine ⟨together _ (.inl rfl),?_,?_⟩
  · intro z ev origin
    rw [carrierOnly 2 (by decide) z ev origin]
    exact replaceable
  · intro z ev origin
    rw [carrierOnly 2 (by decide) z ev origin]
    rintro _ (rfl|rfl) <;> simp [account,d,stage,acts,live,pattern]

theorem isolated (n) (later : 2 ≤ n) :
    control (day 0) (day n) account panel 4 := by
  intro t a check _
  have limit : stage n ≠ .encounter := by
    match n with
    | 0 | 1 => omega
    | 2 | 3 | _+4 => simp [stage]
  refine ⟨(),?_,?_⟩
  all_goals
    intro z ne
    rcases check with rfl|rfl <;>
      simp [day,atTime,d,ideas,account,acts,show stage 0 = .base from rfl] at ne ⊢ <;>
      grind [live]

theorem positive : Gain d (day 0) account panel 2 2 :=
  increase d ground reg (image _ (by decide)) (small _) (analysis _) need good useAgain
    (power _) (power _) (by
      intro z ev origin
      rw [carrierOnly 2 (by decide) z ev origin]
      exact isolated _ (by decide))

/-- The original and recalled gains here really involve the very
same ability 6. The external thing 2 and the old pattern 3 have
both disappeared. Pattern 4 and its idea 14 take over. -/
theorem specific :
    ¬ frame.holds (d.date 2) 2 ∧ ¬ frame.holds (d.date 2) 3 ∧
    new (thinking (day 0) account panel) (thinking (day 2) account panel) 16 ∧
    decisive account (d.date 2) (d.date 0) 4 6 ∧ decisive account (d.date 2) (d.date 0) 14 16 := by
  have play : Replay d account (· = 6) 2 3 1 2 := by
    refine ⟨?_,?_,?_⟩
    · exact fun _ eq => useAgain.partners _ (.inr eq)
    · exact fun z ev dep _ eq => useAgain.substitute z ev dep _ (.inr eq)
    · exact fun z ev dep _ eq => useAgain.ready z ev dep _ (.inr eq)
  have old : new (bodily (day 0) account panel) (bodily (day 1) account panel) 6 := by
    simp [new,actionIff,panel,live,stage]
  obtain ⟨_,now,z,act,dep,_,_,changed⟩ := assistance d ground reg (image 2 (by decide))
    (small _) (analysis _) need hit old (good.other 6 (.inr rfl) ⟨rfl,.inl rfl⟩)
      play (power _) (power _) (by
        intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated _ (by decide))
  have eq := carrierOnly 2 (by decide) z act.event dep
  subst z
  exact ⟨by simp [frame,d,stage,live],by simp [frame,d,stage,live],now,changed⟩

theorem sameBody : bodily (day 0) account panel = bodily (day 3) account panel := by
  funext a
  apply propext
  rw [actionIff,actionIff]
  by_cases p : panel a
  · rcases p with rfl|rfl <;> simp [live,stage]
  · simp [p]

theorem sameMind : thinking (day 0) account panel = thinking (day 3) account panel := by
  funext y
  exact propext ((correspondence ground need (power 0) y).trans
    (sameBody ▸ (correspondence ground need (power 3) y).symm))

/-- The representation survives, the same substitution in the
rules is permitted and all other partners still act. It is just
the exercise from the new pattern that fails. -/
theorem neutral :
    Benefit d (day 0) account panel 1 2 3 ∧
    presents d 1 (signature ideas) excludes 1 3 3 2 ∧
    control (day 0) (day 3) account panel 4 ∧
    accepts account panel 3 4 ∧
    (∀ a, panel a → apart account (d.date 1) (d.date 3) 3 a) ∧
    d.event 3 1 4 ∧ IncludesNature frame 4 2 ∧
    account.exerts (d.date 1) 3 6 ∧ ¬ account.exerts (d.date 3) 4 6 ∧
    ¬ Replay d account panel 2 3 1 3 ∧
    bodily (day 0) account panel = bodily (day 3) account panel ∧
    thinking (day 0) account panel = thinking (day 3) account panel ∧
    ¬ Gain d (day 0) account panel 3 2 := by
  have ev : d.event 3 1 4 := ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
  have dep := natureOfCause ground.cognition (show frame.cause 2 4 from
    .inr (.inl ⟨.inr rfl,.inr rfl⟩))
  have old : account.exerts (d.date 1) 3 6 := ⟨rfl,.inr (.inl rfl)⟩
  have off : ¬ account.exerts (d.date 3) 4 6 := by simp [account,d,stage,acts]
  refine ⟨good,image _ (by decide),isolated _ (by decide),replaceable,together _ (.inr rfl),
    ev,dep,old,off,fun replay => off (replay.ready 4 ev dep 6 (.inr rfl) old),
    sameBody,sameMind,?_⟩
  rintro ⟨⟨k,yes,no⟩,_⟩
  exact no (sameMind.symm ▸ yes)

/-- III.Post.1. From a single baseline this body can gain power,
keep exactly the same powers, or lose power. At fatigue the very
same image remains as at helpful recall, despite strict loss. -/
theorem variety :
    moreWays (bodily (day 0) account panel) (bodily (day 2) account panel) ∧
    bodily (day 0) account panel = bodily (day 3) account panel ∧
    moreWays (bodily (day 4) account panel) (bodily (day 0) account panel) ∧
    presents d 1 (signature ideas) excludes 1 3 4 2 ∧
    moreWays (thinking (day 4) account panel) (thinking (day 0) account panel) := by
  have loss : moreWays (bodily (day 4) account panel) (bodily (day 0) account panel) := by
    refine ⟨1,⟨fun _ => 5,fun _ => (actionIff 0 5).mpr
      ⟨.inl rfl,rfl,by decide⟩,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩
    rintro ⟨a,ok,_⟩
    obtain ⟨eq|eq,yes⟩ := (actionIff _ _).mp (ok 0) <;> simp [eq,live,stage] at yes
  have gain := positive.1
  exact ⟨by simpa only [day,moreWays,thresholds ground need (power 0),
      thresholds ground need (power 2)] using gain,
    sameBody,loss,image _ (by decide),by
      simpa only [moreWays,thresholds ground need (power 0),
        thresholds ground need (power 4)] using loss⟩

end Ethica.Proofs.III.HelpfulImageTests
