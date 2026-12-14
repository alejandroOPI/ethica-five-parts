import Ethica.Proofs.ActualEssence
import Ethica.Proofs.SustainingTests

namespace Ethica.Proofs.III.ActualEssenceTests

open I II PartII PartIII ActualEssence ExternalDestructionTests SustainingTests
open DurationKnowledgeTests ExternalDurationTests

/-- Only 4 receives a standing contribution from 3. A causal
edge to another mode is not automatically such a contribution. -/
theorem destination {y : Nat} (edge : Link assisted 3 y) : y = 4 := by
  rcases edge.2.2.1 with ⟨ne,eq⟩|second
  · change 3 = (if y ≤ 2 then 3-y else y+1) at eq
    split at eq <;> omega
  · exact second.2

theorem feedback : feeds assisted 3 4 := by
  obtain ⟨z,link,path⟩ := active.1
  exact destination link ▸ (show feeds assisted 3 z from ⟨link,path⟩)

theorem side : frame.cause 3 2 ∧ ¬ feeds assisted 3 2 :=
  ⟨.inr ⟨by decide,.inl rfl⟩,fun path => (by decide : (2 : Nat) ≠ 4) (destination path.1)⟩

open Classical in
/-- The test at zero registers the current contribution to 4.
Tests at later dates depend on what the supplier 4 does at those
dates. If supply fails by date one, mode 2 receives a side effect.
The switch controls which other answers can return through 4. -/
noncomputable def send (showMore : Bool) (x k : Nat) (answer : Prop) : Option Nat :=
  if x ≠ 3 then none
  else if k = 1 ∧ ¬ answer then some 2
  else if k = 0 ∨ showMore = true then some 4 else none

theorem registers (b) (y) (edge : Link assisted 3 y) :
    ∃ k, ∀ v, send b 3 k v = some y := by
  rw [destination edge]
  exact ⟨0,fun v => by simp [send]⟩

/-- Even side effects have real bearers at the date of the
exercise, and both kinds of output obey the causal graph. -/
theorem directed (b : Bool) (x k y n : Nat) (w : W) (a : Schedule)
    (here : assisted.present x w n) (act : history.acts w x a)
    (hit : send b x k (mechanism.test a k) = some y) :
    frame.cause x y ∧ assisted.present y w n := by
  rw [(actIff w x a).mp act] at hit
  unfold send at hit
  split at hit
  · contradiction
  rename_i eq
  have x3 := Classical.byContradiction eq
  subst x
  split at hit
  · rename_i off
    cases hit
    obtain ⟨on,_⟩ := here.resolve_left (by decide)
    have no : ¬ clock.present 3 w 1 := off.1 ▸ off.2
    have zero : w.2 = 0 := Classical.byContradiction fun pos => no (.inr ⟨on,by omega⟩)
    exact ⟨side.1,.inr ⟨on,zero⟩⟩
  · split at hit
    · cases hit
      exact ⟨feedback.1.2.2.2,schedule.transmits _ _ feedback.1.2.2.1 w n here⟩
    · contradiction

abbrev first := clock.present 3 start
abbrev longer := clock.present 3 (true,1)

theorem actual (w : W) : history.acts w 3 (clock.present 3 w) :=
  (actIff w _ _).mpr rfl

theorem distinct : longer ≠ first := by
  intro eq
  have live : longer 1 := .inr ⟨rfl,Nat.le_refl _⟩
  exact later.2 (Eq.mp (congrFun eq 1) live)

/-- III.6 is in force and active resistance fails. I.36 detects
a positive feedback contribution. On either reading there is also
a directed output beyond the returning profile. -/
theorem additional (b : Bool) :
    ¬ ActiveStriving world ∧
    (∃ y k v, striving assisted history mechanism (send b) 3 start y k v ∧
      DifferentOutput (ActualEssence.probe assisted history mechanism (send b) start) 3 y ∧
      frame.cause 3 y ∧ frame.needs y 3 ∧ assisted.present y start 0) ∧
    marks mechanism (send b) (fun _ => True) 3 first ≠
      striving assisted history mechanism (send b) 3 start := by
  obtain ⟨live,a,act,_,_,all,_⟩ := III.p7 ground operation schedule
    together.1 (together.2.withdrawal together.1 (.inl rfl)) (send b) (fun y via => registers b y via.1)
    (w := start) (n := 0) present
  have eq : a = first := (actIff _ _ _).mp act
  subst a
  refine ⟨active.2.1,live,fun same => side.2 (all.mp same 1 2 ?_)⟩
  simp [send,mechanism,first,clock]

/-- At fixed nature for both 3 and 4, the complete activity can
change. The first input from 4 on which the acts diverge explicitly
witnesses failure of the same-input comparison. -/
theorem sameNature :
    profile 3 start = profile 3 (true,1) ∧ profile 4 start = profile 4 (true,1) ∧
    history.acts start 3 first ∧ history.acts (true,1) 3 longer ∧ longer ≠ first ∧
    ¬ SameInputs history mechanism start (true,1) 3 := by
  refine ⟨rfl,rfl,actual _,actual _,distinct,?_⟩
  intro same
  have existsAct : Readout history mechanism (true,1) 4 1 True :=
    ⟨_,(actIff _ _ _).mpr rfl,eq_true (show clock.present 4 (true,1) 1 from
      .inr ⟨rfl,Nat.le_refl _⟩)⟩
  obtain ⟨a,act,val⟩ := (same 1 4 1 ⟨by decide,rfl,rfl⟩ True).mpr existsAct
  rw [(actIff _ _ _).mp act] at val
  simp [mechanism,clock] at val

theorem criterion (flag : Bool) :
    (∀ a, ActualEssence.realized assisted history 3 0 a →
      (marks mechanism (send flag) (feeds assisted 3) 3 a =
        striving assisted history mechanism (send flag) 3 start ↔ a = first)) ↔
      separates assisted history mechanism (send flag) 3 0 first := by
  obtain ⟨_,a,act,_,_,_,iff,_⟩ := III.p7 ground operation schedule
    together.1 (together.2.withdrawal together.1 (.inl rfl)) (send flag) (fun y via => registers flag y via.1)
    (w := start) (n := 0) present
  have eq : a = first := (actIff _ _ _).mp act
  exact eq ▸ iff

/-- Every other live schedule extends at least through date one.
It therefore gives an additional answer at the returning channel.
Identification of the full exercise is possible although one of
its own outputs contributes nothing to the return. -/
theorem identified :
    marks mechanism (send true) (fun _ => True) 3 first ≠
      striving assisted history mechanism (send true) 3 start ∧
    (∀ a, ActualEssence.realized assisted history 3 0 a →
      (marks mechanism (send true) (feeds assisted 3) 3 a =
        striving assisted history mechanism (send true) 3 start ↔ a = first)) := by
  refine ⟨(additional true).2.2,(criterion true).mpr ?_⟩
  rintro a ⟨⟨b,n⟩,on,act⟩ other
  obtain ⟨yes,_⟩ := on.resolve_left (by decide)
  change b = true at yes
  subst b
  rw [(actIff _ _ _).mp act] at other ⊢
  have pos : n ≠ 0 := fun eq => other (by rw [eq])
  have value : mechanism.test (clock.present 3 (true,n)) 1 :=
    .inr ⟨rfl,show 1 ≤ n by omega⟩
  exact ⟨1,fun eq => later.2 (Eq.mpr eq value),.inr ⟨4,feedback,by simp [send,value]⟩⟩

/-- Suppressing just the additional returning answers leaves
the two different schedules indistinguishable by persistence.
The side effect remains a genuine causal discriminator. -/
theorem hidden :
    ActualEssence.realized assisted history 3 0 longer ∧ longer ≠ first ∧
    marks mechanism (send false) (fun _ => True) 3 longer ≠
      marks mechanism (send false) (fun _ => True) 3 first ∧
    marks mechanism (send false) (feeds assisted 3) 3 longer =
      striving assisted history mechanism (send false) 3 start ∧
    ¬ separates assisted history mechanism (send false) 3 0 first := by
  have live : ActualEssence.realized assisted history 3 0 longer :=
    ⟨(true,1),.inr ⟨rfl,Nat.zero_le _⟩,actual _⟩
  have different : marks mechanism (send false) (fun _ => True) 3 longer ≠
      marks mechanism (send false) (fun _ => True) 3 first := by
    intro eq
    have hit : marks mechanism (send false) (fun _ => True) 3 first 2 1 False := by
      simp [marks,send,mechanism,first,clock]
    rw [← eq] at hit
    exact Eq.mp hit.2.2 (.inr ⟨rfl,Nat.le_refl _⟩)
  have same : marks mechanism (send false) (feeds assisted 3) 3 longer =
      striving assisted history mechanism (send false) 3 start := by
    rw [measured (actual start) (fun _ h => (actIff _ _ _).mp h)]
    funext y k v
    by_cases path : feeds assisted 3 y
    · have dest := destination path.1
      subst y
      by_cases zero : k = 0
      · subst k
        simp [marks,mechanism,longer,clock]
      · simp [marks,send,zero]
    · simp [marks,path]
  exact ⟨live,distinct,different,same,fun tests =>
    distinct (((criterion false).mpr tests longer live).mp same)⟩

/-- An independently specified state of the contributor. This
reserve is richer than the fixed nature in the duration test. -/
def reserve (_ : Nat) (w : W) := w.2

theorem on {w : W} (present : assisted.present 3 w 0) : w.1 = true :=
  (present.resolve_left (by decide)).1

theorem budget {w : W} (live : assisted.present 3 w 0) (k : Nat) :
    clock.present 3 w k ↔ k ≤ w.2 := by simp [clock,on live]

open AnswerPaths

/-- A test is decisive if every affirmative answer is sent back.
A negative answer can go elsewhere, as happens at date one. -/
theorem affirmative (k : Nat) :
    decisive (reported assisted (send true) 3) (3,k) := by
  have yes : reported assisted (send true) 3 (3,k) True :=
    ⟨rfl,4,feedback,by simp [send]⟩
  intro a b off silent
  exact propext (iff_of_false (fun h => off ((eq_true h).symm ▸ yes))
    (fun h => silent ((eq_true h).symm ▸ yes)))

theorem fullCoverage : I.Covers mechanism.uses (decisive (reported assisted (send true) 3)) 3 :=
  fun c start _ => ⟨0,by rw [show c 0 = (3,(c 0).2) from Prod.ext start rfl]; exact affirmative _⟩

theorem allLaws : recovers powers assisted mechanism.uses (send true) 3 0 := by
  obtain ⟨_,_,_,_,_,_,_,exactTest⟩ := III.p7 ground operation schedule
    together.1 (together.2.withdrawal together.1 (.inl rfl)) (send true)
    (fun y via => registers _ y via.1) (w := start) (n := 0) present
  exact exactTest.mpr (.inl fullCoverage)

theorem reveal (u : W) (_left : assisted.present 3 u 0) (a : Schedule)
    (act : history.acts u 3 a) : separates assisted history mechanism (send true) 3 0 a :=
  separatesOfCover ground operation fullCoverage act

/-- The returning responses recover exactly the available reserve
on the date-zero domain, despite the additional side effect. -/
theorem recover :
    ∀ u v, assisted.present 3 u 0 → assisted.present 3 v 0 →
      (striving assisted history mechanism (send true) 3 u =
       striving assisted history mechanism (send true) 3 v ↔ reserve 3 u = reserve 3 v) := by
  have settings (u v : W) (a : assisted.present 3 u 0) (b : assisted.present 3 v 0)
      (eq : reserve 3 u = reserve 3 v) : SameInputs history mechanism u v 3 := by
    have equal : u = v := Prod.ext ((on a).trans (on b).symm) eq
    subst v
    exact fun _ _ _ _ _ => Iff.rfl
  apply (natureIff ground operation settings reveal).mpr
  intro u v left right a first second
  have same := ((actIff _ _ _).mp first).symm.trans ((actIff _ _ _).mp second)
  apply Nat.le_antisymm
  · exact (budget right _).mp (Eq.mp (congrFun same _) ((budget left _).mpr (Nat.le_refl _)))
  · exact (budget left _).mp (Eq.mpr (congrFun same _) ((budget right _).mpr (Nat.le_refl _)))

/-- Keep the same bodies, lifetimes, destinations and two possible
answers. A short report answers every question by saying whether
the supply reaches date one. Both laws below realize this report. -/
def brief (w : W) (x : Nat) : Schedule := fun _ => clock.present x w 1

def shortHistory : History frame W Schedule :=
  { history with acts := fun w x a => a = brief w x }

def input (relay : Bool) (x k : Nat) :=
  if relay then (if x = 4 then 3 else x+1,0) else (x+1,k)

def rule (relay : Bool) : Mechanism frame Schedule Nat Prop where
  test a k := a k
  enabled _ _ := True
  uses i j := j.1 ≠ 0 ∧ i.1 = (input relay j.1 j.2).1 ∧ i.2 = (input relay j.1 j.2).2
  causal := by
    rintro ⟨y,j⟩ ⟨x,k⟩ ⟨ne,eq,_⟩
    change y = (input relay x k).1 at eq
    subst y
    refine .inr ⟨ne,?_⟩
    cases relay <;> simp [input] <;> split <;> omega
  answer _ x k u := x = 0 ∨ u (input relay x k).1 (input relay x k).2 True
  localAnswer := by
    intro _ x k u v agree
    apply propext
    by_cases zero : x = 0
    · simp [zero]
    · exact or_congr Iff.rfl (agree _ _ ⟨zero,rfl,rfl⟩ True)

theorem shortLaw (relay : Bool) : Operation powers shortHistory (rule relay) where
  law := by
    intro w x a
    have fits : I.Fits shortHistory (rule relay) w x (brief w x) := by
      intro k
      change clock.present x w 1 = (x = 0 ∨ ∃ b : Schedule,
        b = brief w (input relay x k).1 ∧ b (input relay x k).2 = True)
      cases relay <;> simp [brief,clock,input] <;> split <;> simp_all
    change a = brief w x ↔ _
    exact ⟨fun eq => ⟨trivial,eq.symm ▸ fits⟩,
      fun ok => funext fun k => (ok.2 k).trans (fits k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => (rule relay).answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

theorem ambiguous : ¬ decisive (reported assisted (send false) 3) (3,1) := by
  intro yes
  have eq : True = False := yes True False (by simp [reported,send]) (by
    rintro ⟨_,y,path,hit⟩
    rw [destination path.1] at hit
    simp [send] at hit)
  exact eq.mp trivial

/-- The question at one is ambiguous. Trace its inputs through 4
and back to 3 at zero. The result holds for every permitted law,
and the short report witnesses two distinct acts at live histories. -/
theorem indirect :
    ¬ decisive (reported assisted (send false) 3) (3,1) ∧
    recovers powers assisted (rule true).uses (send false) 3 0 ∧
    ActualEssence.realized assisted shortHistory 3 0 (brief start 3) ∧
    ActualEssence.realized assisted shortHistory 3 0 (brief (true,1) 3) ∧
    brief start 3 ≠ brief (true,1) 3 := by
  have cover : I.Covers (rule true).uses (decisive (reported assisted (send false) 3)) 3 := by
    intro c first steps
    have edge (n) : c (n+1) = input true (c n).1 (c n).2 :=
      Prod.ext (steps n).2.1 (steps n).2.2
    have four : c 1 = (4,0) := by rw [edge 0,first]; rfl
    have back : c 2 = (3,0) := by rw [edge 1,four]; rfl
    refine ⟨2,?_⟩
    rw [back]
    exact fun a _ no _ => (no ⟨rfl,4,feedback,by simp [send]⟩).elim
  obtain ⟨_,_,_,_,_,_,_,test⟩ := III.p7 ground (shortLaw true) schedule
    together.1 (together.2.withdrawal together.1 (.inl rfl)) (send false)
    (fun y via => registers _ y via.1) (w := start) (n := 0) present
  refine ⟨ambiguous,test.mpr (.inl cover),⟨start,present,rfl⟩,
    ⟨(true,1),.inr ⟨rfl,Nat.zero_le _⟩,rfl⟩,?_⟩
  intro eq
  exact later.2 (Eq.mpr (congrFun eq 0) (.inr ⟨rfl,Nat.le_refl _⟩))

/-- Even the same local rule admits both the full calendar and a
family of short reports. The latter permits recovery from a single
returning answer. Thus the structural criterion need not hold for
recovery on a particular family of histories. -/
theorem fixedLaw :
    Operation powers shortHistory mechanism ∧
    ¬ recovers powers assisted mechanism.uses (send false) 3 0 ∧
    (∀ u v a b, shortHistory.acts u 3 a → shortHistory.acts v 3 b →
      marks mechanism (send false) (feeds assisted 3) 3 a =
      marks mechanism (send false) (feeds assisted 3) 3 b → a = b) := by
  refine ⟨shortLaw false,fun all => hidden.2.1
    ((all history mechanism rfl operation start present first (actual _) longer
      hidden.1).mp hidden.2.2.2.1),?_⟩
  rintro u v _ _ rfl rfl same
  have hit : marks mechanism (send false) (feeds assisted 3) 3 (brief u 3) 4 0
      (brief u 3 0) := ⟨feedback,by simp [send],rfl⟩
  rw [same] at hit
  exact funext fun _ => hit.2.2.symm

end Ethica.Proofs.III.ActualEssenceTests
