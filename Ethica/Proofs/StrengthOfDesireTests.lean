import Ethica.Proofs.StrengthOfDesire
import Ethica.Proofs.SupportForImagesTests
import Ethica.Proofs.ReturnedJoyTests
import Ethica.Proofs.GiftTests

namespace Ethica.Proofs.III.StrengthOfDesireTests

open I II PartII AwareEffort ActualEssence PowerVariation HelpfulImage RecalledAffect
open StrengthOfDesire StrengthOfDesire.Circuit HelpfulImageTests
open SupportForImagesTests (name quiet group other powers display partner minimal)

/-- Extend the joint episode to fatigue. The pattern and the
observer still interact despite the loss of both exercises. -/
def scope : Scope frame Nat :=
  { SupportForImagesTests.scope with
    present z v _ := group z ∧ v.1 = true ∧ pattern v.2 }

def send : Output Nat Bool Prop := fun z _ _ => some (other z)

theorem laws : Laws scope name quiet send 11 group where
  dates := ⟨fun _ _ _ _ no => no.elim,fun _ _ edge _ _ here => ⟨edge.1,here.2⟩⟩
  live := fun _ _ z _ here =>
    .inr ⟨_,(partner here.1).2.2,(partner here.1).1,here.2⟩
  attack := ⟨fun _ _ no => no.elim⟩
  supply := fun _ yes => ⟨_,(partner yes).1,(partner yes).2.2⟩
  needed := minimal _ (.inl rfl)
  own := .inl rfl
  register := by
    intro y link
    have eq : 11 = other y := link.2.2.1.2
    exact ⟨false,fun _ => congrArg some ((congrArg other eq).trans (partner link.2.2.1.1).2.1)⟩
  mode := ⟨fun sub => (by decide : (11 : Nat) ≠ 0) (only sub),
    fun all => Bool.false_ne_true (all (false,.base) 0).2.1⟩
  step := fun _ _ _ _ _ u _ _ _ _ now _ => ⟨u,rfl,rfl,now,now⟩
  earlier := fun _ _ _ _ here => here

abbrev Act := Bool → Prop
def answer (v : World) (x : Nat) (k : Bool) :=
  group x ∧ v.1 = true ∧ (if k then v.2 = Scene.recall else v.2 ≠ Scene.fatigue)

def history : History frame World Act where
  initial := d.date 0
  source _ := 0
  divine _ := by
    obtain ⟨g,rooted⟩ := I.root ground
    exact only rooted.1.1.1 ▸ rooted.1.1
  present _ _ := True
  acts v x a := a = answer v x
  event x _ := x
  precedes v := EventOrder frame (fun x _ => x) (fun x a => a = answer v x)

def rule : Mechanism frame Act Bool Prop where
  test a k := a k
  enabled _ _ := True
  uses u v := group v.1 ∧ u.1 = other v.1 ∧ u.2 = v.2
  causal _ _ link := link.2.1.symm ▸ (partner link.1).2.2.2.2.2
  answer _ x k states := group x ∧ states (other x) k True
  localAnswer _ _ k _ _ same := propext (and_congr_right fun mem => same _ k ⟨mem,rfl,rfl⟩ _)

theorem op : Operation powers history rule where
  law := by
    intro v x a
    have fixed (k) : answer v x k = rule.answer (history.source v) x k (Readout history rule v) := by
      apply propext
      change (group x ∧ (v.1 = true ∧ (if k then v.2 = Scene.recall else v.2 ≠ Scene.fatigue))) ↔ group x ∧ ∃ b, b = answer v (other x) ∧ b k = True
      refine and_congr_right fun yes => ⟨fun on => ⟨_,rfl,eq_true ⟨(partner yes).1,on⟩⟩,?_⟩
      rintro ⟨_,rfl,hit⟩
      exact (of_eq_true hit).2
    exact ⟨fun eq => ⟨trivial,fun k => (congrFun (show a = answer v x from eq) k).trans (fixed k)⟩,
      fun fit => funext fun k => (fit.2 k).trans (fixed k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => rule.answer g x k u,fun _ => rfl⟩
  separate _ _ all := funext all
  manifest _ _ _ := trivial

def circuit : Circuit d account panel where
  K := Bool
  Act := Act
  N := Nat
  q := scope
  t := history
  m := rule
  out := send
  p := powers
  ground := ground
  op := op
  reg := reg
  need := need
  members := group
  nature := name
  world := quiet
  view := display
  dates := HelpfulImageTests.dated 1
  law := laws
  wire e := decide (e = 6)
  source e := if e = 5 then 1 else 4
  partner _ := 14
  via _ _ := ⟨⟨(partner (z:=14) (.inr rfl)).2.2,.edge (partner (z:=11) (.inl rfl)).2.2⟩,
    fun _ => rfl⟩
  reads := by
    rintro _ (rfl|rfl) w a here act
    all_goals
      change a = answer w 11 at act
      subst a
      have yes := here.2.1
      simp [rule,answer,group,yes,account,acts,live,pattern,ideas]
    grind

theorem patternAt (n : Nat) (le : 2 ≤ n) : pattern (stage n) := by
  match n with
  | 0 | 1 => omega
  | 2 => exact .inl rfl
  | 3 => exact .inr (.inl rfl)
  | _ + 4 => exact .inr (.inr rfl)

theorem good (n : Nat) (le : 2 ≤ n) : circuit.Trial n where
  power := power n
  event := event n
  within := by
    intro v same _
    have eq : d.date n = v := (display.same _ _ _).mp same
    subst v
    exact ⟨.inl rfl,rfl,patternAt n le⟩
  readable := by
    intro _ _ v same
    have eq : d.date n = v := (display.same _ _ _).mp same
    subst v
    rfl
  standBy := by
    rintro _ (rfl|rfl)
    · exact ⟨_,Rule.echo,rfl,rfl,fun _ eq ne => (ne eq).elim⟩
    refine ⟨_,Rule.freshIdea,.inl rfl,.inr rfl,?_⟩
    intro v mem ne
    rw [mem.resolve_right ne]
    exact ⟨rfl,.inl rfl⟩
  sole := by
    rintro _ (rfl|rfl) ⟨req,law,own,off,use⟩
    · exact off own
    have no : stage n ≠ .encounter := by
      have ok := patternAt n le
      unfold pattern at ok
      grind
    change Rule 16 req at law
    cases law with
    | general _ _ _ _ _ bad => exact bad rfl
    | oldIdea => exact no (use 13 (.inr rfl)).1
    | freshIdea => exact off (.inr rfl)

theorem cause (base n : Nat) (le : 2 ≤ n) :
    (SoughtRelief.feeling d (day base) account panel n).cause 2 () := by
  have ev : d.event n 1 4 := ⟨rfl,.inr (.inl rfl),patternAt n le⟩
  have src : frame.cause 2 4 := by simp [frame,edge]
  exact ⟨_,d.represented ground reg _ _ ev,4,rfl,ev,natureOfCause ground.cognition src,.edge src⟩

theorem at2 (e) : body d account panel 2 e ↔ e = 5 ∨ e = 6 := by
  rw [body,actionIff]
  exact ⟨And.left,fun hit => ⟨hit,by rcases hit with rfl|rfl <;> simp [live,stage]⟩⟩

theorem at3 (e) : body d account panel 3 e ↔ e = 5 := by
  rw [body,actionIff]
  constructor
  · rintro ⟨rfl|rfl,h⟩
    · rfl
    simp [live,stage] at h
  rintro rfl
  exact ⟨.inl rfl,rfl,by decide⟩

theorem at4 (e) : ¬ body d account panel 4 e := by
  rw [body,actionIff]
  rintro ⟨rfl|rfl,h⟩ <;> simp [live,stage] at h

theorem cap2 : Capacity (body d account panel 2) 2 := ReturnedJoyTests.finishTwo
theorem cap3 : Capacity (body d account panel 3) 1 :=
  CapacityTests.single 5 ((at3 5).mpr rfl) fun e => (at3 e).mp
theorem cap4 : Capacity (body d account panel 4) 0 := CapacityTests.empty at4

theorem mental {n k} (cap : Capacity (body d account panel n) k) :
    Capacity (mind d account panel n) k :=
  ⟨(thresholds ground need (power n) k).mp cap.1,
    fun j hit => cap.2 j ((thresholds ground need (power n) j).mpr hit)⟩

theorem mental2 : Capacity (mind d account panel 2) 2 := mental cap2
theorem mental3 : Capacity (mind d account panel 3) 1 := mental cap3
theorem mental4 : Capacity (mind d account panel 4) 0 := mental cap4

theorem grow43 : extendsPower d account panel true 4 3 := fun e bad => (at4 e bad).elim
theorem grow42 : extendsPower d account panel true 4 2 := fun e bad => (at4 e bad).elim
theorem grow32 : extendsPower d account panel true 3 2 := fun e hit =>
  (at2 e).mpr (.inl ((at3 e).mp hit))

theorem more43 : stronger d account panel true 4 3 :=
  ⟨1,mental3.1,fun hit => (by decide : ¬ 1 ≤ 0) (mental4.2 1 hit)⟩
theorem more42 : stronger d account panel true 4 2 :=
  ⟨2,mental2.1,fun hit => (by decide : ¬ 2 ≤ 0) (mental4.2 2 hit)⟩
theorem more32 : stronger d account panel true 3 2 :=
  ⟨2,mental2.1,fun hit => (by decide : ¬ 2 ≤ 1) (mental3.2 2 hit)⟩

def move (shared k : Bool) := if shared then 7 else if k then 8 else 7

def means (shared : Bool) : circuit.Means where
  move := move shared
  plan :=
    { operations := fun u => u = 7 ∨ u = 8
      key := id
      background := fun _ _ => False
      rule := fun e req => req = (· = move shared (decide (e = 6))) }

theorem useful (shared : Bool) (e : Nat) : circuit.useful (means shared) e := by
  refine ⟨?_,⟨_,rfl,fun _ mem diff => (diff mem).elim⟩,?_⟩
  · change move shared (decide (e = 6)) = 7 ∨ move shared (decide (e = 6)) = 8
    cases shared <;> unfold move <;> grind
  rintro _ rfl _
  rfl

theorem smallRepair (shared : Bool) : Capacity (circuit.wants (means shared) 2 3 false) 1 := by
  have eq : circuit.wants (means shared) 2 3 false = (· = move shared true) := by
    funext u
    apply propext
    rw [circuit.wantsIff _ (good 2 (by decide)) (good 3 (by decide))]
    constructor
    · rintro ⟨e,⟨hit,lost⟩,_,rfl⟩
      have eq := ((at2 e).mp hit).resolve_left (mt (at3 e).mpr lost)
      subst e
      rfl
    rintro rfl
    exact ⟨6,⟨(at2 6).mpr (.inr rfl),mt (at3 6).mp (by decide)⟩,useful shared _,rfl⟩
  rw [eq]
  exact CapacityTests.single _ rfl fun _ eq => eq

theorem smallKeep (shared : Bool) : Capacity (circuit.wants (means shared) 4 3 true) 1 := by
  have eq : circuit.wants (means shared) 4 3 true = (· = move shared false) := by
    funext u
    apply propext
    rw [circuit.wantsIff _ (good 4 (by decide)) (good 3 (by decide))]
    constructor
    · rintro ⟨e,⟨hit,_⟩,_,rfl⟩
      have eq := (at3 e).mp hit
      subst e
      rfl
    rintro rfl
    exact ⟨5,⟨(at3 5).mpr rfl,at4 _⟩,useful shared _,rfl⟩
  rw [eq]
  exact CapacityTests.single _ rfl fun _ eq => eq

/-- With both exercises affected, both orientations of the
change select exactly the same means. -/
theorem both (shared b : Bool) :
    Capacity (circuit.wants (means shared) (if b then 4 else 2) (if b then 2 else 4) b)
      (if shared then 1 else 2) := by
  have eq : circuit.wants (means shared) (if b then 4 else 2) (if b then 2 else 4) b =
      (fun u => u = move shared false ∨ u = move shared true) := by
    funext u
    apply propext
    rw [circuit.wantsIff _ (good _ (by cases b <;> decide)) (good _ (by cases b <;> decide))]
    have change (e) : shift b (body d account panel (if b then 4 else 2))
        (body d account panel (if b then 2 else 4)) e ↔ e = 5 ∨ e = 6 := by
      cases b <;> exact (and_iff_left (at4 e)).trans (at2 e)
    constructor
    · rintro ⟨e,hit,_,rfl⟩
      rcases (change e).mp hit with rfl|rfl
      · exact .inl rfl
      exact .inr rfl
    rintro (rfl|rfl)
    · exact ⟨5,(change 5).mpr (.inl rfl),useful shared _,rfl⟩
    exact ⟨6,(change 6).mpr (.inr rfl),useful shared _,rfl⟩
  rw [eq]
  cases shared
  · exact GiftTests.twoItems (by decide : (7:Nat) ≠ 8)
  exact CapacityTests.single 7 (.inl rfl) fun _ eq => eq.elim id id

theorem loss (shared : Bool) :
    Capacity (circuit.wants (means shared) 2 3 false) 1 ∧
    Capacity (circuit.wants (means shared) 2 4 false) (if shared then 1 else 2) ∧
    (circuit.fresh (means shared) 2 3 4 false ↔ shared = false) := by
  have test := p37 (b := false) circuit (means shared)
    (good 2 (by decide)) (good 3 (by decide)) (good 4 (by decide)) more32 more43
    grow32 grow43 (smallRepair shared) (both shared false)
  exact ⟨smallRepair shared,both shared false,test.2.2.2.1.symm.trans (by cases shared <;> decide)⟩

theorem gain (shared : Bool) :
    Capacity (circuit.wants (means shared) 4 3 true) 1 ∧
    Capacity (circuit.wants (means shared) 4 2 true) (if shared then 1 else 2) ∧
    (circuit.fresh (means shared) 4 3 2 true ↔ shared = false) := by
  have test := p37 (b := true) circuit (means shared)
    (good 4 (by decide)) (good 3 (by decide)) (good 2 (by decide)) more43 more32
    grow43 grow32 (smallKeep shared) (both shared true)
  exact ⟨smallKeep shared,both shared true,test.2.2.2.1.symm.trans (by cases shared <;> decide)⟩

theorem sameObject :
    (SoughtRelief.feeling d (day 4) account panel 3).love 2 () ∧
    (SoughtRelief.feeling d (day 4) account panel 2).love 2 () ∧
    (SoughtRelief.feeling d (day 2) account panel 3).hate 2 () ∧
    (SoughtRelief.feeling d (day 2) account panel 4).hate 2 () :=
  ⟨⟨more43,cause _ _ (by decide)⟩,⟨more42,cause _ _ (by decide)⟩,
    ⟨more32,cause _ _ (by decide)⟩,⟨more42,cause _ _ (by decide)⟩⟩

/-- A loss leaves another affirmative response in place. Neither
the complete nor partial loss entails a destructive relation. -/
theorem surviving :
    (SoughtRelief.feeling d (day 2) account panel 3).sadness () ∧
    circuit.known 3 5 true ∧ circuit.known 3 6 false ∧
    ¬ ∃ x y, circuit.world.canDestroy x y := by
  have t := good 3 (by decide)
  exact ⟨more32,(circuit.response t (.inl rfl) true).mpr (iff_of_true ((at3 5).mpr rfl) rfl),
    (circuit.response t (.inr rfl) false).mpr (iff_of_false (mt (at3 6).mp (by decide))
      Bool.false_ne_true),by rintro ⟨_,_,bad⟩; exact bad⟩

end Ethica.Proofs.III.StrengthOfDesireTests
