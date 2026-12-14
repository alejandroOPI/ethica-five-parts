import Ethica.Proofs.IncidentalDesire
import Ethica.Proofs.AccidentalAffectTests

namespace Ethica.Proofs.III.IncidentalDesireTests

open I II PartII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open AccidentalAffectTests IncidentalDesire

def group (z : Nat) := z = 11 ∨ z = 15
def joins (w : World) := w.1 = true ∧ pattern w.2
def other (z : Nat) := 26 - z

def scope : Scope frame Nat where
  present z v _ := group z ∧ joins v
  direct _ _ := False
  via y z := group z ∧ y = other z

theorem partner {z} (mem : group z) : group (other z) ∧ other (other z) = z ∧
    Link scope (other z) z := by
  refine ⟨?_,?_,?_,fun sub => ?_,⟨mem,rfl⟩,?_⟩
  all_goals rcases mem with rfl|rfl
  all_goals try exact (by decide : other 11 ≠ 0) (only sub)
  all_goals try exact (by decide : other 15 ≠ 0) (only sub)
  all_goals simp [group,frame,edge,other]

theorem minimal (z) (mem : group z) : indispensable scope group z := by
  rintro xs sub ⟨u,hu⟩ supply
  obtain ⟨y,hy,link⟩ := supply u hu
  have opp : y = other u := link.2.2.1.2
  subst y
  have both : z = u ∨ z = other u := by
    have pair := sub _ hu
    unfold group at mem pair
    unfold other
    omega
  exact both.elim (fun eq => eq.symm ▸ hu) (fun eq => eq.symm ▸ hy)

def quiet : PartIII.World Nat := ⟨Eq,fun _ _ => False,fun _ => True,fun _ _ => False⟩
def name (z : Nat) (_ : World) := z
def send : Output Nat Unit Prop := fun z _ _ => some (other z)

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
    exact ⟨(),fun _ => congrArg some ((congrArg other eq).trans (partner link.2.2.1.1).2.1)⟩
  mode := ⟨fun sub => (by decide : (11 : Nat) ≠ 0) (only sub),
    fun all => Bool.false_ne_true (all (false,0) 0).2.1⟩
  step := fun _ _ _ _ _ u _ _ _ _ now _ => ⟨u,rfl,rfl,now,now⟩
  earlier := fun _ _ _ _ here => here

def powers : Production frame where
  express x a := ideas.aspect x = a
  articulate _ _ _ _ := ⟨_,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

/-- Two solutions to the same copying rule. In one the pair
responds during its joint exercise. In the other it stays silent. -/
def response (enabled : Bool) (v : World) (x : Nat) := group x ∧ (joins v ∧ enabled = true)

def history (enabled : Bool) : History frame World Prop where
  initial := d.date 0
  source _ := 0
  divine _ := by
    obtain ⟨g,rooted⟩ := I.root ground
    exact only rooted.1.1.1 ▸ rooted.1.1
  present _ _ := True
  acts v x a := a = response enabled v x
  event x _ := x
  precedes v := EventOrder frame (fun x _ => x) (fun x a => a = response enabled v x)

def rule : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses u v := group v.1 ∧ u.1 = other v.1
  causal _ _ link := link.2.symm ▸ (partner link.1).2.2.2.2.2
  answer _ x _ states := group x ∧ states (other x) () True
  localAnswer _ _ _ _ _ same := propext (and_congr_right fun mem => same _ () ⟨mem,rfl⟩ _)

theorem op (enabled : Bool) : Operation powers (history enabled) rule where
  law := by
    intro v x a
    have fixed : response enabled v x = rule.answer ((history enabled).source v) x () (Readout (history enabled) rule v) := by
      apply propext
      change (group x ∧ (joins v ∧ enabled = true)) ↔ group x ∧ ∃ b, b = response enabled v (other x) ∧ b = True
      refine and_congr_right fun yes => ⟨fun on => ⟨_,rfl,eq_true ⟨(partner yes).1,on⟩⟩,?_⟩
      rintro ⟨_,rfl,hit⟩
      exact (of_eq_true hit).2
    exact ⟨fun eq => ⟨trivial,fun _ => (show a = response enabled v x from eq).trans fixed⟩,
      fun fit => (fit.2 ()).trans fixed.symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨rule.answer g x () u,fun _ => rfl⟩
  separate _ _ all := all ()
  manifest _ _ _ := trivial


def index (w : World) := 2 * w.2 + if w.1 then 1 else 0

def display : Form.Display o where
  write w j := index w = j
  read := by
    intro s t same
    have key : index t = index s := (congrFun same (index s)).mp rfl
    change s = t
    rcases s with ⟨b,x⟩
    rcases t with ⟨c,y⟩
    cases b <;> cases c <;> simp [index] at key ⊢ <;> omega

theorem via : route scope send 11 15 () :=
  ⟨⟨(partner (z := 15) (.inr rfl)).2.2,.edge (partner (z := 11) (.inl rfl)).2.2⟩,
    fun _ => rfl⟩

theorem tracking : IncidentalDesire.Probe d account scope (history true) rule 15 16 () where
  read := by
    intro w a here act
    change a = response true w 11 at act
    subst a
    have yes := here.2.1
    simp [response,rule,account,acts,live,group,joins,yes]
  uses := by
    intro req law _
    change Rule 16 req at law
    cases law with
    | other _ _ _ _ bad => exact (bad rfl).elim
    | gainIdea => exact .inr rfl
  ready := by
    intro l
    refine ⟨_,Rule.gainIdea,.inl rfl,?_⟩
    rintro u part ne
    rw [part.resolve_right ne]
    exact ⟨rfl,.inl rfl⟩

abbrev wants (enabled : Bool) (l : Nat) :=
  Desire scope name (history enabled) rule send 11 15 () display (d.date l)

theorem episode :
    wants true 2 ∧ ¬ wants true 0 ∧ ¬ wants true 4 ∧ ¬ wants true 3 ∧
    ¬ IdeaEvents.input account (d.date 2) 2 6 ∧
    ∃ u, d.event 2 1 u ∧ IdeaEvents.input account (d.date 2) 4 u ∧ Path frame.cause 2 u := by
  apply IncidentalDesire.transfer ground (op true) (ordinary true) rfl reg laws via tracking
    display (AccidentalAffectTests.dated _)
  · intro v same _
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inr (.inl rfl)⟩
  · intro v same
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ id

/-- The same cue, restored gain, awareness and return path leave
the affirmative response unsettled without the reading law. -/
theorem silent :
    AccidentalAffect.Incidental d account (panel true) ink excludes 0 4 3 1 2 2 4 (topic true) ∧
    conscious scope name (history false) rule send 11 (display.atLevel 1) (d.date 2) ∧
    ¬ wants false 2 := by
  refine ⟨ordinary true,SupportForImages.awareness ground (op false) reg
    (first true).now.1 display (AccidentalAffectTests.dated _) laws ?_,?_⟩
  · intro v same _
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inr (.inl rfl)⟩
  intro desire
  obtain ⟨_,rfl,_,_,a,act,yes⟩ := (desire.2 _ rfl).2
  have eq : a = response false (d.date 2) 11 := act
  subst a
  exact Bool.false_ne_true (of_eq_true yes).2.2

end Ethica.Proofs.III.IncidentalDesireTests
