import Ethica.Proofs.SupportForImages
import Ethica.Proofs.HelpfulImageTests

namespace Ethica.Proofs.III.SupportForImagesTests

open I II PartII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages SupportForImages HelpfulImageTests

/-- A scope for the joint work of the pair during recall, including idle recall.
Outside that episode neither member exercises this joint capacity.
The observer and the pattern can exist separately in the frame. -/
def group (z : Nat) := z = 11 ∨ z = 14
def joins (w : World) := w.1 = true ∧ (w.2 = Scene.recall ∨ w.2 = Scene.idle)
def other (z : Nat) := 25 - z

def scope : Scope frame Nat where
  present z v _ := group z ∧ joins v
  direct _ _ := False
  via y z := group z ∧ y = other z

theorem partner {z} (mem : group z) : group (other z) ∧ other (other z) = z ∧
    Link scope (other z) z := by
  refine ⟨?_,?_,?_,fun sub => ?_,⟨mem,rfl⟩,?_⟩
  all_goals rcases mem with rfl|rfl
  all_goals try exact (by decide : other 11 ≠ 0) (only sub)
  all_goals try exact (by decide : other 14 ≠ 0) (only sub)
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
    fun all => Bool.false_ne_true (all (false,.base) 0).2.1⟩
  step := fun _ _ _ _ _ u _ _ _ _ now _ => ⟨u,rfl,rfl,now,now⟩
  earlier := fun _ _ _ _ here => here

def powers : Production frame where
  express x a := ideas.aspect x = a
  articulate _ _ _ _ := ⟨_,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

/-- Each of the two tests copies its partner's contribution.
Silence and activation are distinct solutions in different scenes. -/
def response (v : World) (x : Nat) := group x ∧ (v.1 = true ∧ v.2 = Scene.recall)

def history : History frame World Prop where
  initial := d.date 0
  source _ := 0
  divine _ := by
    obtain ⟨g,rooted⟩ := I.root ground
    exact only rooted.1.1.1 ▸ rooted.1.1
  present _ _ := True
  acts v x a := a = response v x
  event x _ := x
  precedes v := EventOrder frame (fun x _ => x) (fun x a => a = response v x)

def rule : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses u v := group v.1 ∧ u.1 = other v.1
  causal _ _ link := link.2.symm ▸ (partner link.1).2.2.2.2.2
  answer _ x _ states := group x ∧ states (other x) () True
  localAnswer _ _ _ _ _ same := propext (and_congr_right fun mem => same _ () ⟨mem,rfl⟩ _)

theorem op : Operation powers history rule where
  law := by
    intro v x a
    have fixed : response v x = rule.answer (history.source v) x () (Readout history rule v) := by
      apply propext
      change (group x ∧ (v.1 = true ∧ v.2 = Scene.recall)) ↔ group x ∧ ∃ b, b = response v (other x) ∧ b = True
      refine and_congr_right fun yes => ⟨fun on => ⟨_,rfl,eq_true ⟨(partner yes).1,on⟩⟩,?_⟩
      rintro ⟨_,rfl,hit⟩
      exact (of_eq_true hit).2
    exact ⟨fun eq => ⟨trivial,fun _ => (show a = response v x from eq).trans fixed⟩,
      fun fit => (fit.2 ()).trans fixed.symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨rule.answer g x () u,fun _ => rfl⟩
  separate _ _ all := all ()
  manifest _ _ _ := trivial

def index (v : World) :=
  (if v.1 then 5 else 0) + match v.2 with
  | .base => 0
  | .encounter => 1
  | .recall => 2
  | .idle => 3
  | .fatigue => 4

def display : Form.Display o where
  write v z := index v = z
  read := by
    intro s t eq
    have key : index t = index s := (congrFun eq (index s)).mp rfl
    change s = t
    rcases s with ⟨b,s⟩
    rcases t with ⟨c,t⟩
    cases b <;> cases c <;> cases s <;> cases t <;> simp_all [index]

theorem common : background d 3 2 2 := by
  intro u req ne diff z _
  change edge u 3 at req
  change u ≠ 1 at diff
  have eq : u = 0 := by unfold edge at req; omega
  exact Or.inl eq

theorem joint : partners d (day 0) account panel group 2 := by
  rintro y ⟨⟨⟨a,check,rfl⟩,_⟩,no⟩ req law mem used z hz
  rcases check with rfl|rfl
  · exact (no ((correspondence ground need (power 0) _).mpr
      ⟨5,(actionIff _ _).mpr ⟨.inl rfl,rfl,by decide⟩,rfl⟩)).elim
  change Rule 16 req at law
  change req 11 at mem
  cases law with
  | general _ _ _ _ _ ne => exact (ne rfl).elim
  | oldIdea => exact ((by decide : Scene.recall ≠ Scene.encounter) (used 13 (.inr rfl)).1).elim
  | freshIdea => exact hz

theorem active :
    ¬ frame.holds (d.date 2) 2 ∧
    new (thinking (day 0) account panel) (thinking (day 2) account panel) 16 ∧
    Gain d (day 0) account panel 2 2 ∧
    conscious scope name history rule send 11 (display.atLevel 1) (d.date 2) ∧
    pursuit d scope history rule send (signature ideas) 3 2 ∧
    toward scope history rule send 11 14 (d.date 2) := by
  have yes : new (bodily (day 0) account panel) (bodily (day 1) account panel) 6 := by
    simp [new,actionIff,panel,live,stage]
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨_,fresh,aware,work,⟨z,event,origin,effort,ruleUsed⟩,strict⟩ :=
    III.p12 ground op reg (image 2 (by decide)) (earlier d (small _)) common need
      hit yes good.other useAgain (power _) (power _) (by
        intro z ev source
        rw [carrierOnly 2 (by decide) z ev source]
        exact isolated _ (by decide)) display (HelpfulImageTests.dated _) laws within joint minimal
  have eq := carrierOnly 2 (by decide) z event.event origin
  subst z
  have result := tracedGain (a := 6) ground event origin
    (narrowAnalysis (analysis 2) (by rintro _ rfl; exact event.event))
    fresh ruleUsed (strict original)
  exact ⟨by simp [frame,d,stage,live],fresh,result.2,aware,work,effort⟩

/-- A cycle at the level of unrestricted existence would force the
pattern to occur before the encounter. Agreeing at the exercise,
even on every date while this episode lasts, is strictly weaker. -/
theorem separate :
    frame.holds (d.date 0) 11 ∧ ¬ frame.holds (d.date 0) 14 ∧
    frame.holds (d.date 2) 11 ∧ frame.holds (d.date 2) 14 ∧
    ∀ q : Scope frame Nat, DatedLaws q →
      (∀ w, q.present 11 w 0 ↔ frame.holds w 11) →
      (∀ w, q.present 14 w 0 ↔ frame.holds w 14) →
      ¬ toward q history rule send 11 14 (d.date 2) := by
  have off : ¬ frame.holds (d.date 0) 14 := by simp [frame,d,stage,live,pattern]
  exact ⟨rfl,off,rfl,.inl rfl,fun _ law mind mark =>
    intermittent (d := d) (n := 2) law ((mind (d.date 0)).mpr rfl) (mt (mark _).mp off)⟩

end Ethica.Proofs.III.SupportForImagesTests
