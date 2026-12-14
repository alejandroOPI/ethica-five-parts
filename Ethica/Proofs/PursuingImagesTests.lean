import Ethica.Proofs.PursuingImages
import Ethica.Proofs.AwareEffortTests

namespace Ethica.Proofs.III.PursuingImagesTests

open I II PartII Imagery BodilyDispositions HelpfulImage PowerVariation PursuingImages
open DurationKnowledgeTests (frame ground)
open ExternalDurationTests (W history mechanism)
open ExternalDestructionTests (start profile world)
open AwareEffortTests (loop pair out laws sync)
open AwareEffort Sustaining

/-- Both 12 and 16 are effects of the first idea 15. Only 16
contributes to its continuing supply. Change which of the two
is the idea of the affection 3. -/
def target (b : Bool) := if b then 16 else 12

def ideas (b : Bool) : Ideas frame where
  thought := 0
  extension := 1
  distinct := by decide
  idea x := if x = 3 then target b else if x = 0 then 1 else 3*x+3
  object y := if y = target b then 3 else (y-3)/3
  faithful := by
    intro x
    cases b <;> unfold target <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (repeat' split) <;> omega
  aspect x := if x = 1 ∨ x = 16 ∨ (x % 3 = 0 ∧ x ≠ 3) then 0 else 1
  thinking := by
    intro x
    cases b <;> unfold target <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      (repeat' split) <;> omega

def powers : Production frame where
  express x a := (ideas true).aspect x = a
  articulate _ _ _ _ := ⟨_,rfl⟩
  efficacy _ _ _ s _ _ := .inl (Witness.only s)

theorem operation : Operation powers history mechanism where
  law := ExternalDurationTests.operation.law
  realizes _ _ _ := trivial
  represent := ExternalDurationTests.operation.represent
  separate := ExternalDurationTests.operation.separate
  manifest := ExternalDurationTests.operation.manifest

def viewer (b : Bool) : Observer (ideas b) W where
  now := start
  act y := y = 15
  before _ _ := False
  asymmetric _ _ no := no.elim
  thinking := ⟨15,rfl⟩
  actual _ _ := .inr rfl
  fidelity _ _ := .inr rfl
  subject := 4
  a3 := by rintro _ rfl bad; exact (bad (by cases b <;> rfl)).elim
  focus := by
    intro x eq
    have same := congrArg (ideas b).object (show (ideas b).idea x = (ideas b).idea 4 from eq)
    simpa only [(ideas b).faithful] using same
  absent := ⟨(false,0),fun on => Bool.false_ne_true (on.resolve_left (by decide))⟩
  object := (· = 4)
  includes := rfl
  view _ v := (v.1,0)

def base (e z : Nat) := e ≠ 0 ∧ (z = e+1 ∨ (e = 3 ∧ z = 2))

/-- At the comparison date 15 is inactive towards both effects.
Each can still occur by another rule. The capacity comparison
counts a fresh exercise of the mind in producing a thought. -/
def account : CausalAccount frame where
  rule e req := req = base e ∨ ((e = 16 ∨ e = 12) ∧ req = (· = 15))
  exerts v z e := v.1 = true ∧ ((e = 16 ∨ e = 12) → z = 15 → v.2 = 0)
  produces := by
    rintro e _ (rfl|⟨rfl|rfl,rfl⟩) z mem
    · rcases mem with ⟨ne,rfl|⟨rfl,rfl⟩⟩
      · exact .inr ⟨ne,.inl rfl⟩
      · exact .inr ⟨ne,.inr (.inl rfl)⟩
    · exact .inr ⟨by decide,.inr (.inl (by omega))⟩
    · exact .inr ⟨by decide,.inr (.inr ⟨rfl,mem⟩)⟩
  external := by
    rintro e _ (rfl|⟨rfl|rfl,rfl⟩) z mem <;> try unfold base at mem
    all_goals omega
  present _ _ _ yes := .inr yes.1
  covers := by
    intro v x on
    refine ⟨_,.inl rfl,?_⟩
    rintro z ⟨ne,rest⟩
    exact ⟨on.resolve_left ne,by omega⟩
  sufficient := by
    rintro e _ (rfl|⟨_,rfl⟩) v all
    · by_cases zero : e = 0
      · exact .inl zero
      exact .inr (all _ ⟨zero,.inl rfl⟩).1
    · exact .inr (all 15 rfl).1

def d (b keep : Bool) : Trials (viewer b) Nat where
  date _ := start
  actual _ _ _ := .inr rfl
  fidelity _ _ _ := .inr rfl
  event n x e := x = 4 ∧ e = 3 ∧ (n = 0 ∨ keep = true)

def before (b : Bool) : Trials (viewer b) Unit where
  date _ := (true,1)
  actual _ _ _ := .inr rfl
  fidelity _ _ _ := .inr rfl
  event _ _ _ := False

theorem original (b keep) : contact (d b keep).event account (d b keep).date 0 4 2 3 :=
  ⟨⟨rfl,rfl,.inl rfl⟩,by decide,_,.inl rfl,⟨by decide,.inl rfl⟩,
    ⟨by decide,.inr ⟨rfl,rfl⟩⟩,fun _ _ => ⟨rfl,fun _ _ => rfl⟩⟩

theorem registered (b keep) (n : Nat) :
    Registration ((d b keep).during n) account ((d b keep).event n) where
  dated := by
    rintro _ _ _ ⟨_,rfl,_⟩ v
    change target b = 0 ∨ v.1 = true ↔ 3 = 0 ∨ v.1 = true
    cases b <;> simp [target]
  active := by
    rintro _ _ _ ⟨rfl,rfl,_⟩
    exact ⟨_,.inl rfl,⟨by decide,.inl rfl⟩,fun _ _ => ⟨rfl,fun _ _ => rfl⟩⟩
  stable := by
    rintro _ _ _ ⟨rfl,rfl,_⟩ _ _ v same
    exact ⟨(congrArg Prod.fst same).symm,by omega⟩

theorem reg (b keep) : (d b keep).Registered account 4 where
  laws := registered b keep
  felt := ⟨0,3,(original b keep).1,
    II.p12 _ ground (registered b keep 0) 4 rfl 3 (original b keep).1⟩
  vary no := (no rfl).elim

def ev (b keep : Bool) : BodyEvidence (viewer b) powers account 4 Unit where
  event := (d b keep).event 0
  domain := (· = 4)
  q := SecondOrderTests.probe
  reg := registered b keep 0
  locality := SecondOrderTests.evidence.locality
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 4 ↔ v 4 := by simpa [SecondOrderTests.probe] using same 3 ()
    constructor
    · rintro ⟨z,yes,attr⟩
      have eq := left z yes
      subst z
      exact ⟨4,hit.mp yes,attr⟩
    · rintro ⟨z,yes,attr⟩
      have eq := right z yes
      subst z
      exact ⟨4,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := by
    intro x e eq diff
    obtain ⟨hit,mode⟩ := SecondOrderTests.evidence.realized x e eq diff
    exact ⟨⟨hit.1,hit.2,.inl rfl⟩,mode⟩
  extended := rfl
  felt := ⟨3,(original b keep).1,II.p12 _ ground (registered b keep 0) 4 rfl 3 (original b keep).1⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    unfold OtherObjects.Allowed
    simp only [ideas]
    split <;> simp
  add := SecondOrderTests.evidence.add
  channels := by rintro _ rfl _ _ _ yes; exact yes
  identify _ eq _ _ := eq

def display (b) : Form.Display (viewer b) where
  write := UniversalKnowledgeTests.display.write
  read := UniversalKnowledgeTests.display.read

theorem aware (b keep) :
    conscious loop profile history mechanism out 15 ((display b).atLevel 1) ((d b keep).date 0) := by
  have own : IdeaEvents.agrees (ideas b) 4 := by
    intro v
    change 15 = 0 ∨ v.1 = true ↔ 4 = 0 ∨ v.1 = true
    simp
  exact (III.p9 (body := 4) (q := loop) (display b) ground operation laws.returning
    (fun v _ => (sync v).mpr) (ev b keep) (fun v _ => (own v).mpr)).2.2.1

def marks (z : Nat) (_ : Unit) := z = 3
def quiet (_ _ : Nat) := False
def panel (e : Nat) := e = 3

theorem image (b keep) : presents (d b keep) 4 marks quiet 0 3 0 2 :=
  (II.p17 _ ground (reg b keep) (original b keep) (.inr rfl) ⟨(),rfl⟩
    (Nat.le_refl _) (fun ⟨_,_,no⟩ => no)).mpr (fun _ _ => ⟨3,(original b keep).1,rfl⟩)

theorem atPresent (b keep) :
    thinking (atTime (d b keep) 0) account panel (target b) := by
  have choice : target b = 16 ∨ target b = 12 := by cases b <;> decide
  exact ⟨⟨3,rfl,rfl⟩,(),_,.inr ⟨choice,rfl⟩,rfl,fun _ _ => ⟨rfl,fun _ _ => rfl⟩⟩

theorem gain (b keep) :
    moreWays (thinking (before b) account panel) (thinking (atTime (d b keep) 0) account panel) := by
  refine ⟨1,⟨fun _ => target b,fun _ => atPresent b keep,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩
  rintro ⟨a,all,_⟩
  obtain ⟨⟨_,rfl,eq⟩,_,req,_,uses,active⟩ := all 0
  have choice : a 0 = 16 ∨ a 0 = 12 := eq ▸
    (show target b = 16 ∨ target b = 12 by cases b <;> decide)
  exact Nat.succ_ne_zero 0 ((active _ uses).2 choice rfl)

theorem minimal (z : Nat) (inside : pair z) : indispensable loop pair z := by
  rcases inside with rfl|rfl
  · exact laws.needed
  intro g sub some supply
  obtain ⟨u,mem,link⟩ := supply 15 (laws.needed g sub some supply)
  exact ((sub _ mem).resolve_left link.1) ▸ mem

theorem capacity (keep) : bound (d true keep) (before true) account panel pair marks 3 0 := by
  apply byAdded
  rintro y ⟨⟨⟨_,rfl,eq⟩,_⟩,_⟩ _ _
  exact ⟨3,(original true keep).1,rfl,.inr rfl,.inl eq⟩

theorem effort (keep) :
    pursuit (d true keep) loop history mechanism out marks 3 0 :=
  (pursueImage ground operation laws (aware true keep) (image true keep)
    (gain true keep) (capacity keep) minimal).1

/-- The thought gained is the current carrier. The mind acts on
the route to it by III.9, and in the first record it persists. -/
theorem continues :
    pursuit (d true true) loop history mechanism out marks 3 0 ∧
      ∀ l, presents (d true true) 4 marks quiet 0 3 l 2 := by
  refine ⟨effort true,fun l => ?_⟩
  apply (PursuingImages.continues ground laws.dates (reg true true) (effort true)
    (original true true) ⟨(),rfl⟩ (Nat.zero_le l) (excludes := quiet)
    (sync _ |>.mpr (.inr rfl)) ?_ ?_ ?_).mpr (fun ⟨_,_,no⟩ => no)
  · exact fun _ _ _ => .inr rfl
  · rintro _ ⟨_,rfl,_⟩ _ (rfl|⟨bad,_⟩)
    · exact ⟨by decide,.inl rfl⟩
    · omega
  · rintro _ ⟨_,rfl,_⟩ _
    exact ⟨rfl,rfl,.inr rfl⟩

/-- The very same contribution fails to guarantee another
presentation if the next record omits the affection. -/
theorem fades :
    pursuit (d true false) loop history mechanism out marks 3 0 ∧
    ¬ veto (d true false) 4 quiet 1 2 ∧ ¬ presents (d true false) 4 marks quiet 0 3 1 2 := by
  refine ⟨effort false,fun ⟨_,_,no⟩ => no,?_⟩
  rintro ⟨_,_,_,_,_,_,_,all,_⟩
  obtain ⟨_,⟨_,_,off⟩,_⟩ := all () rfl
  exact off.elim (by decide) Bool.false_ne_true

theorem noPath : ¬ Path (Link loop) 12 15 := by
  have stays {y z : Nat} (path : Path (Link loop) y z) : y ≤ 12 → z ≤ 12 := by
    have first {x y : Nat} (link : Link loop x y) (small : x ≤ 12) : y ≤ 12 := by
      rcases link.2.2.1 with ⟨_,eq⟩|⟨eq,_⟩
      · change x = (if y ≤ 2 then 3-y else y+1) at eq
        split at eq <;> omega
      · omega
    induction path with
    | edge link => exact first link
    | step link _ ih => exact fun small => ih (first link small)
  exact fun path => (by decide : ¬ 15 ≤ 12) (stays path (Nat.le_refl _))

/-- Let the other output be the thought of the same affection.
The image persists, the gain and the actual III.9 awareness remain,
yet no standing route through that thought returns to the mind. -/
theorem bypass :
    presents (d false true) 4 marks quiet 0 3 0 2 ∧
    moreWays (thinking (before false) account panel)
      (thinking (atTime (d false true) 0) account panel) ∧
    conscious loop profile history mechanism out 15 ((display false).atLevel 1) start ∧
    ¬ pursuit (d false true) loop history mechanism out marks 3 0 ∧
    ¬ bound (d false true) (before false) account panel pair marks 3 0 := by
  have off : ¬ pursuit (d false true) loop history mechanism out marks 3 0 :=
    missing (a := ()) rfl (by rintro _ ⟨_,rfl,_⟩ _; exact noPath)
  exact ⟨image _ _,gain _ _,aware false true,off,fun small =>
    off (pursueImage ground operation laws (aware false true) (image false true)
      (gain false true) small minimal).1⟩

end Ethica.Proofs.III.PursuingImagesTests
