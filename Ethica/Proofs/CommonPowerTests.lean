import Ethica.Proofs.CommonPower
import Ethica.Proofs.ConsciousValueTests

namespace Ethica.Proofs.IV.CommonPowerTests

open I II III III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImage III.HelpfulImageTests III.StrengthOfDesireTests
open CommonPower ConsciousValue ConsciousValueTests

/-- Change one formal attribute in the account of production.
Keep all exercises, dates, observations and causal laws. -/
def kind (split : Bool) (z : Nat) := if split ∧ z = 4 then 0 else ideas.aspect z

def production (b : Bool) : Production frame where
  express x a := kind b x = a
  articulate _ _ _ _ := ⟨_,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

def basis (b : Bool) : Concepts frame (production b).express Nat where
  name := id
  conceive a ready := ready (.inl a)
  form x ready := ready (.inl (kind b x))

theorem passage (b : Bool) : Passage (basis b) := by
  apply formerPassage
  · intro x a _ expr ready formed
    change kind b x = a at expr
    subst a; exact formed
  · exact fun _ _ _ _ _ => rfl
  · exact fun _ _ same => same

def explain (b : Bool) : ExplanationBy (basis b) where
  via role x := role = .inl (kind b x)
  coverage _ _ _ _ _ := ⟨_,rfl⟩
  a4 _ _ eq := by subst_vars; exact fun _ h => h

theorem transmits : inherits (basis false) account panel (d.date 2) := by
  rintro z e (rfl|rfl) ⟨req,rule,key,_⟩
  all_goals change Rule _ req at rule; cases rule <;> try simp [pair] at key
  all_goals try contradiction
  all_goals try exact fun _ h => by subst z; exact h
  all_goals rcases key with rfl|rfl <;> exact fun _ h => h

theorem mode : ¬ Substance frame 4 := fun sub => (by decide : (4 : Nat) ≠ 0) (only sub)

theorem goodAndBad :
    (∀ joy, felt circuit 4 3 2 joy) ∧ shares circuit.p o.subject 4 ∧
    ¬ frame.cause 4 o.subject ∧ ¬ ∃ a, frame.has o.subject a ∧ frame.has 4 a := by
  have result := p29 circuit (passage false) (explain false) low high controlled mode
    transmits evidence (by rintro _ (rfl|rfl) <;> rfl)
    (fun e _ v _ => (HelpfulImageTests.dated (ideas.idea e) v).mpr)
  have all (joy) := (bothWays joy).mp knows
  exact ⟨all,result.2.1 _ (all false),by change ¬ edge 4 1; unfold edge; decide,
    by simp [frame,o,Witness.frame]⟩

theorem supplied :
    ∃ y, Link circuit.q 11 y ∧ frame.needs y 11 ∧
      PartII.Path (Link circuit.q) y 11 ∧
      ∃ chain : Nat → Nat, chain 0 = 11 ∧
        (∀ n, circuit.q.present (chain n) (d.date 2) 0) ∧
        ∀ n, ModeWithGap circuit.q (chain n) ∧ Link circuit.q (chain (n+1)) (chain n) := by
  have now : circuit.q.present 11 (d.date 2) 0 := ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨chain,y,give,need,path⟩ := CommonPower.standing circuit now
  exact ⟨y,give,need,path,chain⟩

def altered : Circuit d account panel :=
  { circuit with
    p := production true
    op := ⟨op.law,fun _ _ _ => trivial,op.represent,op.separate,op.manifest⟩ }

theorem mismatch :
    Passage (basis true) ∧
    (∃ g, Root frame g ∧ ∀ x a, ¬ Substance frame x → altered.p.express x a →
      frame.cause g x ∧ ∀ role, (explain true).via role x ↔ role = .inl a) ∧
    certain altered 3 2 ∧ (∀ joy, felt altered 4 3 2 joy) ∧
    ¬ shares altered.p o.subject 4 ∧ ¬ inherits (basis true) account panel (d.date 2) := by
  have no : ¬ shares altered.p o.subject 4 := by
    rintro ⟨a,one,two⟩
    exact (by decide : (1 : Nat) ≠ 0) (one.trans two.symm)
  refine ⟨passage true,II.fromRoles ground altered.p.articulate altered.p.efficacy
    (basis true) (passage true) (explain true),knows,fun joy => (bothWays joy).mp knows,no,?_⟩
  intro pass
  have used := twoReadings.2.2.1.2.2.2.2.1.1
  have from4 := pass 4 6 (.inr rfl) used
  exact (by decide : (0 : Nat) ≠ 1)
    (from4 (fun key => key = .inl 1) rfl |> Sum.inl.inj)

/-- Even identifying formal expression with the aspect used for
ideas need not repair the missing transmission. Make 4 a thought,
leaving the subject and the measured exercises extended. -/
def crossed : Ideas frame :=
  { ideas with aspect := kind true
               thinking := by intro x; simp [kind,ideas] }

def observer : Observer crossed World where
  act := o.act
  before := o.before
  asymmetric := o.asymmetric
  thinking := o.thinking
  now := o.now
  actual := o.actual
  fidelity := o.fidelity
  subject := o.subject
  a3 := o.a3
  focus := o.focus
  absent := o.absent
  object := o.object
  includes := o.includes
  view := o.view

def trials : Trials observer Nat := ⟨d.date,d.actual,d.fidelity,d.event⟩

theorem registered : trials.Registered account 1 where
  laws n := ⟨(reg.laws n).dated,(reg.laws n).active,(reg.laws n).stable⟩
  felt := ⟨0,5,initial,II.p12 _ ground
    (show Registration (trials.during 0) account (trials.event 0) from
      ⟨(reg.laws 0).dated,(reg.laws 0).active,(reg.laws 0).stable⟩) 1 rfl 5 initial⟩
  vary no := (no rfl).elim

def comparison : Circuit trials account panel where
  K := Bool
  Act := Act
  N := Nat
  q := scope
  t := history
  m := rule
  out := send
  p := altered.p
  ground := ground
  op := altered.op
  reg := registered
  need := need
  members := circuit.members
  nature := circuit.nature
  world := circuit.world
  view := ⟨circuit.view.write,circuit.view.read⟩
  dates := circuit.dates
  law := circuit.law
  wire := circuit.wire
  source := circuit.source
  partner := circuit.partner
  via := circuit.via
  reads := circuit.reads

theorem crossedTrial (n : Nat) (old : circuit.Trial n) : comparison.Trial n where
  power := {
    reg := by
      constructor
      · intro _
        exact registered.laws _
      · obtain ⟨e,hit⟩ := old.event
        exact ⟨(),e,hit,II.p12 _ ground (registered.laws n) 1 rfl e hit⟩
      · intro no; exact (no rfl).elim
    observed := old.power.observed
    remove := old.power.remove }
  event := old.event
  within := old.within
  readable := old.readable
  standBy := old.standBy
  sole := old.sole

def identified : BodyEvidence observer comparison.p account 1 Unit where
  event := trials.event 0
  domain := (· = 1)
  q := ConsciousValueTests.probe
  reg := registered.laws 0
  locality := evidence.locality
  readable := by
    intro _ _ u v left right same _ _
    have hit : u 1 ↔ v 1 := by simpa [ConsciousValueTests.probe] using same 5 ()
    constructor
    · rintro ⟨x,yes,attr⟩
      have eq := left x yes
      subst x
      exact ⟨1,hit.mp yes,attr⟩
    · rintro ⟨x,yes,attr⟩
      have eq := right x yes
      subst x
      exact ⟨1,hit.mpr yes,attr⟩
  covered _ eq := eq
  realized := evidence.realized
  extended := rfl
  felt := ⟨5,initial,II.p12 _ ground (registered.laws 0) 1 rfl 5 initial⟩
  vary no := (no rfl).elim
  a5 := by
    intro e _ _
    change kind true e = 1 ∨ kind true e = 0
    simp [kind,ideas]
    split <;> simp <;> omega
  add := evidence.add
  channels := by rintro _ rfl _ _ _ h; exact h
  identify _ eq _ _ := eq

theorem different :
    (∀ z a, comparison.p.express z a ↔ crossed.aspect z = a) ∧
    crossed.aspect 4 ≠ crossed.aspect observer.subject ∧
    ¬ shares comparison.p observer.subject 4 ∧
    certain comparison 3 2 ∧ ∀ joy, felt comparison 4 3 2 joy := by
  refine ⟨fun _ _ => Iff.rfl,by exact Nat.zero_ne_one,mismatch.2.2.2.2.1,knows,?_⟩
  intro joy
  exact (IV.p8 comparison identified (crossedTrial 3 low) (crossedTrial 2 high)
    controlled (by rintro _ (rfl|rfl) <;> rfl)
    (fun e _ v _ => (HelpfulImageTests.dated (ideas.idea e) v).mpr) joy).mp knows

end Ethica.Proofs.IV.CommonPowerTests
