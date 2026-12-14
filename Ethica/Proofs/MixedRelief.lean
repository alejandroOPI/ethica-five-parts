import Ethica.Proofs.OpposedTransition
import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III

open I II PartII PartIII Affect AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HinderingImage Coactivation HelpfulImage ImaginedAffection RecallRelief SoughtRelief
open FellowFeeling ApprovalEffort SharedTransition OpposedTransition

namespace MixedRelief

variable {Y F : Type} {w : Y} (p : Audience F w) (block : F → Prop)

/-- III.27 supplies a comparison with unimpeded reception. An
existing hatred can screen some or all features. It must not be
assumed that the actual response is the neutral response. -/
def available (k : F) := shown p.frame p.mark p.feeling k ∧ ¬ block k

def copied :=
  p.own.body.change (FellowFeeling.received p.trials p.date p.mark
    (fun k => p.inhibit k ∨ block k))

abbrev start := p.pictured.body.number (fun _ => False)
abbrev finish := p.pictured.body.number (shown p.frame p.mark p.feeling)

theorem trace :
    echoes (copied p block) (p.pictured.body.change (available p block)) := by
  obtain ⟨_,matchesSigns,_⟩ := p.imitation
  apply FellowFeeling.echo p.like
  intro k tested
  specialize matchesSigns k tested
  unfold available
  rw [← matchesSigns]
  simp only [FellowFeeling.received,not_or]
  exact ⟨fun ⟨⟨free,openNow⟩,seen⟩ => ⟨⟨free,seen⟩,openNow⟩,
    fun ⟨⟨free,seen⟩,openNow⟩ => ⟨⟨free,openNow⟩,seen⟩⟩

theorem painIff : 0 < (copied p block).pain ↔
    p.pictured.body.number (available p block) < start p :=
  (trace p block).2.2.2.trans
    ((p.pictured.body.direction _).2.2.2.trans (p.pictured.body.direction _).2.1)

/-- An affected movement can have several ways to proceed.
For rules with negative conditions only, some formerly possible
movement must lose every route. Different marks can stop them. -/
def negative (c : Constitution F) :=
  ∀ a pos neg, c.rule a pos neg → ∀ k, ¬ pos k

def stopped :=
  ∃ a, p.pictured.body.available (fun _ => False) a ∧
    ∀ pos neg, p.pictured.rule a pos neg → ∃ k, neg k ∧ available p block k

theorem stoppedIff (law : negative p.pictured) :
    0 < (copied p block).pain ↔ stopped p block := by
  have subset (a) (on : p.pictured.body.available (available p block) a) :
      p.pictured.body.available (fun _ => False) a := by
    obtain ⟨pos,neg,rule,_,_⟩ := (p.pictured.realizes _ _).mp on
    exact (p.pictured.realizes _ _).mpr ⟨pos,neg,rule,law _ _ _ rule,fun _ _ => id⟩
  rw [painIff,start,Disposition.number,Disposition.number, freshMovement (p.pictured.body.a.countBody _)
    (p.pictured.body.a.countBody _) subset]
  constructor
  · rintro ⟨a,old,gone⟩
    refine ⟨a,old,?_⟩
    intro pos neg rule
    apply Classical.byContradiction
    intro none
    exact gone ((p.pictured.realizes _ _).mpr ⟨pos,neg,rule,fun k hit =>
      (law _ _ _ rule k hit).elim,fun k hit yes => none ⟨k,hit,yes⟩⟩)
  rintro ⟨a,old,stop⟩
  refine ⟨a,old,?_⟩
  intro yes
  obtain ⟨pos,neg,rule,_,off⟩ := (p.pictured.realizes _ _).mp yes
  obtain ⟨k,blocked,hit⟩ := stop pos neg rule
  exact off k blocked hit

theorem shut (all : ∀ k, p.pictured.tests k → shown p.frame p.mark p.feeling k → block k) :
    (copied p block).pain = 0 := by
  have eq : p.pictured.body.number (available p block) = start p :=
    p.pictured.limited (fun k used => iff_false_intro (fun h => h.2 (all k used h.1)))
  exact Nat.eq_zero_of_not_pos (fun pos =>
    Nat.ne_of_lt ((painIff p block).mp pos) eq)

theorem openLoss (less : finish p < start p)
    (some : ∀ k, p.pictured.tests k → shown p.frame p.mark p.feeling k → ¬ block k) :
    0 < (copied p block).pain := by
  have eq : p.pictured.body.number (available p block) = finish p :=
    p.pictured.limited (fun k used => ⟨And.left,fun yes => ⟨yes,some k used yes⟩⟩)
  rw [painIff,eq]
  exact less

/-- No single net change of the same capacity can have both signs. -/
theorem oneChange (c : Constitution F) (input : F → Prop)
    (joy : 0 < (c.body.change input).joy) : (c.body.change input).pain = 0 := by
  obtain ⟨up,down,gain,loss⟩ := c.body.direction input
  exact Nat.eq_zero_of_not_pos (fun yes =>
    Nat.lt_asymm (up.mp (gain.mp joy)) (down.mp (loss.mp yes)))

/-- Use the constraining trial when the pictured power reaches
the tested level, the restored one otherwise. -/
def day (n size k : Nat) := if k ≤ size then n else n+1

noncomputable def score {X : Type} (mind : Nat → X → Prop) (token : X) (n : Nat)
    (tests : List Nat) (size : Nat) := exercised mind token tests (day n size)

theorem value {X : Type} {mind : Nat → X → Prop} {token : X} {n : Nat}
    (change : new (mind n) (mind (n+1)) token) (tests : List Nat) (size : Nat) :
    score mind token n tests size = slots 1 0 size tests := by
  unfold score exercised
  induction tests with
  | nil => rfl
  | cons k rest ih =>
    rw [amount,slots,ih]
    by_cases ok : k ≤ size <;> simp [day,ok,change.1,change.2]

/-- One possible source of interference. A mark requires a
resource occupied by an exercised thought. Which exercises
compete with which marks is additional information. -/
def occupied {X : Type} (conflict : F → X → Prop) (mind : X → Prop) (k : F) :=
  ∃ z, conflict k z ∧ mind z

theorem switches {X : Type} {earlier later : X → Prop} {token : X}
    (change : new earlier later token) (conflict : F → X → Prop)
    (only : ∀ k z, conflict k z → z = token) :
    occupied conflict earlier = (fun _ => False) ∧
    occupied conflict later = (fun k => conflict k token) := by
  constructor
  · funext k
    exact propext (iff_false_intro fun ⟨z,hit,on⟩ => change.2 (only k z hit ▸ on))
  funext k
  exact propext ⟨fun ⟨z,hit,_⟩ => only k z hit ▸ hit,fun hit => ⟨token,hit,change.1⟩⟩

/-- Compare a constraining image, the picture of injury and the
complete absence of the pictured powers. A painful onset on the
first comparison need not persist after the second. -/
def balances (power : Nat → Nat) (tests : List Nat) :=
  power (start p) < power 0 ∧
  power (finish p) - power (start p) + (power 0 - power (finish p)) =
    power 0 - power (start p) ∧
  (power (finish p) < power 0 ↔ crosses tests 0 (finish p))

end MixedRelief

open MixedRelief

variable {X A W O S Act K J : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {q : Scope f Nat} {r : CausalAccount f} {panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n : Nat} {a x u : X}
  {keys : K → Option X} {arch : Archive X J}

/-- III.47. Keep the exercise released by the hated person's
injury distinct from the response to the remaining marks of
that injury. On the former scale a deficit can also precede
the relief without accompanying it. -/
theorem p47 (h : Ground f) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel)
    (loss : Constraint d before r panel n x a u)
    {j : Nat} {e : X} {news : X → X → Prop}
    (appears : presents d o.subject (signature i) news j e n x)
    (hate : (feeling d before r panel n).hate x ())
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (retain : retainedRules d r panel n)
    {code : X → J → Prop}
    (tries : Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x)
    (couple : ∀ cue, Request q t m out keys (i.idea o.subject) (d.date n) cue →
      ∀ k, arch.active n cue k → carries d o.subject code (n+1) k)
    (back : outlet d n a x arch code news)
    {F Y : Type} {w : Y} (p : Audience F w) (cast : p.Y → X)
    (unique : ∀ z, cast z = o.subject → z = p.observer.subject)
    (self : cast p.observer.subject = o.subject) (enemy : cast p.spectator = x)
    (tests : List Nat) (block : F → Prop) :
    let power := score (fun l => thinking (atTime d l) r panel) (i.idea a) n tests
    cast p.observer.subject ≠ cast p.spectator ∧
    (feeling d before r panel n).hate (cast p.spectator) () ∧
    (feeling d (atTime d n) r panel (n+1)).joy () ∧
    (∀ input, Graded (fun l => presents d o.subject (signature i) news j e l x)
      n (n+1) tests (p.pictured.body.available input) (day n (p.pictured.body.number input))) ∧
    (power (start p) < power (finish p) ↔ crosses tests (finish p) (start p)) ∧
    (power (start p) < power (finish p) →
      avoids p.depicted ∧ balances p power tests ∧
      (0 < (copied p block).pain ↔ p.pictured.body.number (available p block) < start p) ∧
      (negative p.pictured → (0 < (copied p block).pain ↔ stopped p block)) ∧
      ((∀ k, p.pictured.tests k → shown p.frame p.mark p.feeling k → ¬ block k) →
        0 < (copied p block).pain) ∧
      ((∀ k, p.pictured.tests k → shown p.frame p.mark p.feeling k → block k) →
        (copied p block).pain = 0)) := by
  intro power
  have different : cast p.observer.subject ≠ cast p.spectator := by
    exact fun same => p.distinct (unique _ (same.symm.trans self)).symm
  obtain ⟨_,_,_,absent,joy,_,c,yes,no,key,_⟩ :=
    III.p23 h reg need loss appears hate now after fixed retain tries couple back tests
  have change := c.active
  rw [yes,no,key] at change
  have order (l k) : power k < power l ↔ crosses tests l k := by
    unfold power
    rw [value change,value change,reverseSlots (by decide : 0 < 1)]
  refine ⟨different,enemy.symm ▸ hate,joy,?_,order _ _,?_⟩
  · intro input
    constructor
    · intro k _
      unfold day
      split <;> simp
    intro k _
    rw [Disposition.test]
    unfold day
    split
    · exact iff_of_true appears (by assumption)
    exact iff_of_false absent (by assumption)
  intro glad
  have less := crossed _ _ _ ((order _ _).mp glad)
  have top : power (finish p) ≤ power 0 := Nat.le_of_not_gt fun over =>
    Nat.not_lt_zero _ (crossed _ _ _ ((order _ _).mp over))
  exact ⟨(p.pictured.body.direction _).2.1.mpr less,
    ⟨Nat.lt_of_lt_of_le glad top,by omega,order _ _⟩,
    painIff p block,stoppedIff p block,openLoss p block less,shut p block⟩

end Ethica.Proofs.III
