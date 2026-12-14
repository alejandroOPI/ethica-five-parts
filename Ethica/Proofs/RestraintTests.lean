import Ethica.Proofs.Helping
import Ethica.Proofs.StrengthTests

namespace Ethica.Proofs.III.RestraintTests

open PartIII Affect StrengthTests StrivingTests ImitationTests EndeavourTests Recruitment

noncomputable section

/-- A gain or loss of two levels. The feared injury costs three.
All forecasts use the same subject with three neutral capacities. -/
def person (b : Bool) : Scene Nat := { trial 3 with
  option x := if x then (if b then 5 else 1) else 3
  different := by cases b <;> decide }

def danger : Scene Nat := { trial 3 with
  option x := if x then 0 else 3
  different := by decide }

/-- There are two ways to refrain. Under uncertainty, each
works in one of the two indistinguishable worlds. -/
def alarm (uncertain : Bool) : Peril danger where
  World := Bool
  Report := Unit
  j := ⟨fun _ => (),id,fun _ => true,fun _ => ⟨true,rfl,rfl⟩⟩
  here := true
  cue := (2 : Nat)
  date := 1
  now := 1
  record t z := t = 0 ∧ (z = .inl (2 : Nat) ∨ z = .inr (1,negative 3))
  instead u w := if uncertain = true ∧ ¬ Nat.beq u (if w then 3 else 4) = true then 0 else 3

def caseOf (b changes uncertain : Bool) : Dilemma Nat Unit where
  c := person b
  danger := danger
  same := rfl
  subject := HEq.rfl
  together := rfl
  act := ⟨fun _ u => u = (2 : Nat)⟩
  waitFor := ⟨fun _ u => u = (3 : Nat) ∨ u = (4 : Nat)⟩
  actBack := back.onTargets _
  waitBack := back.onTargets _
  risk := alarm uncertain
  specified := by rintro _ _ rfl; exact HEq.rfl
  distinct := by rintro _ (rfl|rfl) <;> change (_ : Nat) ≠ 2 <;> decide
  recipient := body b
  effect _ _ := changes = true

variable (b changes uncertain : Bool)

theorem prior : (caseOf b changes uncertain).attitude b := by
  have external : (person b).object ≠ (person b).viewer.body := by change (3 : Nat) ≠ 1; decide
  have paired := (person b).attitudeIff ((person b).option true) external
  cases b
  · exact paired.2.mpr (by change 2 < 6; decide)
  · exact paired.1.mpr (by change 6 < 10; decide)

theorem way : (caseOf b changes uncertain).act.imagined b := by
  let q := caseOf b changes uncertain
  exact (q.act.routeIff q.actBack b).mpr ⟨(2 : Nat),rfl,back 1 2 (Or.inr (by decide))⟩

theorem other : (caseOf b true uncertain).alters b := by
  rw [Dilemma.effectIff]
  intro w _
  change approves b ((body b).change (fun _ => true = true))
  rw [changeAt b (fun _ => true = true) rfl]
  cases b <;> exact Nat.zero_lt_one

theorem damage : danger.loss := by change 0 < 6; decide

theorem doubt : (alarm uncertain).fear := by
  refine (Peril.fearIff _).mpr ⟨by change (0 : Int) < 1; decide,damage,?_,?_⟩
  · exact ⟨0,Nat.zero_lt_one,⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩
  · exact ⟨false,⟨false,rfl,rfl⟩,Bool.false_ne_true⟩

theorem routes (x : Nat) (ok : x = 3 ∨ x = 4) :
    (caseOf b changes uncertain).waitFor.pictures false x := by
  let q := caseOf b changes uncertain
  exact (q.waitFor.pictureIff q.waitBack _ _).mpr ⟨ok,back 1 x (Or.inr (by omega))⟩

theorem secure : (caseOf b changes false).deter := by
  refine ⟨doubt false,(3 : Nat),routes _ _ _ _ (Or.inl rfl),fun w _ => ?_⟩
  change Bool at w
  cases w <;> exact Nat.le_refl 6

def responses (b : Bool) (assign : Nat → Nat) : Recruitment (person b) Claim where
  State := Nat
  History := Bool
  Rule := Nat
  Nature := Nat
  world := contest
  life := living
  order := I.Witness.order
  dynamics := play
  setting t i := some (StrengthTests.partner t (assign i))
  serves t a := ∃ i, a.2 = some (StrengthTests.partner t i)

theorem sensitive (t : Bool) (x : Nat) : (responses b id).separate t x := by
  refine ⟨fun i _ => ⟨i,rfl⟩,fun i j _ _ eq => ?_⟩
  have same : StrengthTests.partner t i = StrengthTests.partner t j := Option.some.inj (congrArg Prod.snd eq)
  cases t <;> simp [StrengthTests.partner] at same <;> omega

theorem units : balancedSteps (person b).a.mental := by
  intro i
  change i+2+4 - (i+1+4) = i+1+4 - (i+4)
  omega

theorem defeated :
    let q := caseOf b true false
    q.aims b ∧ q.holds ∧ q.greater b ∧ ¬ q.prevails b 2 3 true ∧ q.prevails b 2 3 false := by
  intro q
  have h := q.deterrence b (prior _ _ _) (Or.inl rfl) (way _ _ _) (other _ _)
    damage (Or.inl rfl) (responses b id) laws (sensitive _ _ _) (sensitive _ _ _) (fun _ => units b)
  have risk : q.greater b := by
    cases b <;> change 2 < 3 <;> decide
  have size : q.motiveSize b = 2 := by cases b <;> rfl
  rw [size] at h
  exact ⟨h.1,(q.risk.restraintIff _ q.waitBack (Or.inl rfl)).mpr (secure _ _),
    risk,h.2.1.mpr ⟨secure _ _,risk⟩,h.2.2 (secure _ _) risk⟩

/-- Exclusion is sought even when it merely ends contact and
the other person's repertoire is left completely intact. -/
theorem departure :
    let q := caseOf false false false
    q.attitude false ∧ q.c.denies ∧ q.act.tries false ∧ ¬ q.aims false := by
  intro q
  have h := q.attempt false (prior _ _ _) (fun _ => Or.inl rfl) (way _ _ _)
  refine ⟨prior _ _ _,h.1,h.2.1,fun aims => ?_⟩
  have harm := (q.effectIff false).mp (h.2.2.mp aims) q.risk.here rfl
  change avoids ((body false).change (fun _ => false = true)) at harm
  simp [body,Disposition.change,avoids] at harm

/-- Each report-compatible future admits a safe alternative, yet
neither of the two alternatives can be chosen on this information. -/
theorem noCommonChoice :
    let q := caseOf b true true
    q.risk.fear ∧ q.risk.locallySafe q.waitFor ∧ ¬ q.risk.escape q.waitFor ∧
    ¬ q.holds ∧ q.prevails b 2 3 true ∧ ¬ q.prevails b 2 3 false := by
  intro q
  have each : q.risk.locallySafe q.waitFor := by
    intro w _
    change Bool at w
    cases w
    · exact ⟨(4 : Nat),routes _ _ _ _ (Or.inr rfl),Nat.le_refl 6⟩
    · exact ⟨(3 : Nat),routes _ _ _ _ (Or.inl rfl),Nat.le_refl 6⟩
  have none : ¬ q.risk.escape q.waitFor := by
    rintro ⟨u,route,plan⟩
    have choices : u = (3 : Nat) ∨ u = (4 : Nat) := route.1
    rcases choices with rfl|rfl
    · exact (by decide : ¬ 6 ≤ 0) (plan false rfl)
    · exact (by decide : ¬ 6 ≤ 0) (plan true rfl)
  have blocked : ¬ q.deter := fun h => none h.2
  have act := (q.attempt b (prior _ _ _) (fun _ => Or.inl rfl) (way _ _ _)).2.2.mpr (other _ _)
  have wins := q.rivalry b act (Or.inl rfl) 2 3
  exact ⟨doubt true,each,none,mt (q.risk.restraintIff _ q.waitBack (Or.inl rfl)).mp blocked,
    wins.1.mpr (fun h => (blocked h).elim),fun win => blocked (wins.2.mp win).1⟩

/-- One response to every loss. With no fresh act, III.37 yields
only a tie, even for a greater injury and a known way out. -/
theorem collision :
    let q := caseOf false true false
    let r := responses false (fun _ => 1)
    q.deter ∧ q.greater false ∧ q.aims false ∧ q.holds ∧
    ∃ n, Capacity (r.engaged false 1) n ∧ Capacity (r.engaged false 0) n ∧
      q.prevails false n n true ∧ q.prevails false n n false := by
  intro q r
  have harm : q.alters false := other _ _
  have alarmed : q.deter := secure _ _
  have risk : q.greater false := by change 2 < 3; decide
  obtain ⟨_,_,aim,stop,n,m,lo,hi,rule⟩ := dilemmaRestraint q false (prior _ _ _) (Or.inl rfl) (way _ _ _)
    damage (Or.inl rfl) r laws
  obtain ⟨yes,no,limit,_⟩ := rule harm
  have win : q.prevails false n m true := by
    apply Classical.byContradiction
    intro defeat
    obtain ⟨i,_,_,_,unique⟩ := ((limit rfl risk).mp defeat).2
    apply unique 2 _ rfl
    rw [Scene.affectedIff]
    exact ⟨Nat.lt_succ_self 1,by change 2 ≤ 3; decide⟩
  have weak := (recruitmentCount r laws false _ _ (show 0 < q.c.magnitude false (q.c.option true) from
    (prior false true false).1) risk (fun _ => Or.inl rfl) lo hi).1
  have tie := Nat.le_antisymm weak (yes.mp win alarmed)
  subst m
  exact ⟨alarmed,risk,aim.mpr harm,stop.mpr alarmed,n,lo,hi,win,no.mpr ⟨alarmed,Nat.le_refl _⟩⟩

/-- Same agent, same helpful act, same avoidable danger. Weighing
each response when it begins changes which effort wins. -/
theorem advantage :
    let q := caseOf true true false
    q.deter ∧ q.greater true ∧ ¬ q.prevails true 2 3 true ∧
    work q.c true (q.motiveSize true) = 17 ∧ work q.c false q.cost = 15 ∧
    q.prevails true (work q.c true (q.motiveSize true)) (work q.c false q.cost) true ∧
    ¬ q.prevails true (work q.c true (q.motiveSize true)) (work q.c false q.cost) false := by
  intro q
  have compare := IV.helping q (prior _ _ _) (way _ _ _) (other _ _) (Or.inl rfl)
    (secure _ _) rfl
  have wins : q.prevails true 17 15 true := by
    apply Classical.byContradiction
    intro lost
    exact (by decide : ¬ 6 < 4) (compare.2.2.mp lost)
  have h := defeated true
  exact ⟨secure _ _,h.2.2.1,h.2.2.2.1,rfl,rfl,wins,fun no =>
    (by decide : ¬ 17 ≤ 15) (no.2 true h.1)⟩

/-- Below neutral each step costs four. Above neutral each step
adds one. The same increasing scale applies to both images. -/
def uneven : Appraisal Nat := { (trial 3).a with
  mental i := i + 3 * min i 3 + 4
  mindScale := by intros; omega
  prefers := by
    intro x y le more
    change 3 ≤ x at le
    change 3 ≤ y
    change x + 3 * min x 3 + 4 < y + 3 * min y 3 + 4 at more
    omega }

def steep : Scene Nat := { danger with
  a := uneven
  option x := if x then 2 else 3
  different := by decide }

def warning : Peril steep := { alarm false with
  record := fun t z => t = 0 ∧ (z = .inl (2 : Nat) ∨ z = .inr (1,negative 4)) }

def asymmetry : Dilemma Nat Unit := by
  refine {
    c := { person true with a := uneven }
    danger := steep
    same := rfl
    subject := HEq.rfl
    together := rfl
    act := ⟨fun _ u => u = (2 : Nat)⟩
    waitFor := ⟨fun _ u => u = (3 : Nat) ∨ u = (4 : Nat)⟩
    actBack := back.onTargets _
    waitBack := back.onTargets _
    risk := warning
    specified := by rintro _ _ rfl; exact HEq.rfl
    distinct := by rintro _ (rfl|rfl) <;> change (_ : Nat) ≠ 2 <;> decide
    recipient := body true
    effect := fun _ _ => true = true }

def asymmetricActs : Recruitment asymmetry.c Claim := { responses true id with }

theorem differentUnits :
    let q := asymmetry
    q.aims true ∧ q.deter ∧ q.greater true ∧ ¬ balancedSteps q.c.a.mental ∧
    Capacity (asymmetricActs.engaged true 5) 2 ∧ Capacity (asymmetricActs.engaged false 2) 1 ∧
    q.prevails true 2 1 true ∧ ¬ q.prevails true 2 1 false := by
  intro q
  have love : q.attitude true :=
    (q.c.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).1.mpr (by change 6 < 10; decide)
  have loss : steep.loss := by change 4 < 6; decide
  have prevent : q.deter := by
    refine ⟨warning.fearIff.mpr ⟨by change (0 : Int) < 1; decide,loss,?_,?_⟩,
      (3 : Nat),routes true true false 3 (Or.inl rfl),?_⟩
    · exact ⟨0,Nat.zero_lt_one,⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩
    · exact ⟨false,⟨false,rfl,rfl⟩,Bool.false_ne_true⟩
    · intro w _
      change Bool at w
      cases w <;> exact Nat.le_refl 6
  obtain ⟨_,_,aim,_,n,m,first,second,rule⟩ := dilemmaRestraint q true love (Or.inl rfl)
    (way true true false) loss (Or.inl rfl) asymmetricActs laws
  have helps : q.alters true := other true false
  obtain ⟨yes,no,_,separate⟩ := rule helps
  obtain ⟨a,b,_⟩ := separate (sensitive true true 5) (sensitive true false 2)
  change n = 2 at a
  change m = 1 at b
  subst n m
  exact ⟨aim.mpr helps,prevent,by change 2 < 4; decide,
    fun equal => (by decide : ¬ 1 = 4) (equal 2),first,second,
    yes.mpr (fun _ => by decide),fun win => (by decide : ¬ 2 ≤ 1) (no.mp win).2⟩

end
end Ethica.Proofs.III.RestraintTests
