import Ethica.Proofs.OppositionTests
import Ethica.Proofs.EchoTests

namespace Ethica.Proofs.IV.OppositionTests

open PartIII PartIV Affect III.ImitationTests III.StrivingTests III.EndeavourTests

def plan (friendly : Bool) (amount danger : Nat) : Occasion Choice friendly amount where
  choices := conflict
  care := 1
  positiveCare := Nat.zero_lt_one
  risk := danger
  responds _ := gain
  route := available false true
  expects _ a := a = if friendly then positive amount else negative amount
  possible _ _ := ⟨_,rfl⟩
  prospect _ _ _ eq := eq
  canRefrain _ := credible

def memory (a : Affect) : III.Encounter Nat Unit where
  seen t x := t = 0 ∧ x = 0
  feature _ _ := True
  felt t b := t = 0 ∧ b = a
  credits _ _ b := b = a

theorem assigned (a : Affect) : (memory a).assigns 1 := by
  intro x b arose
  obtain ⟨_,_,_,_,_,given,_⟩ := (III.Encounter.evokesIff _ _ _ _).mp arose
  exact given.2

theorem injury {x y : Nat} (diff : x ≠ y) (n risk : Nat) :
    representsInjury living x y (plan false n risk) :=
  fun _ _ _ _ _ => ⟨y,(x,none),y,rfl,⟨rfl,rfl⟩,diff⟩

theorem restrained :
    (memory (negative 1)).hate 1 1 ∧ (plan false 1 2).aims ∧
    ¬ (plan false 1 2).prevails ∧ ¬ Compatible contest 2 1 ∧ ¬ Compatible contest 1 2 := by
  have fight := returnAttack (memory (negative 1)) (t := 0) (first := 0) (peter := 1) (paul := 2)
    (f := ()) (a := negative 1) Nat.zero_lt_one ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    Nat.zero_lt_one Nat.zero_ne_one ⟨trivial,trivial⟩ (assigned _ 1 _)
    (sample false) (sampleObserved false) (III.Testimony.alone _ (by decide))
    (fun _ _ => Or.inl trivial) (III.Testimony.unprompted _)
    (plan false 1 2) (plan false _ 0)
  exact ⟨fight.2.1,fight.2.2.2.1,
    fun wins => (by decide : ¬ 2 ≤ 1*1) (((plan false 1 2).attempt Nat.zero_lt_one).2.mp wins),
    fight.2.2.2.2.2 living complete laws.lift (injury (by decide) _ _) (injury (by decide) _ _)⟩

/-- Paul and both messengers can receive blame. The argument for
opposition requires the return of hatred, even when shared. -/
theorem sharedBlame :
    let d := III.EchoTests.both false
    let r := III.EchoTests.reports false true
    let reply := III.withCauses d.response r.names
    ¬ III.soleSource r.names 1 ∧ reply.hate 1 () ∧ reply.hate 2 () ∧ reply.hate 3 () ∧
      ¬ Compatible contest 1 0 ∧ ¬ Compatible contest 0 1 := by
  intro d r reply
  let a := d.observed
  have sign := ((III.withCausesIff _ _ _ false).mp (III.EchoTests.incoming false)).1
  have pain : avoids a := (d.depicted.direction _).2.2.2.mp sign
  let e : III.Encounter Nat Unit := { memory a with seen t x := t = 0 ∧ x = 2 }
  have credit : e.evokes 1 0 a → e.credits 1 0 a := fun _ => rfl
  have heard := III.EchoTests.twoMessengers false
  have fight := returnAttack e (t := 0) (first := 2) (peter := 0) (paul := 1)
    (f := ()) (a := a) Nat.zero_lt_one ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    pain (by decide) ⟨trivial,trivial⟩ credit d rfl r
    (r.directView heard.2.1) heard.1 (plan false _ 0) (plan false _ 0)
  exact ⟨heard.2.2.2.1,fight.2.2.1,heard.2.2.2.2.2.2.1,heard.2.2.2.2.2.2.2,
    fight.2.2.2.2.2 living complete laws.lift (injury (by decide) _ _) (injury (by decide) _ _)⟩

theorem mixed : let a : Affect := ⟨2,1⟩
    (memory a).hate 0 0 ∧ seeks a ∧ ¬ goodInItself a ∧ (plan false 1 0).aims := by
  intro a
  have hate : (memory a).hate 0 0 :=
    ⟨a,Or.inl ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,rfl,Nat.zero_lt_one⟩
  obtain ⟨b,_,credit,harm,_,act⟩ := mixedHatred _ _ _ hate
  change b = a at credit
  subst b
  exact ⟨hate,(by decide : 1 < 2),harm,(act (plan false 1 0)).1⟩

theorem insufficient : let a := negative 2
    generous a 1 (positive 1) ∧ (plan true 1 0).aims ∧
    worth a < worth (a.add (positive 1)) ∧ ¬ seeks (a.add (positive 1)) ∧
    seeks (a.add (positive 3)) := by
  intro a
  have chosen := (selection a (positive 1) 1).mpr rfl
  have help := (helpfulChoice a (by decide : 0 < 2) Nat.zero_lt_one (plan true 1 0)).2.1 _ chosen
  have more := (helpfulChoice a (by decide : 0 < 2) (by decide : 0 < 3) (plan true 3 0)).2.1
    (positive 3) ((selection _ _ _).mpr rfl)
  exact ⟨chosen,help.2.1,help.2.2.1,fun warm =>
    (by decide : ¬ 2-0 < 1) (help.2.2.2.1.mp warm),more.2.2.2.1.mpr (by decide)⟩

def charged (help : Bool) :=
  if help then worth ((negative 2).add (positive 1)) - 2 else worth (negative 2)

theorem privateCost : choice charged false true false ∧ ¬ choice charged false true true := by
  have h := chooseLarger charged (low := true) (high := false) (by decide)
  exact ⟨(h _).mpr rfl,fun chosen => (by decide : true ≠ false) ((h _).mp chosen)⟩

theorem equalValues (value : Bool → Int) (equal : value false = value true) (x : Bool) :
    choice value true false x := by
  refine ⟨by cases x <;> simp,fun y _ more => ?_⟩
  have lt := (expands _ _).mp more
  cases x <;> cases y <;> simp [equal] at lt

def exactValue : II.Judgment Int Int Int := ⟨id,id,id,fun s => ⟨s,rfl,rfl⟩⟩

theorem delayed (n : Nat) :
    let value := fun future : Bool => if future then Appraises exactValue (fun _ => 2) n else 1
    choice value true false true ∧ choice (fun b => -value b) false true false := by
  have h := (p66 exactValue ⟨id,fun _ => rfl⟩ (fun _ => 2) (fun _ => 1)
    (fun _ => rfl) (by decide) n).2
  exact ⟨(h true).1.mpr rfl,(h false).2.mpr rfl⟩

noncomputable def repay : Return Choice Bool where
  image := sample true
  welcome := (III.withCausesIff _ _ _ true).mpr
    ⟨by rw [sampleObserved]; exact Nat.zero_lt_one,rfl⟩
  account := III.Testimony.alone _ Bool.false_ne_true
  clear _ _ := Or.inl trivial
  unearned := III.Testimony.unprompted _
  size _ := 1
  proportional _ := by rw [sampleResponse]; rfl
  opportunity _ := plan true 1 0

def matchesNeed (s v : Bool) : Nat := if v = s then 1 else 0

theorem service :
    grateful repay clear matchesNeed ∧ ¬ grateful repay (guess false) matchesNeed ∧
    grateful repay (guess false) (fun _ _ => 1) ∧ ¬ III.Active (guess false) := by
  have fit : ∀ s, Best (matchesNeed s) (clear.reality s) := by
    intro s v
    simp [matchesNeed,clear]
    split <;> decide
  have unique : ∀ s x y, Best (matchesNeed s) x → Best (matchesNeed s) y → x = y := by
    intro s x y first second
    have a := first s
    have b := second s
    cases s <;> cases x <;> cases y <;> simp [matchesNeed] at *
  have pair := (p71 repay repay clear (guess false) rfl matchesNeed fit unique).2
  have active : III.Active clear := ⟨id,fun _ => rfl⟩
  have best := ((p71 repay repay clear clear rfl matchesNeed fit unique).2.mpr ⟨active,active⟩).1
  have wrong : ¬ III.Active (guess false) := fun yes =>
    coincidence.2.2.1 (((commonTask (guess false) clear rfl).2 active).mpr yes)
  exact ⟨best,fun other => wrong (pair.mp ⟨best,other⟩).2,
    fun _ => ⟨(returns _ _).2,fun _ => Nat.le_refl _⟩,wrong⟩

theorem temptation :
    ¬ mutualRule 3 1 false ∧ choice (fun mine => proceeds 3 1 mine true) false true false ∧
    deceit true false ∧ mutualRule 1 1 false := by
  have rule := p72 3 1 (by decide)
  obtain ⟨best,fraud⟩ := rule.2.2 Nat.zero_lt_one
  exact ⟨fun h => rule.2.1 _ _ h fraud,best,fraud,
    equalValues (fun b => proceeds 1 1 b b) (by decide) false⟩

end Ethica.Proofs.IV.OppositionTests
