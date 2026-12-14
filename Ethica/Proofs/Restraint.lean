import Ethica.Proofs.Peril
import Ethica.Proofs.Strength

namespace Ethica.Proofs.III

open PartIII Affect Recruitment

variable {X F M : Type}

/-- Two images in the same subject. The first presents a person.
The second presents a possible consequence for the agent of one
specified act concerning that person. -/
structure Dilemma (X F : Type) where
  c : Scene X
  danger : Scene X
  same : danger.a = c.a
  subject : HEq danger.viewer.body c.viewer.body
  together : danger.time = c.time
  act : Means c
  waitFor : Means danger
  actBack : act.analyzed
  waitBack : waitFor.analyzed
  risk : Peril danger
  specified : ∀ b u, act.serves b u → HEq u risk.cue
  distinct : ∀ u, waitFor.serves false u → u ≠ risk.cue
  recipient : Disposition F
  effect : risk.World → F → Prop

namespace Dilemma

variable (q : Dilemma X F)

def attitude (b : Bool) :=
  (q.c.attitude (q.c.option true)).attachment q.c.object b ()

def prospects (_ : q.c.a.Entity) (w : q.risk.World) := q.risk.possible w

def aims (b : Bool) :=
  q.act.aims b q.prospects (fun w => approves b (q.recipient.change (q.effect w)))

/-- With the contemplated act, can the recipient make a number
of distinct modifications impossible without it, or conversely? -/
def alters (b : Bool) := ∀ w, q.risk.possible w →
  let before := q.recipient.available (fun _ => False)
  let after := q.recipient.available (q.effect w)
  ∃ k, if b then Fits after k ∧ ¬ Fits before k else Fits before k ∧ ¬ Fits after k

theorem effectIff (b : Bool) :
    q.alters b ↔ ∀ w, q.risk.possible w → approves b (q.recipient.change (q.effect w)) := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  have change := q.recipient.direction (q.effect w)
  cases b <;> simp only [approves,ite_true,Bool.false_eq_true,ite_false,change.1,
    change.2.1,Disposition.test]
  · exact ⟨by rintro ⟨_,_,_⟩; omega,fun h => ⟨_,Nat.le_refl _,Nat.not_le_of_lt h⟩⟩
  · exact ⟨by rintro ⟨_,_,_⟩; omega,fun h => ⟨_,Nat.le_refl _,Nat.not_le_of_lt h⟩⟩

theorem impulse (b : Bool) (prior : q.attitude b) (relief : b = false → q.c.restores) :
    0 < q.c.magnitude b (q.c.option true) ∧ q.c.motive b := by
  cases b
  · have hate : (q.c.attitude (q.c.option true)).hate q.c.object () := prior
    obtain ⟨_,_,_,ext,_⟩ := hate.2
    exact ⟨hate.1,(q.c.attitudeIff _ ext).2.mp hate,relief rfl⟩
  · have love : (q.c.attitude (q.c.option true)).love q.c.object () := prior
    obtain ⟨_,_,_,ext,_⟩ := love.2
    exact ⟨love.1,(q.c.attitudeIff _ ext).1.mp love⟩

/-- Excluding a painful image can leave the other person unharmed.
The further inference is tested against all compatible forecasts. -/
theorem attempt (b : Bool) (prior : q.attitude b) (relief : b = false → q.c.restores)
    (path : q.act.imagined b) :
    (if b then q.c.affirms else q.c.denies) ∧ q.act.tries b ∧ (q.aims b ↔ q.alters b) := by
  obtain ⟨mental,act⟩ := representedMeans q.act q.actBack b (q.impulse b prior relief).2 path
  refine ⟨mental,act,?_⟩
  rw [q.effectIff]
  exact ⟨fun ⟨_,_,_,_,result⟩ => result,fun all =>
    q.act.aimsAt act _ _ (fun _ _ => ⟨q.risk.here,rfl⟩) (fun _ _ => all)⟩

def holds := q.risk.restraint q.waitFor
def deter := q.risk.fear ∧ q.risk.escape q.waitFor

/-- One and the same operation is available now, distinct from
the contemplated act, safe in every compatible case and better
than proceeding in at least one. -/
theorem safeguards (restore : q.danger.restores) (stop : q.holds) :
    ∃ u, q.waitFor.begins false u ∧ u ≠ q.risk.cue ∧
      (∀ w, q.risk.possible w → q.c.a.mind q.c.a.neutral ≤ q.c.a.mind (q.risk.instead u w)) ∧
      ∃ w, q.risk.possible w ∧ q.c.a.mind (q.risk.proceed w) < q.c.a.mind (q.risk.instead u w) := by
  obtain ⟨u,start,safe,better⟩ := (q.risk.prevention _ q.waitBack restore stop.1).mp stop
  rw [q.same] at safe better
  exact ⟨u,start,q.distinct u start.1,safe,better⟩

def active (b choice : Bool) := if choice then q.aims b else q.holds

/-- Weak victory allows a tie. Both strengths are evaluated
before the outcome of the contemplated act is known. -/
def prevails (b : Bool) (n m : Nat) (choice : Bool) :=
  q.active b choice ∧ ∀ alt, q.active b alt →
    (if alt then n else m) ≤ (if choice then n else m)

theorem rivalry (b : Bool) (intent : q.aims b) (restore : q.danger.restores) (n m : Nat) :
    (q.prevails b n m true ↔ (q.deter → m ≤ n)) ∧
    (q.prevails b n m false ↔ q.deter ∧ n ≤ m) := by
  have stop : q.holds ↔ q.deter := q.risk.restraintIff _ q.waitBack restore
  constructor
  · refine ⟨fun win h => win.2 false (stop.mpr h),fun h => ⟨intent,?_⟩⟩
    rintro (_|_) active
    · exact h (stop.mp active)
    · exact Nat.le_refl _
  · refine ⟨fun win => ⟨stop.mp win.1,win.2 true intent⟩,fun ⟨h,le⟩ => ⟨stop.mpr h,?_⟩⟩
    rintro (_|_) _
    · exact Nat.le_refl _
    · exact le

theorem painful (damage : q.danger.loss) :
    0 < q.c.magnitude false (q.danger.option true) := by
  have down : q.danger.a.mind (q.danger.option true) <
      q.danger.a.mind q.danger.a.neutral := (parallelScales _ _ _).1.mp damage
  rw [q.same] at down
  exact Nat.sub_pos_of_lt down

def motiveSize (b : Bool) := span q.c b (q.c.option true)
def cost := span q.c false (q.danger.option true)

end Dilemma

/-- III.39. The hostile comparison uses III.37 for two losses.
With distinct useful responses, either attitude admits an exact
test in units of changed capacity. -/
theorem dilemmaRestraint (q : Dilemma X F) (b : Bool) (prior : q.attitude b)
    (relief : q.c.restores) (path : q.act.imagined b) (damage : q.danger.loss)
    (restore : q.danger.restores) (r : Recruitment q.c M) {p : I.Production q.c.a.frame}
    (laws : Embodiment r.life r.order p) :
    (if b then q.c.affirms else q.c.denies) ∧ q.act.tries b ∧
    (q.aims b ↔ q.alters b) ∧ (q.holds ↔ q.deter) ∧
    ∃ n m, Capacity (r.engaged b (q.c.option true)) n ∧
      Capacity (r.engaged false (q.danger.option true)) m ∧
      (q.alters b →
        (q.prevails b n m true ↔ (q.deter → m ≤ n)) ∧
        (q.prevails b n m false ↔ q.deter ∧ n ≤ m) ∧
        (b = false → q.c.magnitude false (q.c.option true) <
          q.c.magnitude false (q.danger.option true) →
          (¬ q.prevails b n m true ↔
            q.deter ∧ r.fresh false (q.c.option true) (q.danger.option true))) ∧
        (r.separate b (q.c.option true) → r.separate false (q.danger.option true) →
          n = q.motiveSize b ∧ m = q.cost ∧
          (¬ q.prevails b n m true ↔ q.deter ∧ q.motiveSize b < q.cost))) := by
  obtain ⟨mental,effort,criterion⟩ := q.attempt b prior (fun _ => relief) path
  obtain ⟨n,first⟩ := r.finite laws b (q.c.option true)
  obtain ⟨m,second⟩ := r.finite laws false (q.danger.option true)
  refine ⟨mental,effort,criterion,q.risk.restraintIff _ q.waitBack restore,n,m,first,second,?_⟩
  intro effect
  obtain ⟨yes,no⟩ := q.rivalry b (criterion.mpr effect) restore n m
  have beaten : ¬ q.prevails b n m true ↔ q.deter ∧ n < m := by
    rw [yes]
    exact ⟨fun defeat => ⟨Classical.byContradiction fun h => defeat fun d => (h d).elim,
      Nat.lt_of_not_ge fun le => defeat fun _ => le⟩,
      fun ⟨fear,more⟩ win => Nat.not_le_of_lt more (win fear)⟩
  have felt := (q.impulse b prior (fun _ => relief)).1
  refine ⟨yes,no,?_,?_⟩
  · rintro rfl more
    rw [beaten,(recruitmentCount r laws false _ _ felt more (fun _ => relief) first second).2]
  · intro left right
    have a := r.measure laws b _ felt (fun _ => relief) left
    have z := r.measure laws false _ (q.painful damage) (fun _ => relief) right
    have lo : n = q.motiveSize b := Nat.le_antisymm (a.2 _ first.1) (first.2 _ a.1)
    have hi : m = q.cost := Nat.le_antisymm (z.2 _ second.1) (second.2 _ z.1)
    exact ⟨lo,hi,by rw [beaten,lo,hi]⟩

/-- Equal changes one step above and below every interior baseline
are enough to force a constant increment on the whole scale. -/
def balancedSteps (P : Nat → Nat) := ∀ i, P (i+2) - P (i+1) = P (i+1) - P i

theorem balancedIff (P : Nat → Nat) (strict : ∀ i j, i < j → P i < P j) :
    balancedSteps P ↔ ∃ k, 0 < k ∧ ∀ i, P i = P 0 + k*i := by
  constructor
  · intro matchSteps
    let k := P 1 - P 0
    have step (i : Nat) : P (i+1) - P i = k := by
      induction i with
      | zero => rfl
      | succ i ih => exact (matchSteps i).trans ih
    refine ⟨k,Nat.sub_pos_of_lt (strict _ _ Nat.zero_lt_one),fun i => ?_⟩
    induction i with
    | zero => simp
    | succ i ih =>
      have add := step i
      have higher := strict i (i+1) (Nat.lt_succ_self i)
      rw [Nat.mul_succ]
      omega
  · rintro ⟨k,_,affine⟩ i
    rw [affine (i+2),affine (i+1),affine i,Nat.mul_succ,Nat.mul_succ]
    omega

namespace Dilemma

variable (q : Dilemma X F)

def greater (b : Bool) :=
  q.c.magnitude b (q.c.option true) < q.c.magnitude false (q.danger.option true)

theorem calibration (b : Bool) (prior : q.attitude b) (damage : q.danger.loss)
    (equalUnits : b = true → balancedSteps q.c.a.mental) :
    q.greater b ↔ q.motiveSize b < q.cost := by
  have same (x) : q.c.a.mind x = q.c.a.mental (q.c.a.events x) := by
    have eq := equalCapacity q.c.a.ground _ (q.c.a.reports x)
      (q.c.a.countBody x) (q.c.a.countMind x)
    rw [Measures.mind,eq]
  have loss := q.painful damage
  cases b with
  | false =>
    have pain : 0 < q.c.magnitude false (q.c.option true) := prior.1
    have order (x y) := scaleComparison q.c.a.mindScale (q.c.a.events x) (q.c.a.events y)
    have first := order (q.c.option true) q.c.a.neutral
    have last := order (q.danger.option true) q.c.a.neutral
    have compare := order (q.danger.option true) (q.c.option true)
    simp only [greater,Scene.magnitude,Scene.transition,same,motiveSize,cost,span,
      Bool.false_eq_true,ite_false] at pain loss ⊢
    omega
  | true =>
    obtain ⟨k,positive,linear⟩ := (balancedIff _ q.c.a.mindScale).mp (equalUnits rfl)
    have units (x y) : q.c.a.mind x - q.c.a.mind y = k * (q.c.a.events x - q.c.a.events y) := by
      rw [same,same,linear (q.c.a.events x),linear (q.c.a.events y),
        Nat.add_sub_add_left,Nat.mul_sub]
    simp only [greater,Scene.magnitude,Scene.transition,units,motiveSize,cost,span,
      ite_true,Bool.false_eq_true,ite_false,Nat.mul_lt_mul_left positive]

/-- A greater feared loss defeats the project exactly when restraint
is favored by the forecast. Comparing two losses requires only ordinal
power. A gain and a loss require a comparison across signs. -/
theorem deterrence (b : Bool) (prior : q.attitude b) (relief : q.c.restores)
    (path : q.act.imagined b) (effect : q.alters b) (damage : q.danger.loss)
    (restore : q.danger.restores) (r : Recruitment q.c M) {p : I.Production q.c.a.frame}
    (laws : Embodiment r.life r.order p)
    (left : r.separate b (q.c.option true)) (right : r.separate false (q.danger.option true))
    (equalUnits : b = true → balancedSteps q.c.a.mental) :
    q.aims b ∧ (¬ q.prevails b (q.motiveSize b) q.cost true ↔ q.deter ∧ q.greater b) ∧
      (q.deter → q.greater b → q.prevails b (q.motiveSize b) q.cost false) := by
  obtain ⟨_,_,aim,_,n,m,_,_,test⟩ := dilemmaRestraint q b prior relief path damage restore r laws
  obtain ⟨_,stop,_,measure⟩ := test effect
  obtain ⟨a,z,defeat⟩ := measure left right
  rw [a,z] at defeat stop
  rw [q.calibration b prior damage equalUnits]
  exact ⟨aim.mpr effect,defeat,fun fear more => stop.mpr ⟨fear,Nat.le_of_lt more⟩⟩

end Dilemma

end Ethica.Proofs.III
