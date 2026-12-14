import Ethica.Proofs.Rupture
import Ethica.Proofs.GiftTests
import Ethica.Proofs.OutlookLimits

namespace Ethica.Proofs.III.RuptureTests

open V PartIII Affect CapacityTests EndeavourTests ImitationTests OutlookTests

noncomputable section

/-- The ordinary injury can leave just movement four available in
place of movement two. Its effect on the count is unchanged. -/
def substitute : II.Mind presentation := { observer with
  event x e := e = x + 3
  sees y := y = presentation.idea 4
  localize := by rintro e rfl _; rfl
  occurrence _ _ _ := Or.inr rfl
  discriminate := by
    intro x ne
    refine ⟨x+3,rfl,fun h => ne ?_⟩
    change x = 1
    change 3*(x+3)+3 = 3*4+3 at h
    omega }

def repertoire (mask : Bool) : Measures Nat := { expanding with
  observer n := if mask = true ∧ n = 1 then substitute else observerAt n
  reports := by
    intro n
    by_cases h : mask = true ∧ n = 1 <;> simp only [h]
    · rintro _ rfl
      exact ⟨rfl,rfl⟩
    · exact expanding.reports n
  countBody := by
    intro n
    by_cases h : mask = true ∧ n = 1 <;> simp only [h]
    · exact single (4 : Nat) rfl (fun _ h => h)
    · exact expanding.countBody n
  countMind := by
    intro n
    by_cases h : mask = true ∧ n = 1 <;> simp only [h]
    · exact single (presentation.idea 4) rfl (fun _ h => h)
    · exact expanding.countMind n }

def history (mask : Bool) (n : Nat) : Scene Nat := { good with
  a := {
    toMeasures := repertoire mask
    neutral := 2
    effort x := 2 ≤ x
    baseline := Nat.le_refl _
    prefers := by
      intro x y le up
      change x+4 < y+4 at up
      omega }
  sameBody := by
    intro x
    change (if mask = true ∧ x = 1 then substitute else observerAt x).body = 1
    split <;> rfl
  option b := if b then n+3 else 2
  different := by simp }

theorem movements (mask : Bool) (n k u : Nat) :
    (history mask n).activity k u ↔ if mask = true ∧ k = 1 then u = 4
      else 2 ≤ u ∧ u < k+2 := by
  change (if mask = true ∧ k = 1 then substitute else observerAt k).event
    (if mask = true ∧ k = 1 then substitute else observerAt k).body u ↔ _
  split
  · exact Iff.rfl
  change ((1 = 1 ∧ ∃ i : Fin k, u = i.val+2) ∨ (1 ≠ 1 ∧ u = 1)) ↔ _
  simp only [ne_eq,not_true_eq_false,false_and,or_false,true_and]
  exact ⟨by rintro ⟨i,h⟩; omega,fun h => ⟨⟨u-2,by omega⟩,by simp; omega⟩⟩

open Classical in
def display : Disposition Unit where
  State := Nat
  a := expanding
  state input := if input () then 3 else 2
  fixed _ _ := rfl

def favor : Rehearsal where
  toDisplay := { exhibit true true false with
    own := display
    depicted := display
    sameBody _ := rfl }
  alike _ := ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  accurate := specific true true false
  openMarks _ _ := Bool.false_ne_true

theorem image : favor.start = 2 ∧ favor.finish = 3 ∧ favor.observed = positive 1 := by
  have yes : favor.shown () := shown true true false ()
  change display.number (fun _ => False) = 2 ∧ display.number favor.shown = 3 ∧
    display.change favor.shown = positive 1
  simp only [Disposition.change,Disposition.number,display,yes,ite_true,ite_false]
  exact ⟨rfl,rfl,rfl⟩

def offer (mask : Bool) (n : Nat) : Gift Nat Bool Unit where
  scene := history mask n
  external := by change (3 : Nat) ≠ 1; decide
  initial := 3
  kept := by
    refine ⟨id,fun u h => ?_,fun _ _ _ _ h => h⟩
    change Nat at u
    apply (movements mask n (n+3) u).mpr
    have := (movements mask n 3 u).mp h
    split <;> split at this <;> omega
  giver := true
  recipient := false
  distinct := Ne.symm Bool.false_ne_true
  now := 0
  mine := visit false false
  predicted := visit true true
  image := favor
  service := (2 : Nat)
  performed := back 1 2 (Or.inr (by decide))
  analyzed := back.onTargets _
  sees := rfl
  felt := image.2.2
  pleasure := by rw [image.2.2]; exact Nat.zero_lt_one
  source := true
  identifies _ _ h := h.1
  base := image.1.symm
  present := by
    rw [(favor.toDisplay.intact favor.accurate).mpr favor.openMarks]
    exact image.2.1.symm

def story (mask : Bool) (n : Nat) : Rupture Nat Bool Unit where
  g := offer mask n
  subject := HEq.rfl
  other := HEq.rfl
  injury := 1
  apart := by change (1 : Nat) ≠ 2; decide
  early := [3]
  late := [3]
  backs u _ := Nat.le 4 u ∧ Nat.lt u (n+5)

theorem motive (mask n) : (offer mask n).FromLove where
  loves := GiftTests.forLove.loves
  ascribes := ⟨true,rfl,image.2.2⟩
  only _ h := h.1

theorem fixed (mask n) : (history mask n).noReplacement :=
  (history mask n).sameActivity 2

theorem hurt (mask n) : (story mask n).hurt :=
  ((history mask n).attitudeIff 1 (offer mask n).external).2.mpr (by change 2 < 4; decide)

theorem sees (mask n) : (story mask n).notices [3] := by
  change crosses [3] favor.start favor.finish
  rw [image.1,image.2.1]
  exact ⟨3,by simp,by decide,Nat.le_refl _⟩

theorem allGoals (mask n) :
    ∀ a, (story mask n).pursued a ∧ (story mask n).opposed a := by
  obtain ⟨old,now⟩ := (story mask n).projects (motive _ _) (fixed _ _) (hurt _ _) (sees _ _)
  exact fun a => ⟨old a,(now a).mpr (Or.inr (sees _ _))⟩

theorem support (mask n u) : (story mask n).support false (u : Nat) ↔ 4 ≤ u ∧ u < n+5 :=
  ⟨fun ⟨_,h,_,_⟩ => h,fun h => ⟨.presence,h,(allGoals _ _ _).1,by simp⟩⟩

theorem origin (mask n) : (story mask n).origin := by
  intro u
  change Nat at u
  change (history mask n).activity (n+3) u ↔ (history mask n).activity 2 u ∨ _
  rw [support,movements,movements]
  split <;> split <;> omega

theorem endpoint (mask n) : (story mask n).outcome 1 :=
  ((story mask n).realized (motive _ _) (fixed _ _) (hurt _ _) (sees _ _)).mpr
    (Or.inl (sees _ _))

theorem removes (n) : (story false n).depletion := by
  intro u
  change Nat at u
  change (history false n).activity 1 u → (history false n).activity 2 u
  rw [movements,movements]
  simp
  omega

/-- Every positive size of the original gain is realized with
the same favorable forecast and ordinary injury of one unit. -/
theorem graduated (n : Nat) :
    let r := story false n
    (∀ goal, r.pursued goal ∧ r.opposed goal) ∧
    r.difference ∧ r.joy = n+1 ∧ r.ordinary = 1 ∧ r.hatred 1 = n+2 := by
  intro r
  have actual := frustratedLove r (motive _ _) (fixed _ _) (hurt _ _) (sees _ _) (sees _ _)
    (origin _ _) (removes _)
  have result := actual.2 1 actual.1
  have joy : r.joy = n+1 := by change n+3+4 - (2+4) = n+1; omega
  refine ⟨result.1,result.2.1,joy,rfl,?_⟩
  rw [result.2.2.2.2.2.1,joy]
  change 1 + (n+1) = n+2
  omega

theorem ordered (a b : Nat) :
    (story false a).hatred 1 < (story false b).hatred 1 ↔ a < b := by
  rw [deeperHatred (story false a) (story false b) (motive false a) (motive false b) (fixed _ _) (fixed _ _)
    (hurt _ _) (hurt _ _) (sees _ _) (sees _ _) (sees _ _) (sees _ _) (origin _ _) (origin _ _)
    (removes _) (removes _) (endpoint _ _) (endpoint _ _) rfl,
    (graduated a).2.2.1,(graduated b).2.2.1]
  omega

open StrivingTests

def routine (a : Nat) : Recruitment (history false a) Claim where
  State := Nat
  History := Bool
  Rule := Nat
  Nature := Nat
  world := contest
  life := living
  order := I.Witness.order
  dynamics := play
  setting _ _ := some (3 : Nat)
  serves b u := b = true ∧ u.2 = some 3

theorem oneAct (a b : Nat) : Capacity ((routine a).engaged true (b+3)) 1 := by
  have felt : 0 < (history false a).magnitude true (b+3) := by
    change 0 < b+3+4 - (2+4)
    omega
  have hit : (history false a).affected true (b+3) 3 := by
    rw [Scene.affectedIff]
    change 2 < 3 ∧ 3 ≤ b+3
    omega
  apply single (1,some 3)
  · exact ((routine a).engagedIff laws true (b+3) felt (by simp) _).mpr
      ⟨⟨rfl,rfl⟩,3,hit,rfl⟩
  · intro u active
    obtain ⟨_,i,_,eq⟩ := ((routine a).engagedIff laws true (b+3) felt (by simp) _).mp active
    exact eq.symm

/-- Arbitrarily larger hatred with exactly the same breadth of
effort at preserving the loved image, and the same three aims. -/
theorem unchangedEffort (a b : Nat) (larger : a < b) :
    let r := story false a
    let s := story false b
    (∀ goal, r.opposed goal ∧ s.opposed goal) ∧ r.hatred 1 < s.hatred 1 ∧
    Capacity ((routine a).engaged true (a+3)) 1 ∧ Capacity ((routine a).engaged true (b+3)) 1 ∧
    ¬ (routine a).fresh true (a+3) (b+3) := by
  intro r s
  have actual := frustratedLove r (motive _ _) (fixed _ _) (hurt _ _) (sees _ _) (sees _ _)
    (origin _ _) (removes _)
  have h := actual.2 1 actual.1
  have higher : r.g.scene.a.body (r.g.scene.option true) < r.g.scene.a.body (b+3) := by
    change 2*(a+3) < 2*(b+3)
    omega
  have criterion := (h.2.2.2.2.2.2 _ higher).2 (routine a) laws (oneAct a a) (oneAct a b)
  exact ⟨fun goal => ⟨(h.1 goal).2,(allGoals false b goal).2⟩,(ordered a b).mpr larger,
    oneAct a a,oneAct a b,fun fresh => Nat.lt_irrefl 1 (criterion.2.mpr fresh)⟩

/-- Same former love, ordinary injury, three conflicts and total
sadness. In one case the ordinary injury itself makes movement
four available, so removing the conflicts restores nothing. -/
theorem masked :
    let r := story true 0
    r.origin ∧ r.outcome 1 ∧ (∀ goal, r.pursued goal ∧ r.opposed goal) ∧
    (¬ ∃ b, (r.g.scene.stages 1 r.names).love r.g.scene.object b) ∧
    (r.g.scene.stages 1 r.names).hate r.g.scene.object true ∧
    ¬ r.depletion ∧ ¬ r.difference ∧ r.joy = 1 ∧ r.ordinary = 1 ∧
    (r.g.scene.transition 3 1).pain = 2 ∧ r.hatred 1 = 1 := by
  intro r
  have four : r.g.scene.activity r.injury (4 : Nat) := (movements true 0 1 4).mpr rfl
  have masked : ¬ r.difference := by
    intro diff
    obtain ⟨u,active,no⟩ := (r.witness (fun a => (allGoals true 0 a).2)).mp diff
    change Nat at u
    have h := (support true 0 u).mp active
    have eq : u = 4 := by omega
    exact no (eq.symm ▸ four)
  obtain ⟨goals,hate,erased,_,_,_,tie⟩ := r.attribution (motive _ _) (fixed _ _)
    (hurt _ _) (sees _ _) (sees _ _) (endpoint _ _)
  exact ⟨origin _ _,endpoint _ _,goals,erased,hate,
    fun depletion => Nat.lt_irrefl 4 (((movements true 0 2 4).mp (depletion _ four)).2),
    masked,rfl,rfl,rfl,tie masked⟩

/-- A different assignment of the movements. Keeping the image
supports movement four. Pleasing the person supports movement
three, already available at neutral. -/
def missed : Rupture Nat Bool Unit := { story false 0 with
  late := []
  backs u goal := (u = (4 : Nat) ∧ goal = .presence) ∨
    (u = (3 : Nat) ∧ goal = .pleasure) }

theorem unnoticed :
    missed.origin ∧ missed.depletion ∧ missed.hurt ∧ missed.outcome 2 ∧
    (∀ goal, missed.pursued goal) ∧ missed.opposed .presence ∧
    ¬ missed.opposed .pleasure ∧ ¬ missed.opposed .returnLove ∧
    missed.g.scene.a.mind missed.injury < missed.g.scene.a.mind 2 ∧
    (missed.g.scene.transition 3 2).pain = missed.ordinary := by
  have pain : missed.hurt := hurt false 0
  have early : missed.notices missed.early := sees false 0
  have absent : ¬ missed.notices missed.late := by
    rintro ⟨_,mem,_⟩
    exact List.not_mem_nil mem
  obtain ⟨goals,now⟩ := missed.projects (motive _ _) (fixed _ _) pain early
  have free : ¬ missed.opposed .pleasure :=
    fun h => absent (((now _).mp h).resolve_left (by intro h; cases h))
  have start : missed.origin := by
    intro u
    change Nat at u
    change (history false 0).activity 3 u ↔ (history false 0).activity 2 u ∨ _
    rw [movements,movements]
    simp only [Bool.false_eq_true,false_and,ite_false]
    constructor
    · intro h
      by_cases eq : u = 4
      · exact Or.inr ⟨.presence,Or.inl ⟨eq,rfl⟩,goals _,by simp⟩
      exact Or.inl (by omega)
    · rintro (h|⟨goal,h,_,_⟩)
      · omega
      change (u = 4 ∧ _) ∨ (u = 3 ∧ _) at h
      omega
  have finish : missed.outcome 2 := by
    intro u
    change Nat at u
    change (history false 0).activity 2 u ↔ (history false 0).activity 1 u ∨ _
    rw [movements,movements]
    simp only [Bool.false_eq_true,false_and,ite_false]
    constructor
    · intro h
      by_cases eq : u = 3
      · exact Or.inr ⟨.pleasure,Or.inr ⟨eq,rfl⟩,goals _,fun _ => free⟩
      exact Or.inl (by omega)
    · rintro (h|⟨goal,h,_,clear⟩)
      · omega
      rcases h with ⟨_,rfl⟩|⟨eq,_⟩
      · exact (clear rfl ((now _).mpr (Or.inl rfl))).elim
      · change u = 3 at eq
        omega
  have extra : missed.exposed := by
    refine ⟨(3 : Nat),.pleasure,?_,Or.inr ⟨rfl,rfl⟩,by intro h; cases h⟩
    intro hit
    have h := (movements false 0 1 3).mp hit
    exact (by decide : ¬ 3 < 1+2) h.2
  exact ⟨start,removes 0,pain,finish,goals,(now _).mpr (Or.inl rfl),free,
    fun h => absent (((now _).mp h).resolve_left (by intro h; cases h)),
    (missed.surviving (motive _ _) (fixed _ _) pain early finish).mpr ⟨absent,extra⟩,rfl⟩

end
end Ethica.Proofs.III.RuptureTests
