import Ethica.Proofs.ComparativeTests

namespace Ethica.Proofs.IV.ExposureTests

open I I.Witness V AgencyTests PartIV

/-- The response can vary with the external source at every level
of resistance while equal differences give unequal responses. -/
theorem absoluteLevel :
    (∀ i, III.Passive (atPower (· + · : Nat → Nat → Nat) i)) ∧
    ¬ Relative (· + · : Nat → Nat → Nat) := by
  exact ⟨fun i => ⟨0,1,rfl,Nat.ne_of_lt (Nat.lt_succ_self i)⟩,
    fun rel => (by decide : 0+0 ≠ 1+1) (rel 0 0 1 1 rfl)⟩

/-- Even with a variable response, a particular aspect such as
duration can be independent of both powers. -/
def flash : Course := fun i j t => if t = 0 then 1 + pressure i j else 0

theorem sameDuration :
    Relative flash ∧ (∀ i, ¬ III.Active (atPower flash i)) ∧
    (∀ i j t, 0 < flash i j t ↔ t = 0) ∧
    (∀ b, ∃ j, b < flash 0 j 0) ∧ MonotoneOutside flash ∧
    ¬ PersistsAbove powers flash 1 := by
  have shift : Shift flash := by intro i j; funext t; simp [flash,pressure]
  have test := gapResponse flash shift
  refine ⟨test.1,fun i => (test.2 ⟨0,1,fun eq => ?_⟩ i).2,?_,fun b => ⟨b,?_⟩,?_,?_⟩
  · exact (by decide : flash 0 0 0 ≠ flash 0 1 0) (congrFun eq 0)
  · intro i j t; unfold flash; split <;> omega
  · simp [flash,pressure]
  · intro i j k le t; unfold flash pressure; split <;> omega
  · intro all
    obtain ⟨_,_,high⟩ := all 1
    exact Nat.lt_irrefl 0 (high 1 (by decide) 0 (Nat.zero_le _))

/-- Each delay permits a winning response, but the required
excess is different at every date. No input covers dates 0 and 1. -/
def pulse : Course := fun i j t => if pressure i j = t+1 then 2 else 0

theorem separateDates :
    Shift pulse ∧ (∀ t, ∃ d, 1 < pulse 0 d t) ∧ ¬ MonotoneOutside pulse ∧
    ¬ PersistsAbove powers pulse 1 := by
  refine ⟨by intro i j; funext t; unfold pulse pressure; rw [Nat.succ_sub_succ_eq_sub],
    fun t => ⟨t+1,by simp [pulse,pressure]⟩,fun mono => ?_,fun all => ?_⟩
  · exact (by decide : ¬ pulse 0 1 0 ≤ pulse 0 2 0) (mono 0 1 2 (by decide) 0)
  · obtain ⟨y,_,high⟩ := all 1
    have a := high 0 (by decide) 0 (Nat.zero_le _)
    have b := high 1 (by decide) 0 (Nat.zero_le _)
    unfold pulse at a b
    split at a <;> split at b <;> omega

theorem runOut (i j : Nat) : ∃ t, oneExposure i j t ≤ i :=
  ⟨trace i j 1,by simp [oneExposure,remains]⟩

theorem forEachDelay (i t : Nat) : ∃ d, i < oneExposure 0 d t :=
  ⟨i+t+1,by simp only [oneExposure,remains,accumulated,Nat.one_mul,pressure]; omega⟩

/-- The original observer sees event 2. Apart from the body
itself and substance 0 its only possible cause is mode 3. -/
theorem restricted :
    Contact observer 3 2 ∧ ¬ Reaches observer powers ∧
    PersistsAbove powers oneExposure observer.body ∧ ¬ HoldsSway observer powers oneExposure := by
  have onlyThree (y e) (c : Contact observer y e) : y = 3 := by
    have ne : y ≠ 0 := fun eq => c.mode (eq.symm ▸ sub)
    have other : y ≠ 1 := c.other
    have event : e = 2 := c.occurs
    have link := c.joint.2
    subst e
    simp [frame] at link
    omega
  have no : ¬ Reaches observer powers := by
    intro reach
    obtain ⟨y,e,hit,hi⟩ := reach 4
    rw [onlyThree _ _ hit] at hi
    exact (by decide : ¬ 4 ≤ 3) hi
  refine ⟨⟨by decide,fun s => (by decide : 3 ≠ 0) (only s),Or.inr rfl,rfl,?_⟩,no,
    (dominatesIff powers oneExposure singleShift singleMono _).mpr (forEachDelay _),
    fun all => no (((dominantContact observer powers oneExposure ground singleShift singleMono
      (fun _ => runOut _ _)).mp all).1)⟩
  exact ⟨Or.inr ⟨by decide,Or.inr (Or.inl rfl)⟩,Or.inr ⟨by decide,Or.inl rfl⟩⟩

/-- With a permanent response, one reachable source can suffice. -/
def lasting : Course := fun i j _ => pressure i j

theorem oneContact :
    Shift lasting ∧ MonotoneOutside lasting ∧
    HoldsSway observer powers lasting ∧ ¬ Reaches observer powers := by
  have hit := restricted.1
  obtain ⟨seen,left,right⟩ := II.perceivedAffection observer ground hit.occurs hit.joint
  refine ⟨by intro i j; funext t; simp [lasting,pressure],
    by intro i j k le t; unfold lasting pressure; omega,
    fun _ => ⟨3,2,hit,seen,left,right,?_⟩,restricted.2.1⟩
  intro _ _ a bound
  exact Nat.lt_succ_of_le bound

/-- Open up contacts. The body 1 now contributes to events e ≥ 2.
Each of those events already had e+1 as a cause. -/
def wider : Frame Nat Nat Bool := { frame with
  cause := fun y e => frame.cause y e ∨ (y = 1 ∧ 2 ≤ e) }

theorem widerGround : Ground wider where
  classification := ground.classification
  cognition := by
    rintro y e (link | ⟨_,le⟩)
    · exact ground.cognition _ _ link
    · exact Or.inr (by omega)
  existing := ground.existing
  reasons := ⟨(sourceAccount _ 0 (fun w _ => w = true) (fun _ => Or.inl (Or.inl rfl))
    (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := Discernible.substances (Witness.labelTests rfl)
  unity := ground.unity
  fixed := ground.fixed
  abundant := ground.abundant
  joint := ground.joint
  endowed := ground.endowed

def images : II.Ideas wider :=
  ⟨0,1,Nat.zero_ne_one,presentation.idea,presentation.object,presentation.faithful,
    presentation.aspect,presentation.thinking⟩

def openMind : II.Mind images where
  subject := 1
  body := 1
  now := true
  act := observer.act
  before := observer.before
  asymmetric := observer.asymmetric
  thinking := observer.thinking
  actual := observer.actual
  fidelity := observer.fidelity
  a3 := observer.a3
  focus := observer.focus
  transient := observer.transient
  event x e := if x = 1 then 2 ≤ e else e = 0
  sees y := 9 ≤ y
  localize := by
    intro e yes _
    change 2 ≤ e at yes
    change 9 ≤ 3*e+3
    omega
  occurrence _ _ _ := Or.inr rfl
  discriminate x ne := ⟨0,by simp [ne],by decide⟩
  extended := rfl

theorem openContacts :
    Reaches openMind powers ∧ HoldsSway openMind powers oneExposure ∧
    ∀ y, ∃ t, oneExposure 1 y t = 0 := by
  have reach : Reaches openMind powers := by
    intro z
    refine ⟨z+3,z+2,⟨?_,fun s => Nat.succ_ne_zero _ (only s),Or.inr rfl,?_,?_,?_⟩,?_⟩
    · change z+3 ≠ 1; omega
    · change 2 ≤ z+2; omega
    · exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl (Or.inr ⟨by omega,Or.inl rfl⟩)
    · exact Nat.le_add_right _ _
  exact ⟨reach,(dominantContact openMind powers oneExposure widerGround singleShift singleMono
    (fun _ => runOut _ _)).mpr ⟨reach,forEachDelay _⟩,
    fun y => ⟨trace 1 y 1,Nat.sub_self _⟩⟩

end Ethica.Proofs.IV.ExposureTests
