import Ethica.Proofs.Perfection
import Ethica.Proofs.Witness
import Ethica.Proofs.StrivingTests

namespace Ethica.Proofs.V.PerfectionTests

open I PartI.Reality

/-- Keep the causation and inherence of the Part I witness.
Thing 0 bears every attribute, 1 lacks just attribute 0, and
n+2 has only n. -/
def model : Frame Nat Nat Bool := { Witness.frame with
  has := fun x a => x = 0 ∨ (x = 1 ∧ a ≠ 0) ∨ x = a+2 }

theorem nature (x a : Nat) : model.has x a ↔
    x = 0 ∨ (x = 1 ∧ a ≠ 0) ∨ x = a+2 := Iff.rfl

theorem distinguished (x y : Nat) (same : ∀ a, model.has x a ↔ model.has y a) : x = y := by
  have zero := same 0
  have one := same 1
  have two := same 2
  have own := same (x-2)
  simp only [nature] at zero one two own
  omega

theorem foundations : Ground model where
  classification := Witness.ground.classification
  cognition := Witness.ground.cognition
  existing := Witness.ground.existing
  reasons := ⟨(sourceAccount model 0 (fun w _ => w = true)
    (fun _ => Or.inl rfl) (fun _ _ => Iff.rfl)).reasons.substances⟩
  distinction := fun _ _ sx sy ne => (ne ((Witness.only sx).trans (Witness.only sy).symm)).elim
  unity := by
    intro x y sx sy _
    rw [Witness.only sx,Witness.only sy]
    exact fun _ => Iff.rfl
  fixed := by
    intro x y sx sy _
    rw [Witness.only sx,Witness.only sy]
    exact fun _ => Iff.rfl
  abundant := Witness.ground.abundant
  joint := fun _ _ => ⟨0,Witness.sub,Or.inl rfl,Or.inl rfl⟩
  endowed := fun _ s => ⟨0,Or.inl (Witness.only s)⟩

theorem source : Root model 0 := by
  obtain ⟨g,r⟩ := I.root foundations
  rwa [← Witness.only r.1.1.1]

/-- In the narrow experiment thing 1 manifests only attribute 1.
In the broad one it manifests all its attributes. Both have an
exclusive example of every attribute. -/
def reports (broad : Bool) : Production model where
  express x a := x = 0 ∨ (x = 1 ∧ (a = 1 ∨ broad = true ∧ a ≠ 0)) ∨ x = a+2
  articulate x _ _ _ := by
    by_cases one : x = 1
    · exact ⟨1,Or.inr (Or.inl ⟨one,Or.inl rfl⟩)⟩
    · exact ⟨x-2,by omega⟩
  efficacy _ _ _ sub _ _ := Or.inl (Witness.only sub)

theorem exclusive (broad : Bool) : Distinctive (reports broad).express := by
  intro a
  refine ⟨a+2,Or.inr (Or.inr rfl),?_⟩
  intro b h
  change a+2 = 0 ∨ (a+2 = 1 ∧ _) ∨ a+2 = b+2 at h
  omega

theorem label (broad : Bool) (x a : Nat) : occupied (reports broad) 0 x a ↔
    x = 0 ∨ (x = 1 ∧ (a = 1 ∨ broad = true ∧ a ≠ 0)) ∨ x = a+2 :=
  ⟨fun h => h.2.1,fun h => ⟨Or.inl rfl,h,Or.inl rfl⟩⟩

abbrev view (x : Nat) := register (occupied (reports false) 0) (model.has x)

theorem report (x s a : Nat) : view x s a ↔ model.has x a ∧
    (s = 0 ∨ s = 1 ∧ a = 1 ∨ s = a+2) := by
  unfold view register
  simp [label]

/-- In occupied trials the answer for 0 can be reconstructed by
elimination. Either both 1 and 2 occur or no positive label occurs. -/
theorem elimination (s : Nat) : occupied (reports false) 0 s 0 ↔
    (view 1 s 1 ∧ view 1 s 2) ∨ ¬ ∃ a, view 1 s a := by
  simp only [label,report,nature]
  constructor
  · intro hit
    by_cases zero : s = 0
    · left
      simp [zero]
    · right
      rintro ⟨a,h⟩
      simp at hit
      omega
  · rintro (both | none)
    · omega
    · by_cases one : s = 1
      · exact (none ⟨1,by simp [one]⟩).elim
      by_cases large : 3 ≤ s
      · exact (none ⟨s-2,Or.inr (Or.inl ⟨trivial,by omega⟩),Or.inr (Or.inr (by omega))⟩).elim
      omega

theorem recovers (s t) (same : view 1 s = view 1 t) :
    occupied (reports false) 0 s = occupied (reports false) 0 t := by
  funext a
  by_cases zero : a = 0
  · subst a
    rw [propext (elimination s),propext (elimination t),same]
  · have has : model.has 1 a := Or.inr (Or.inl ⟨rfl,zero⟩)
    simpa only [view,register,and_iff_right has] using congrFun same a

theorem retains (x) (q) (old : activity (view x) q) : activity (view 1) q := by
  apply (activityIff _ _).mpr
  intro s t same
  apply (activityIff _ _).mp old
  funext a
  unfold view register
  rw [recovers s t same]

theorem richer : Enriches (model.has 1) (model.has 0) :=
  ⟨fun _ _ => Or.inl rfl,0,Or.inl rfl,by rw [nature]; omega⟩

theorem noIncrease :
    Ground model ∧ Expresses model model.has ∧ Enriches (model.has 1) (model.has 0) ∧
    activity (view 1) = activity (view 0) ∧ passivity (view 1) = passivity (view 0) ∧
    ¬ isolates (occupied (reports false) 0) := by
  have equal : activity (view 1) = activity (view 0) := funext fun q =>
    propext ⟨registerKeeps _ richer.1 q,retains 0 q⟩
  refine ⟨foundations,fun _ _ => Iff.rfl,richer,equal,?_,?_⟩
  · funext q
    rw [propext (passiveIff _ _),propext (passiveIff _ _),equal]
  · intro sep
    obtain ⟨_,q,now,was⟩ := (isolationIff _).mp sep _ _ richer
    exact was (retains 0 q now)

theorem falseConverse :
    IV.extendsPower (activity (view 2)) (activity (view 1)) ∧
    IV.extendsPower (passivity (view 1)) (passivity (view 2)) ∧
    ¬ Enriches (model.has 2) (model.has 1) := by
  have same : view 2 3 = view 2 4 := by
    funext a
    apply propext
    simp only [report,nature]
    omega
  have gain : IV.extendsPower (activity (view 2)) (activity (view 1)) := by
    refine ⟨retains 2,fun s => view 1 s 1,
      (activityIff _ _).mpr (fun _ _ eq => congrFun eq 1),?_⟩
    intro reads
    have eq : view 1 3 1 = view 1 4 1 := (activityIff _ _).mp reads 3 4 same
    have yes : view 1 3 1 := by rw [report,nature]; omega
    have no : ¬ view 1 4 1 := by rw [report,nature]; omega
    exact no (Eq.mp eq yes)
  refine ⟨gain,(actionAndPassion _ _).2.mp gain,fun more => ?_⟩
  have would := more.1 0 (Or.inr (Or.inr rfl))
  rw [nature] at would
  omega

theorem narrowFails :
    ¬ contrastsNeeded (reports false) 0 ∧
    ¬ comparisons (f := model) (occupied (reports false) 0) model.has 1 0 ∧
    ¬ comparisons (f := model) (occupied (reports false) 0) model.has 2 1 := by
  have no : ¬ IV.extendsPower (activity (view 1)) (activity (view 0)) := by
    rintro ⟨_,q,now,was⟩
    exact was (retains 0 q now)
  exact ⟨fun room => no ((occupiedIff _ (exclusive false) source _ noIncrease.2.1).mp room 1 0 richer),
    fun claim => no (claim.1.mp richer),fun claim => falseConverse.2.2 (claim.1.mpr falseConverse.1)⟩

/-- One extra form of presentation is enough. Thing 1 can now
express every positive attribute at once, so its report differs
from that of the source solely at attribute zero. -/
theorem broadWorks :
    contrastsNeeded (reports true) 0 ∧
    (∀ x y, comparisons (f := model) (occupied (reports true) 0) model.has x y) ∧
    ¬ isolates (occupied (reports true) 0) := by
  have room : contrastsNeeded (reports true) 0 := by
    intro x a absent others
    have one := others (a+1) (by omega)
    have two := others (a+2) (by omega)
    rw [nature] at absent one two
    have zero : a = 0 := by omega
    subst a
    refine ⟨0,1,by rw [label]; omega,by rw [label]; omega,fun b ne => ?_⟩
    apply propext
    rw [label,label]
    simp [ne]
  refine ⟨room,occupiedComparison _ (exclusive true) source _ noIncrease.2.1 room,?_⟩
  intro all
  obtain ⟨s,t,yes,no,same⟩ := all 1
  have agree (a) (ne : a ≠ 1) :
      (s = 0 ∨ (s = 1 ∧ (a = 1 ∨ true = true ∧ a ≠ 0)) ∨ s = a+2) ↔
      (t = 0 ∨ (t = 1 ∧ (a = 1 ∨ true = true ∧ a ≠ 0)) ∨ t = a+2) :=
    (label true s a).symm.trans ((Iff.of_eq (same a ne)).trans (label true t a))
  have zero := agree 0 (by decide)
  have two := agree 2 (by decide)
  have three := agree 3 (by decide)
  rw [label] at yes no
  by_cases large : 4 ≤ t
  · have own := agree (t-2) (by omega)
    simp at own two three zero yes no
    omega
  simp at two three zero yes no
  omega

abbrev trials (x : Nat) := register (presented (reports false) 0) (model.has x)
def question (a : Nat) (s : Option Nat) := presented (reports false) 0 s a

/-- In the original experiment with a blank trial the unreported
attribute distinguishes no presentation from the single label 0. -/
theorem detectsBlank :
    (∀ x y, comparisons (f := model) (presented (reports false) 0) model.has x y) ∧
    trials 1 none = trials 1 (some 2) ∧ trials 0 none ≠ trials 0 (some 2) ∧
    passivity (trials 1) (question 0) ∧ activity (trials 0) (question 0) := by
  obtain ⟨g,r,_,claims⟩ := p40 (reports false) foundations
    (fun _ root => independentReports _ (exclusive false) root) model.has Eq
    (directPerception model.has noIncrease.2.1) eqDistinguishes
  rw [Witness.only r.1.1.1] at claims
  have no : ¬ model.has 1 0 := by rw [nature]; omega
  have hit : question 0 (some 2) := (label false 2 0).mpr (Or.inr (Or.inr rfl))
  have blank : ¬ question 0 none := id
  have agree : trials 1 none = trials 1 (some 2) := by
    funext a
    apply propext
    refine ⟨fun h => False.elim h.2,fun h => ?_⟩
    have right := (label false 2 a).mp h.2
    have zero : a = 0 := by omega
    exact (no (zero ▸ h.1)).elim
  have split : trials 0 none ≠ trials 0 (some 2) := fun same =>
    blank (Eq.mpr (congrFun same 0) ⟨Or.inl rfl,hit⟩).2
  exact ⟨claims,agree,split,⟨none,some 2,agree,fun eq => blank (Eq.mpr eq hit)⟩,
    (readsAspect _ (independentReports _ (exclusive false) source) _ 0).mpr (Or.inl rfl)⟩

open Classical in
theorem restrictedCount :
    ([question 1].filter (activity (trials 1))).length =
      ([question 1].filter (activity (trials 0))).length ∧
    ([question 0,question 1].filter (activity (trials 1))).length <
      ([question 0,question 1].filter (activity (trials 0))).length ∧
    ([question 0,question 1].filter (passivity (trials 0))).length <
      ([question 0,question 1].filter (passivity (trials 1))).length := by
  have keep := ((detectsBlank.1 1 0).1.mp richer).1
  have earlier : activity (trials 1) (question 1) :=
    (readsAspect _ (independentReports _ (exclusive false) source) _ 1).mpr
      (Or.inr (Or.inl ⟨rfl,Nat.one_ne_zero⟩))
  have later := keep _ earlier
  have result := countedEffects _ _ keep [question 0,question 1]
  have gain := result.2.mpr ⟨question 0,List.mem_cons_self,detectsBlank.2.2.2.2,
    detectsBlank.2.2.2.1⟩
  exact ⟨by simp [earlier,later],gain,result.1.mp gain⟩

section Agents

open III III.StrivingTests

def oneBody (_ : Bool) := 1
def twoBodies (s : Bool) := if s then 2 else 1

/-- The unused candidate with an extra tag obstructs III.7 in
its strong form. No two actual essences have the same profile. -/
theorem spareCandidate :
    ¬ Distinguishes tagged ∧ separatesActual tagged ∧
    IV.extendsPower (activity (contributions tagged oneBody))
      (activity (contributions tagged twoBodies)) ∧
    IV.extendsPower (passivity (contributions tagged twoBodies))
      (passivity (contributions tagged oneBody)) := by
  have sep : separatesActual tagged := by
    intro x y same
    have eq : x = y := congrArg Prod.fst (congrFun same none)
    rw [eq]
  have gain : Enriches (essentialDifferences tagged oneBody)
      (essentialDifferences tagged twoBodies) :=
    ⟨fun _ h => (h rfl).elim,(false,true),fun eq =>
      (by decide : (1 : Nat) ≠ 2) (congrArg Prod.fst eq),fun h => h rfl⟩
  have result := singularComparison tagged laws sep oneBody twoBodies
  exact ⟨indistinguishable.2.1,sep,result.1.mp gain,result.2.mp gain⟩

/-- The same movement is now available to every thing in every
context. The source's order of causes still distinguishes them. -/
def peace : PartIII.World Nat where
  internalTo := Eq
  canDestroy _ _ := False
  expressesPower x := ∃ y, Witness.frame.cause x y
  resists _ _ := False

def quiet : Life peace Nat Unit where
  alive x t := t = x
  internal _ _ := True
  step t _ := t
  preserves _ _ _ before _ := before
  source _ _ := True
  inclusion _ _ _ _ _ := trivial
  destruction _ _ h := False.elim h

def identical : Dynamics quiet Witness.order Nat where
  essence := id
  response _ _ := ()
  perform _ _ := ()
  nature _ _ _ := rfl
  internal _ _ _ _ _ := trivial

theorem lawful : Embodiment quiet Witness.order Witness.production where
  ground := Witness.ground
  real := Witness.consistent.2.1
  effective := Witness.consistent.2.2.2.2.1
  manifests _ _ y _ _ cause := ⟨y,cause⟩
  lift _ _ _ _ h := h
  response _ _ _ h _ := h

theorem identicalPowers :
    Embodiment quiet Witness.order Witness.production ∧ ¬ separatesActual identical ∧
    Enriches (essentialDifferences identical oneBody) (essentialDifferences identical twoBodies) ∧
    activity (contributions identical oneBody) = activity (contributions identical twoBodies) ∧
    passivity (contributions identical oneBody) = passivity (contributions identical twoBodies) := by
  have same : contributions identical oneBody = contributions identical twoBodies :=
    funext fun _ => (contributionEq identical lawful _ _).mpr rfl
  have diff : identical.essence 1 ≠ identical.essence 2 := by decide
  exact ⟨lawful,fun sep => diff (sep 1 2 rfl),
    ⟨fun _ h => (h rfl).elim,(false,true),diff,fun h => h rfl⟩,
    congrArg activity same,congrArg passivity same⟩

/-- The same two-subject question distinguishes the conditions
in V.24. Both observers learn an actual essence. Only one learns
an expression of the source's law. -/
theorem twoSubjects :
    let q := fun _ : Unit => twoBodies
    IV.extendsPower (particular tagged q III.blank) (particular tagged q id) ∧
    IV.extendsPower (IV.manifestation tagged 0 q III.blank) (IV.manifestation tagged 0 q id) ∧
    IV.extendsPower (particular identical q III.blank) (particular identical q id) ∧
    ¬ IV.extendsPower (IV.manifestation identical 0 q III.blank) (IV.manifestation identical 0 q id) := by
  intro q
  have diff : (1 : Nat) ≠ 2 := by decide
  have gain : IV.extendsPower (particular tagged q III.blank) (particular tagged q id) := by
    have clear (k) : particular tagged q id k :=
      fun _ _ eq => congrArg (fun s => tagged.essence (q k s)) eq
    exact ⟨fun k _ => clear k,(),clear (),fun old => diff (congrArg Prod.fst (old false true rfl))⟩
  have clear (k) : particular identical q id k :=
    fun _ _ eq => congrArg (fun s => identical.essence (q k s)) eq
  exact ⟨gain,(binaryGrowthIff tagged Witness.divine).mp spareCandidate.2.1 q gain,
    ⟨fun k _ => clear k,(),clear (),fun old => diff (old false true rfl)⟩,
    fun ⟨_,_,_,missed⟩ => missed (fun _ _ _ => rfl)⟩

end Agents

end Ethica.Proofs.V.PerfectionTests
