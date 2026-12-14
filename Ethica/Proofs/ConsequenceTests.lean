import Ethica.Proofs.AgencyByEffect
import Ethica.Proofs.DeterminationTests

namespace Ethica.Proofs.III.ConsequenceTests

open DeterminationTests PartII

abbrev Pair := Bool × Bool
def emits (y : Nat) := y = 12 ∨ y = 15
def edge (z y : Nat) := (z = 9 ∨ z = 18) ∧ emits y
abbrev model := network edge
abbrev viewer := person edge

def product : I.Production model where
  express := II.Tests.products.express
  articulate x _ _ _ := ⟨V.channel x,rfl⟩
  efficacy _ _ _ sub _ _ := Or.inl (unique sub)

theorem held : viewer.sees 9 :=
  (II.perceptionReport viewer (laws edge) 2 (by rw [(II.bodyReport viewer (laws edge)).1]; rfl)).1

def first (s : Pair) : Pair := (s.1,false)
def last (s : Pair) : Pair := (false,s.2)
def split (y : Nat) := if y = 12 then first else last

/-- Only the information preserved in the two outputs will vary.
The second source can contribute independently in a joint trial. -/
def run (source : Pair → Pair) (encode : Nat → Pair → Pair) :
    Response model Pair Pair Pair where
  input z s := if z = 9 then source s else s
  answer u y k := emits y ∧ ((∃ v, u 9 v ∧ encode y v = k) ∨ u 18 k)
  localInputs := by
    intro u v y eq
    by_cases hit : emits y
    · have ne : y ≠ 0 := by unfold emits at hit; omega
      rw [eq 9 (Or.inr ⟨ne,Or.inl rfl,hit⟩),eq 18 (Or.inr ⟨ne,Or.inr rfl,hit⟩)]
    · simp [hit]

variable (source : Pair → Pair) (encode : Nat → Pair → Pair)

theorem single (s k : Pair) (y : Nat) :
    (run source encode).effect 9 y s k ↔ emits y ∧ encode y (source s) = k := by
  constructor
  · rintro ⟨hit, ⟨v,⟨_,eq⟩,result⟩ | ⟨bad,_⟩⟩
    · change source s = v at eq
      exact ⟨hit,eq.symm ▸ result⟩
    · cases bad
  · rintro ⟨hit,result⟩
    exact ⟨hit,Or.inl ⟨source s,⟨rfl,rfl⟩,result⟩⟩

theorem made (y : Nat) : (run source encode).produces 9 y ↔ emits y := by
  constructor
  · rintro ⟨⟨s,k⟩,diff⟩
    apply Classical.byContradiction
    intro miss
    exact diff (by simp [Response.probe,run,miss])
  · intro hit
    let s : Pair := (false,false)
    refine ⟨(s,encode y (source s)),fun eq => ?_⟩
    have yes := ((run source encode).singleton 9 y s _).mpr
      ((single _ _ _ _ _).mpr ⟨hit,rfl⟩)
    have silent := eq.mp yes
    simp [Response.probe,run] at silent

theorem visible : I.ReadsPower product viewer.sees (run source encode).probe := by
  intro g _ u v left right agree a _
  let s : Pair := (false,false)
  have observe (w : Nat → Prop) (only : ∀ z, w z → viewer.sees z) :
      (run source encode).probe w 12 (s,encode 12 (source s)) ↔ w 9 := by
    constructor
    · rintro ⟨_,⟨_,⟨yes,_⟩,_⟩ | ⟨bad,_⟩⟩
      · exact yes
      · exact ((by decide : 18 ≠ 9) (only _ bad)).elim
    · intro present
      exact ⟨Or.inl rfl,Or.inl ⟨_,⟨present,rfl⟩,rfl⟩⟩
  have same := (observe u left).symm.trans ((agree _ _).trans (observe v right))
  have only (w : Nat → Prop) (law : ∀ z, w z → viewer.sees z) :
      I.Displays product w a ↔ w 9 ∧ product.express 9 a := by
    refine ⟨?_,fun ⟨yes,via⟩ => ⟨_,yes,via⟩⟩
    rintro ⟨z,yes,via⟩
    have eq : z = 9 := law _ yes
    subst z
    exact ⟨yes,via⟩
  exact (only u left).trans ((and_congr same Iff.rfl).trans (only v right).symm)

theorem sameAnswer {y : Nat} (output : emits y) (s t : Pair) :
    (run source encode).effect 9 y s = (run source encode).effect 9 y t ↔
      encode y (source s) = encode y (source t) := by
  constructor
  · intro same
    have h := (single source encode t (encode y (source t)) y).mpr ⟨output,rfl⟩
    rw [← same] at h
    exact ((single _ _ _ _ _).mp h).2
  · intro same
    funext k
    exact propext (by rw [single,single,same])

def limited : II.Judgment Pair Bool Pair where
  signal := Prod.fst
  reality := id
  interpret b := (b,false)
  supported s := ⟨first s,rfl,rfl⟩

theorem unclear : ¬ II.Adequate limited :=
  fun clear => Bool.false_ne_true (congrArg Prod.snd (clear (true,false) (true,true) rfl))

theorem combined : Determines ((run id split).family 9) ((run id split).input 9) := by
  intro s t same
  have both := ((run id split).together 9 s t).mp same
  have one := (sameAnswer id split (y := 12) (Or.inl rfl) s t).mp
    (both 12 ((made _ _ _).mpr (Or.inl rfl)))
  have two := (sameAnswer id split (y := 15) (Or.inr rfl) s t).mp
    (both 15 ((made _ _ _).mpr (Or.inr rfl)))
  have fst := congrArg Prod.fst one
  have snd := congrArg Prod.snd two
  exact Prod.ext fst snd

theorem divided :
    let r := run id split
    I.Ground model ∧ I.ReadsPower product viewer.sees r.probe ∧
    Determines (r.family 9) (r.input 9) ∧ ¬ r.readsNeeds 9 ∧
    ¬ II.Adequate limited ∧ r.acts limited.signal 9 12 ∧
    r.suffers limited.signal 9 15 ∧ ∃ y, r.suffers limited.signal 9 y := by
  let r := run id split
  have one := (made id split 12).mpr (Or.inl rfl)
  have act : r.acts limited.signal 9 12 :=
    ⟨one,fun b => r.effect 9 12 (b,false),fun s =>
      (sameAnswer _ _ (Or.inl rfl) _ _).mpr rfl⟩
  have someLoss := (isolatedEffects (laws edge) product viewer r limited (visible _ _) held rfl).2.2.1 combined unclear
  refine ⟨laws _,visible _ _,combined,?_,unclear,act,?_,someLoss⟩
  · intro reads
    exact r.exclusive act (r.passion limited rfl one
      (reads _ one ((laws edge).cognition _ _ (I.producer r.localProbe one))) unclear)
  · refine ⟨(made _ _ _).mpr (Or.inr rfl),(true,false),(true,true),rfl,fun h => ?_⟩
    exact Bool.false_ne_true (congrArg Prod.snd
      ((sameAnswer id split (y := 15) (Or.inr rfl) _ _).mp h))

/-- Two detectable outputs can discard the same distinction. Even
the existential conclusion for inadequate ideas now fails. -/
theorem erased :
    let r := run id (fun _ => first)
    I.Ground model ∧ I.ReadsPower product viewer.sees r.probe ∧
    r.produces 9 12 ∧ r.produces 9 15 ∧ ¬ II.Adequate limited ∧
    ¬ Determines (r.family 9) (r.input 9) ∧ ¬ ∃ y, r.suffers limited.signal 9 y := by
  let r := run id (fun _ => first)
  have fixed (y) (hit : r.produces 9 y) (s t : Pair) (same : s.1 = t.1) :
      r.effect 9 y s = r.effect 9 y t :=
    (sameAnswer id _ ((made _ _ _).mp hit) s t).mpr (Prod.ext same rfl)
  refine ⟨laws _,visible _ _,(made _ _ _).mpr (Or.inl rfl),(made _ _ _).mpr (Or.inr rfl),
    unclear, fun known => ?_, ?_⟩
  · have eq := known (true,false) (true,true)
      ((r.together _ _ _).mpr (fun y hit => fixed y hit _ _ rfl))
    exact Bool.false_ne_true (congrArg Prod.snd eq)
  · rintro ⟨y,hit,s,t,same,diff⟩
    exact diff (fixed y hit s t same)

def full : II.Judgment Pair Pair Pair := ⟨id,id,id,fun s => ⟨s,rfl,rfl⟩⟩

theorem complete (source : Pair → Pair) : (run source (fun _ => id)).readsNeeds 9 := by
  intro y hit _ s t same
  exact (sameAnswer source (fun _ => id) ((made _ _ _).mp hit) s t).mp same

/-- The same response to the same content, considered before and
after the second coordinate becomes accessible. -/
theorem resolution :
    let r := run id (fun _ => id)
    r.readsNeeds 9 ∧ (∃ y, r.suffers limited.signal 9 y) ∧
    ¬ r.acts limited.signal 9 12 ∧ r.acts full.signal 9 12 ∧
    ¬ (∃ y, r.suffers full.signal 9 y) ∧ ¬ Determines limited.signal full.signal := by
  let r := run id (fun _ => id)
  have out : r.produces 9 12 := (made _ _ _).mpr (Or.inl rfl)
  have someLoss := (isolatedOrigins (laws edge) product viewer r limited (visible _ _) held rfl).2.2
    (r.combine 9 (laws edge).cognition (complete _) out)
  have cost := (IV.agencyByEffect (laws edge) product viewer r limited (visible _ _) held rfl out).2
    (complete _ _ out ((laws edge).cognition _ _ (I.producer r.localProbe out))) unclear
  exact ⟨complete _,someLoss.mpr unclear,cost.2,
    V.p3 (laws edge) product viewer r full (visible _ _) held rfl limited.signal cost.1
      id Eq (fun _ _ => id) (fun u _ same => (same u).mp rfl)
      (fun k s t same => congrArg (Eq k) same)⟩

theorem companion :
    let r := run id (fun _ => id)
    ∃ s t z, z = 18 ∧ z ≠ viewer.mind ∧ limited.signal s = limited.signal t ∧
      s.2 ≠ t.2 ∧ r.effect 9 12 s ≠ r.effect 9 12 t := by
  let r := run id (fun _ => id)
  have out : r.produces 9 12 := (made _ _ _).mpr (Or.inl rfl)
  have acts := (isolatedEffects (laws edge) product viewer r limited (visible _ _) held rfl).2.2.2 _ out
  let env := fun (s : Pair) (z : Nat) => z = 18 ∧ s.2 = true
  have joint : IV.WithOthers limited viewer.mind env := by
    intro s t same rest
    have eq := rest 18 (by decide : 18 ≠ 6)
    simp [env] at eq
    exact Prod.ext same eq
  obtain ⟨s,t,z,other,same,diff,changed⟩ :=
    (IV.outsideCause (laws edge) product viewer r limited (visible _ _) held rfl
      (acts.2 (complete _) unclear) env joint).2
  have partner : z = 18 := Classical.byContradiction (fun ne => diff (by simp [env,ne]))
  exact ⟨s,t,z,partner,other,same,fun eq => diff (by unfold env; rw [eq]),changed⟩

def simple : II.Judgment Pair Bool Pair where
  signal := Prod.fst
  reality := first
  interpret b := (b,false)
  supported s := ⟨s,rfl,rfl⟩

theorem mixedInputs :
    let r := run first (fun _ => id)
    II.Adequate simple ∧ r.readsNeeds 9 ∧ r.acts simple.signal 9 12 ∧
      ¬ Determines simple.signal (r.jointResult 12) := by
  let r := run first (fun _ => id)
  have clear : II.Adequate simple := fun _ _ same => Prod.ext same rfl
  have out : r.produces 9 12 := (made _ _ _).mpr (Or.inl rfl)
  refine ⟨clear,complete _,r.action simple rfl out clear,fun enough => ?_⟩
  have eq := enough (false,false) (false,true) rfl
  have yes : r.jointResult 12 (false,true) (false,true) := ⟨Or.inl rfl,Or.inr rfl⟩
  rw [← eq] at yes
  rcases yes.2 with ⟨v,e,h⟩ | h
  · exact Bool.false_ne_true (congrArg Prod.snd (e.trans h))
  · exact Bool.false_ne_true (congrArg Prod.snd h)

end Ethica.Proofs.III.ConsequenceTests
