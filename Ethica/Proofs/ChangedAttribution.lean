import Ethica.Proofs.ThirdPartyCause
import Ethica.Proofs.DividedCredit

namespace Ethica.Proofs.III
open SharedTransition ThirdPartyCause

variable {X Y S Z T M N : Type} {up : Bool} {x y : Y}

namespace ChangedAttribution

/-- Portions t of one joy or sadness. Each is pictured against
alternatives in the same family. The reports of III.21 and the
thought counted on them stay fixed under changes of description. -/
structure Series (X Y S Z T : Type) where
  p : Picture S Y
  scene : T → S
  count : S → Nat
  tests : List Nat
  mind : Nat → X → Prop
  token : X
  image : Nat → Prop
  n : Nat
  l : Nat
  yes : image n
  no : ¬ image l
  change : PowerVariation.new (mind l) (mind n) token
  options : S → Z → Prop
  trial : S → Nat → Nat
  size : ∀ v, Capacity (options v) (count v)
  reports : ∀ v, Graded image n l tests (options v) (trial v)

namespace Series
variable (r : Series X Y S Z T)

noncomputable def power (v : S) := exercised r.mind r.token r.tests (r.trial v)

/-- Keep the description tied to its portion. Which alternatives
it leaves open can differ between portions. -/
def view (read : T → S → M) : V.Context T (T × M) Y where
  joy t := r.power (r.p.prior (r.scene t)) < r.power (r.scene t)
  sadness t := r.power (r.scene t) < r.power (r.p.prior (r.scene t))
  withIdea t a := (t,read t (r.scene t)) = a
  presents a z := ∀ v, a.2 = read a.1 v → r.p.role r.power z v

/-- Focus on uncertainty about participation. In these scenes
participation by the actor under consideration always makes a
detectable difference in the direction in question. -/
def effective (x : Y) (up : Bool) :=
  ∀ v, r.p.active v x → r.p.depicts r.count v x up ∧ r.p.legible r.count r.tests x v

def identifies (read : T → S → M) (x : Y) (t : T) :=
  ∀ v, read t (r.scene t) = read t v → r.p.active v x

def omission (read : T → S → M) (x : Y) (t : T) :=
  ∃ v, read t (r.scene t) = read t v ∧ ¬ r.p.active v x

theorem required (read : T → S → M) (t : T)
    (present : (r.view read).cause x t) : r.identifies read x t := by
  obtain ⟨a,eq,why⟩ := present
  change (t,read t (r.scene t)) = a at eq
  subst a
  intro v same
  obtain ⟨_,active,_⟩ := why v same
  exact active

theorem identified (read : T → S → M) (t : T) (works : r.effective x up) :
    (r.view read).attachment x up t ↔ r.identifies read x t := by
  have cause :
      (r.view read).cause x t ↔ (r.p.context r.power (read t)).cause x (r.scene t) := by
    rw [r.p.causeIff]
    constructor
    · rintro ⟨a,eq,why⟩
      change (t,read t (r.scene t)) = a at eq
      subst a
      exact why
    exact fun yes => ⟨_,rfl,yes⟩
  have same :
      (r.view read).attachment x up t ↔
      (r.p.context r.power (read t)).attachment x up (r.scene t) := by
    rw [V.Context.attachmentIff,V.Context.attachmentIff,cause]
    cases up <;> exact Iff.rfl
  rw [same]
  constructor
  · intro here v eq
    obtain ⟨_,active,_⟩ := (r.p.causeIff _ _ _ _).mp
      ((V.Context.attachmentIff _ _ _ _).mp here).2 v eq
    exact active
  intro known
  have act := (works _ (known _ rfl)).1
  apply (thirdPartyReports (mind := r.mind) r.yes r.no r.change r.p r.count r.tests
    (read t) r.size r.reports act).mpr
  exact ⟨fun v eq => propext (iff_of_true ⟨up,act⟩ ⟨up,(works v (known v eq)).1⟩),
    fun v eq => (works v (known v eq)).2⟩

/-- Adding detail to a description can preserve all the old
credit. This direction needs no assumption about resolution. -/
theorem refineView (first : T → S → M) (later : T → S → N)
    (finer : ∀ t v, later t (r.scene t) = later t v → first t (r.scene t) = first t v)
    (t : T) (old : (r.view first).attachment x up t) :
    (r.view later).attachment x up t := by
  obtain ⟨feel,a,eq,why⟩ := (V.Context.attachmentIff _ _ _ _).mp old
  change (t,first t (r.scene t)) = a at eq
  subst a
  apply (V.Context.attachmentIff _ _ _ _).mpr
  exact ⟨by cases up <;> exact feel,_,rfl,fun v same => why v (finer t v same)⟩

/-- A different comparison counts units assigned to each cause.
The new musician need only be identified on one passage. If the first
description allowed every other musician to be absent on each passage,
all prior credit was the first musician's. At fixed total credit the
decrease equals the new allocation to everyone else, even when the
original musician is still credited on every passage. -/
theorem shares [DecidableEq Y] {first : T → S → M} {later : T → S → N}
    (a : Division (r.view first) up) (b : Division (r.view later) up)
    (different : y ≠ x)
    (only : ∀ t z, z ≠ x → r.omission first z t)
    (works : r.effective y up) {ts : List T} {t : T} (included : t ∈ ts)
    (fresh : r.identifies later y t) (fixed : b.total ts = a.total ts) :
    let rest := amount (b.elsewhere x) ((r.view later).feeling up) ts
    a.strength x ts = b.strength x ts + rest ∧ b.strength x ts < a.strength x ts := by
  intro rest
  have zero : amount (a.elsewhere x) ((r.view first).feeling up) ts = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨v,_,feel,gain⟩ := (amountPositive _ _ _).mp pos
    obtain ⟨z,ne,credit⟩ := (a.other x v feel).mp gain
    obtain ⟨w,same,no⟩ := only v z ne
    exact no (r.required first v credit w same)
  have pos : 0 < rest := by
    obtain ⟨feel,credit⟩ := (V.Context.attachmentIff _ _ _ _).mp
      ((r.identified later t works).mpr fresh)
    exact (amountPositive _ _ _).mpr ⟨t,included,feel,(b.other x t feel).mpr ⟨y,different,credit⟩⟩
  have early := a.account x ts
  rw [zero,Nat.add_zero] at early
  have sum := early.symm.trans (fixed.symm.trans (b.account x ts))
  exact ⟨sum,by rw [sum]; exact Nat.lt_add_of_pos_right pos⟩

end Series
end ChangedAttribution
open ChangedAttribution

/-- III.48 on the pictured interventions of III.22. Both actors
can contribute to the same change. A new report identifying the
other actor removes precisely the portions on which it admits an
alternative without the first, under the specified difference tests.
The number of portions and their weights are free. -/
theorem changedAttribution (r : Series X Y S Z T)
    (first : T → S → M) (later : T → S → N) (different : y ≠ x)
    (left : r.effective x up) (right : r.effective y up)
    (old : ∀ t, r.identifies first x t) (fresh : ∀ t, r.identifies later y t) :
    let before := (r.view first).attachment x up
    let after := (r.view later).attachment x up
    let lost := r.omission later x
    (∀ t, before t ∧ (r.view later).attachment y up t) ∧
    (∀ t, after t ↔ ¬ lost t) ∧
    ((¬ ∃ t, after t) ↔ ∀ t, lost t) ∧
    (properPart after before ↔ ∃ t, lost t) ∧
    (∀ t, lost t → ∃ v, r.p.active v y ∧ ¬ r.p.active v x ∧ y ≠ x ∧
      later t (r.scene t) = later t v) ∧
    ∀ weight ts,
      amount weight before ts = amount weight after ts + amount weight lost ts ∧
      (amount weight after ts < amount weight before ts ↔ ∃ t ∈ ts, lost t ∧ 0 < weight t) := by
  intro before after lost
  have past (t) : before t := (r.identified first t left).mpr (old t)
  have now (t) : after t ↔ ¬ lost t := by
    rw [show after t ↔ _ from r.identified later t left]
    exact ⟨fun yes ⟨v,eq,no⟩ => no (yes v eq),fun no v eq =>
      Classical.byContradiction fun absent => no ⟨v,eq,absent⟩⟩
  have same (t) : (r.view later).feeling up t ↔ (r.view first).feeling up t := by
    cases up <;> exact Iff.rfl
  have transfer (t) (felt : (r.view first).feeling up t) :
      (r.view later).cause x t ↔ (r.view first).cause x t ∧ ¬ lost t := by
    have earlier := ((V.Context.attachmentIff _ _ _ _).mp (past t)).2
    rw [and_iff_right earlier,← now]
    exact ⟨fun yes => (V.Context.attachmentIff _ _ _ _).mpr ⟨(same t).mpr felt,yes⟩,
      fun yes => ((V.Context.attachmentIff _ _ _ _).mp yes).2⟩
  obtain ⟨_,none,part,balance⟩ := (III.p48 _ _ x up same).2.2.2 lost transfer
  have eq : (fun t => before t ∧ lost t) = lost :=
    funext fun t => propext (and_iff_right (past t))
  refine ⟨fun t => ⟨past t,(r.identified later t right).mpr (fresh t)⟩,now,
    none.trans ⟨fun all t => all _ (past t),fun all t _ => all t⟩,
    part.trans ⟨fun ⟨t,_,gone⟩ => ⟨t,gone⟩,fun ⟨t,gone⟩ => ⟨t,past t,gone⟩⟩,
    fun t ⟨v,here,out⟩ => ⟨v,fresh t v here,out,different,here⟩,?_⟩
  intro weight ts
  obtain ⟨add,lt⟩ := balance weight ts
  rw [← eq]
  exact ⟨add,lt⟩

end Ethica.Proofs.III
