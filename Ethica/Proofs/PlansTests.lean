import Ethica.Proofs.RepriseTests
import Ethica.Proofs.FiniteOutlook

namespace Ethica.Proofs.III.PlansTests

open EndeavourTests RepriseTests

/-- A deterministic forecast, indexed by a positive mode of
the Part I witness. The causal path can have several steps. -/
def options (allowed : Nat → Prop) (includes : Nat → Nat → Prop) : Plans good Nat Nat where
  choices := ⟨fun b u => b = true ∧ Nat.lt 0 u ∧ allowed u⟩
  expects u w := w = u
  includes := includes

theorem ready (allowed : Nat → Prop) (includes : Nat → Nat → Prop) (u : Nat) :
    (options allowed includes).ready u ↔ 0 < u ∧ allowed u := by
  refine ⟨fun h => h.1.2,fun h => ⟨⟨rfl,h⟩,?_,u,rfl⟩⟩
  exact ((options allowed includes).individual (back.onTargets _) u ⟨rfl,h⟩).mpr
    (back 1 u (Or.inr (Nat.ne_of_gt h.1)))

theorem secured (allowed : Nat → Prop) (includes : Nat → Nat → Prop) (u x : Nat) :
    (options allowed includes).secures u x ↔ includes u x :=
  ⟨fun h => h u rfl,by rintro h _ rfl; exact h⟩

noncomputable abbrev showAt (s : Nat → Prop) := concert s later false false

theorem availableIff (s : Nat → Prop) (start : s 0) (p : Plans good Nat Nat)
    (g : Nat → Prop) (some : ∃ x, g x) (subset : ∀ x, g x → s x) :
    p.intends (showAt s) g ↔ p.covers g :=
  (practice (s := s) (t := later) (happy := false) start (Or.inl rfl)
    (Or.inr rfl) p (back.onTargets _)).2.1 g ⟨some,subset⟩

def setting (k : Nat) (x : Nat) := x < k
def omitOne (k : Nat) := options (· ≤ k) (fun u x => x+1 ≠ u)

/-- For every finite size at least two, all nonempty proper
subsets can be pursued. Each operation loses a different detail. -/
theorem everyProper (k : Nat) (enough : 2 ≤ k) :
    let e := showAt (setting k)
    let p := omitOne k
    (e.scene (setting k)).affirms ∧
    (∀ g, e.part 0 g → (p.intends e g ↔ ∃ x, x < k ∧ ¬ g x)) ∧
    (∀ x, x < k → p.intends e (· = x)) ∧
    p.finite (setting k) ∧ ¬ p.directed ∧ ¬ p.intends e (setting k) := by
  intro e p
  have first : setting k 0 := (by omega : 0 < k)
  have instanceOf36 := practice (s := setting k) (t := later) (happy := false) first
    (Or.inl rfl) (Or.inr rfl) p (back.onTargets _)
  have iff (g) (part : e.part 0 g) : p.intends e g ↔ ∃ x, x < k ∧ ¬ g x := by
    rw [instanceOf36.2.1 _ part]
    constructor
    · rintro ⟨u,ok,all⟩
      change Nat at u
      have limits : 0 < u ∧ u ≤ k := (ready _ _ u).mp ok
      exact ⟨u-1,by omega,fun h => ((secured _ _ u _).mp (all (u-1) h))
        (Nat.sub_add_cancel limits.1)⟩
    · rintro ⟨x,lt,missing⟩
      refine ⟨x+1,(ready _ _ _).mpr ⟨Nat.succ_pos _,lt⟩,fun y want => (secured _ _ _ _).mpr ?_⟩
      exact fun eq => missing ((Nat.succ.inj eq) ▸ want)
  have each (x : Nat) (inRange : x < k) : p.intends e (· = x) := by
    apply (iff (· = x) ⟨⟨x,rfl⟩,by rintro _ rfl; exact inRange⟩).mpr
    by_cases zero : x = 0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,Ne.symm zero⟩
  have finite : p.finite (setting k) :=
    Or.inl ⟨List.range k,fun _ h => List.mem_range.mpr h⟩
  have no : ¬ p.intends e (setting k) := by
    intro all
    obtain ⟨_,lt,absent⟩ := (iff _ ⟨⟨0,first⟩,fun _ => id⟩).mp all
    exact absent lt
  exact ⟨instanceOf36.1,iff,each,finite,fun join => no ((instanceOf36.2.2 join finite).mpr each),no⟩

def longer := options (fun _ => True) (fun u x => x < u)

theorem compatible : longer.directed := by
  intro u v left right
  change Nat at u v
  rcases Nat.le_total u v with le|le
  · refine ⟨v,right,fun x h => h.elim (fun ok => ?_) id⟩
    exact (secured (fun _ => True) (fun a b => b < a) _ _).mpr (Nat.lt_of_lt_of_le ((secured (fun _ => True) (fun a b => b < a) _ _).mp ok) le)
  · refine ⟨u,left,fun x h => h.elim id (fun ok => ?_)⟩
    exact (secured (fun _ => True) (fun a b => b < a) _ _).mpr (Nat.lt_of_lt_of_le ((secured (fun _ => True) (fun a b => b < a) _ _).mp ok) le)

/-- An unbounded menu of paths, on the same finite-capacity
bodies, can cover every finite selection and still have no top. -/
theorem noLastPlan :
    let e := showAt allNotes
    (e.scene allNotes).affirms ∧ longer.directed ∧
    (∀ xs : List Nat, xs ≠ [] → longer.intends e (· ∈ xs)) ∧
    (∀ x, longer.intends e (· = x)) ∧
    ¬ longer.intends e allNotes ∧ ¬ longer.finite allNotes := by
  intro e
  have instanceOf36 := practice (s := allNotes) (t := later) (happy := false) trivial
    (Or.inl rfl) (Or.inr rfl) longer (back.onTargets _)
  have sample (xs : List Nat) (some : xs ≠ []) : longer.intends e (· ∈ xs) := by
    obtain ⟨m,bound⟩ := Outlook.ceiling xs
    have present : ∃ x, x ∈ xs := by cases xs <;> simp_all
    apply (availableIff allNotes trivial _ _ present (fun _ _ => trivial)).mpr
    exact ⟨m+1,(ready _ _ _).mpr ⟨Nat.succ_pos _,trivial⟩,
      fun x mem => (secured (fun _ => True) (fun a b => b < a) _ _).mpr (Nat.lt_succ_of_le (bound x mem))⟩
  have each (x) : longer.intends e (· = x) := by
    simpa only [List.mem_singleton] using sample [x] (by simp)
  have none : ¬ longer.intends e allNotes := by
    intro aim
    obtain ⟨u,_,all⟩ := (availableIff allNotes trivial _ _ ⟨0,trivial⟩ (fun _ => id)).mp aim
    exact Nat.lt_irrefl u ((secured (fun _ => True) (fun a b => b < a) _ _).mp (all u trivial))
  exact ⟨instanceOf36.1,compatible,sample,each,none,
    fun bound => none ((instanceOf36.2.2 compatible bound).mpr (fun x _ => each x))⟩

/-- One present modification can serve an unbounded description.
The previous obstruction concerns the menu of operations as well
as the number of things originally seen. -/
theorem oneMovement :
    let p := options (· = 2) (fun _ _ => True)
    let e := showAt allNotes
    (∀ u, p.ready u → good.activity (good.option true) u) ∧
    p.finite allNotes ∧ p.intends e allNotes := by
  intro p e
  have localOp (u) (ok : p.ready u) : good.activity (good.option true) u := ok.1.2.2
  have bound := p.finiteAt allNotes _ localOp
  have join : p.directed := fun u _ left _ => ⟨u,left,fun _ _ _ _ => trivial⟩
  have instanceOf36 := practice (s := allNotes) (t := later) (happy := false) trivial
    (Or.inl rfl) (Or.inr rfl) p (back.onTargets _)
  refine ⟨localOp,bound,(instanceOf36.2.2 join bound).mpr (fun x _ => ?_)⟩
  apply (availableIff allNotes trivial _ (· = x) ⟨x,rfl⟩ (fun _ _ => trivial)).mpr
  exact ⟨(2 : Nat),(ready _ _ 2).mpr ⟨by decide,rfl⟩,fun _ _ _ _ => trivial⟩

end Ethica.Proofs.III.PlansTests
