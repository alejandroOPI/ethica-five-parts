import Ethica.Proofs.Sustaining

namespace Ethica.Proofs.III.MotionReturn

open I PartII PartIII Sustaining

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y : X} {moves : List (X × X)}

/-- Each occurrence records one unit passed from the first participant
to the second. Repeated transfers count. The list need not enumerate
the modes of the frame. -/
def accounts [DecidableEq X] (moves : List (X × X)) (before after : X → Nat) :=
  ∀ z, before z + (moves.map Prod.snd).count z = after z + (moves.map Prod.fst).count z

def proportional (before after : X → Nat) :=
  ∀ x y, before x * after y = after x * before y

private theorem noExcess [DecidableEq X] {a b : List X}
    (same : a.length = b.length) (le : ∀ z, a.count z ≤ b.count z) : a.Perm b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    have mem : x ∈ b := List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (by simp)) (le x))
    obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
    have perm : (u ++ x :: v).Perm (x :: (u ++ v)) := List.perm_middle
    rw [perm.length_eq] at same
    refine ((ih (Nat.succ.inj same) ?_).cons x).trans perm.symm
    intro z
    have h := le z
    rw [perm.count_eq] at h
    simp only [List.count_cons] at h
    omega

/-- The proportions rule out a strict gain here and a strict loss
there. The counts of senders and recipients have the same total,
so even weak dominance forces equality, including at zero stock. -/
theorem balanced [DecidableEq X] {before after : X → Nat}
    (book : accounts moves before after) (ratio : proportional before after) :
    (moves.map Prod.fst).Perm (moves.map Prod.snd) := by
  by_cases gain : ∀ x, before x ≤ after x
  · exact noExcess (by simp) fun z => by have := book z; have := gain z; omega
  obtain ⟨x,loss⟩ := Classical.not_forall.mp gain
  apply List.Perm.symm
  apply noExcess (by simp)
  intro y
  have decr : after y ≤ before y := by
    apply Classical.byContradiction
    intro inc
    have more := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge loss)
      (by omega : 0 < after y)
    have le := Nat.mul_le_mul_left (after x) (Nat.le_of_lt (Nat.lt_of_not_ge inc))
    exact (Nat.ne_of_lt (Nat.lt_of_le_of_lt le more)) (ratio x y).symm
  have := book y
  omega

/-- For a closed set, every transfer out of a member lands inside.
Equality of counts then rules out any entry from outside. -/
private theorem closedCount (p : X → Bool) (l : List (X × X))
    (closed : ∀ a b, (a,b) ∈ l → p a = true → p b = true) :
    (l.map Prod.fst).countP p ≤ (l.map Prod.snd).countP p ∧
    ((l.map Prod.fst).countP p = (l.map Prod.snd).countP p →
      ∀ a b, (a,b) ∈ l → p b = true → p a = true) := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨le,back⟩ := ih (fun a b mem => closed a b (List.mem_cons_of_mem _ mem))
    simp only [List.countP_map] at le back ⊢
    have step := closed u v (by simp)
    simp only [List.countP_cons,Function.comp_apply]
    constructor
    · by_cases hu : p u = true <;> by_cases hv : p v = true <;> simp [hu,hv] at step ⊢ <;> omega
    intro eq a b mem on
    rcases List.mem_cons.mp mem with h|h
    · cases h
      by_cases hit : p u = true
      · exact hit
      simp [on,hit] at eq
      omega
    · exact back (by by_cases hu : p u = true <;> by_cases hv : p v = true <;> simp [hu,hv] at step eq <;> omega)
        a b h on

/-- A standing cause may have no transfer on record. Restrict I.28
and the return path to the causes that actually participate. -/
def round (q : Scope f Nat) (moves : List (X × X)) : Scope f Nat :=
  { q with via := fun a b => q.via a b ∧ (a,b) ∈ moves }

def valid (q : Scope f Nat) (moves : List (X × X)) :=
  ∀ a b, (a,b) ∈ moves → Link q a b

theorem recorded (ok : valid q moves) (mem : (x,y) ∈ moves) :
    Link (round q moves) x y := by
  obtain ⟨ne,mode,via,cause⟩ := ok x y mem
  exact ⟨ne,mode,⟨via,mem⟩,cause⟩

theorem returns (ok : valid q moves)
    (even : (moves.map Prod.fst).Perm (moves.map Prod.snd)) (mem : (x,y) ∈ moves) :
    Path (Link (round q moves)) y x := by
  classical
  let reaches := fun z => z = y ∨ Path (Link (round q moves)) y z
  let p := fun z => decide (reaches z)
  have closed : ∀ a b, (a,b) ∈ moves → p a = true → p b = true := by
    intro a b hit on
    apply decide_eq_true
    rcases (of_decide_eq_true on : reaches a) with rfl|path
    · exact .inr (.edge (recorded ok hit))
    · exact .inr (extend path (recorded ok hit))
  have entry := (closedCount p moves closed).2 (even.countP_eq p) x y mem
    (decide_eq_true (Or.inl rfl))
  exact (of_decide_eq_true entry : reaches x).resolve_left (ok x y mem).1

theorem forget {a b : X} (edge : Link (round q moves) a b) : Link q a b :=
  ⟨edge.1,edge.2.1,edge.2.2.1.1,edge.2.2.2⟩

theorem forgetPath (path : Path (Link (round q moves)) x y) : Path (Link q) x y := by
  induction path with
  | edge link => exact .edge (forget link)
  | step link _ ih => exact .step (forget link) ih

/-- I.28 supplies an incoming transfer. No loss on deletion of the
recipient, or prior knowledge of a cycle, is required. -/
theorem source [DecidableEq X] (h : Ground f) (laws : DatedLaws q)
    {members : X → Prop} (origin : OriginOn (round q moves) members)
    (mode : ModeWithGap q x) (own : members x) (ok : valid q moves)
    {before after : X → Nat} (book : accounts moves before after)
    (ratio : proportional before after) :
    ∃ u, Link q u x ∧ Path (Link q) x u := by
  have dates : DatedLaws (round q moves) :=
    ⟨laws.absolute,fun _ _ via => laws.transmits _ _ via.1⟩
  obtain ⟨chain,start,_,steps,_⟩ := I.regressFromOrigin h _ dates origin mode own
  have edge : Link (round q moves) (chain 1) x := start ▸ (steps 0).2
  refine ⟨_,forget edge,?_⟩
  have path := returns ok (balanced book ratio) edge.2.2.1.2
  exact forgetPath path

theorem p6OfExchange [DecidableEq X] (h : Ground f) (p : Production f) (laws : DatedLaws q)
    {nature : X → W → N} {world : World X}
    (attack : ExternalDestruction.Exercise q nature world)
    {members : X → Prop} (origin : OriginOn (round q moves) members)
    (mode : ModeWithGap q x) (own : members x) (ok : valid q moves)
    {before after : X → Nat} (book : accounts moves before after)
    (ratio : proportional before after) : Perseveres p q nature world x := by
  obtain ⟨_,edge,path⟩ := source h laws origin mode own ok book ratio
  exact ofSource h p laws attack edge path

end Ethica.Proofs.III.MotionReturn
