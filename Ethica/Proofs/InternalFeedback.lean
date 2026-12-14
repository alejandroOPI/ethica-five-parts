import Ethica.Proofs.ExternalAccount
import Ethica.Proofs.Capacity

namespace Ethica.Proofs.IV.InternalFeedback

open I II III III.OriginOfAction PartII ExternalAccount

variable {X A W O Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act K D}
  {own : X → Prop} {j : K} {n : Nat}

/-- A changing contribution between two members of the subject.
The two histories are fixed throughout a path. The pairs of
questions can differ at successive links. -/
def link (t : History f W Act) (m : Mechanism f Act K D)
    (own : X → Prop) (w v : W) (x y : X) :=
  own x ∧ own y ∧ ∃ k l, m.uses (x,k) (y,l) ∧
    value t m x k w ≠ value t m x k v ∧ value t m y l w ≠ value t m y l v

/-- The cycle is at the level of contributors. The two visits
to a contributor need not have tested the same answer. -/
theorem returns {rel : X → X → Prop} {u : Nat → X}
    (size : Capacity own n) (inside : ∀ k, own (u k))
    (step : ∀ k, rel (u (k+1)) (u k)) :
    ∃ k, k ≤ n ∧ Path rel (u k) (u k) := by
  have reach (a b : Nat) (lt : a < b) : Path rel (u b) (u a) := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases eq : a = b
      · subst a
        exact .edge (step b)
      exact .step (step b) (ih (by omega))
  apply Classical.byContradiction
  intro no
  apply Nat.not_succ_le_self n
  apply size.2
  refine ⟨fun k => u k,fun k => inside k,?_⟩
  intro a b eq
  change u a = u b at eq
  apply Fin.ext
  rcases Nat.lt_trichotomy a.val b.val with lt|same|gt
  · have path := reach _ _ lt
    rw [← eq] at path
    exact (no ⟨a,by omega,path⟩).elim
  · exact same
  have path := reach _ _ gt
  rw [eq] at path
  exact (no ⟨b,by omega,path⟩).elim

/-- A finite subject needs no global coverage assumption to
obtain this disjunction. Start with a particular failure of
explanation. Either an entering answer differs or there is a
cycle of changing internal contributors leading to this output. -/
theorem boundaryOrLoop (h : Ground f) (op : Operation p t m)
    (member : own (i.idea o.subject)) (size : Capacity own n)
    (v : W) (diff : account t m (i.idea o.subject) j o.now ≠
      account t m (i.idea o.subject) j v) :
    (∃ x k, Enters m own (i.idea o.subject) j x k ∧
      value t m x k o.now ≠ value t m x k v) ∨
    ∃ x k, Path (link t m own o.now v) x x ∧
      Path (fun u w : X × K => m.uses u w ∧ own w.1) (x,k) (i.idea o.subject,j) ∧
      value t m x k o.now ≠ value t m x k v := by
  apply Classical.or_iff_not_imp_left.mpr
  intro none
  obtain ⟨c,_,chain,inside,varies⟩ := varyingChain h op member v diff none
  have step (k) : link t m own o.now v (c (k+1)).1 (c k).1 :=
    ⟨(inside _).1,(inside _).1,_,_,chain k,varies _,varies _⟩
  obtain ⟨k,_,loop⟩ := returns (u := fun k => (c k).1) size (fun k => (inside k).1) step
  exact ⟨_,_,loop,(inside k).2,varies k⟩

/-- Only loops of changing answers under this particular view need
be excluded. Neither a finite list of tests nor a bound on the
number of observations of the subject is required. -/
theorem outside (h : Ground f) (op : Operation p t m)
    (member : own (i.idea o.subject)) (size : Capacity own n)
    (safe : ∀ v, view o o.now = view o v → ∀ x, ¬ Path (link t m own o.now v) x x)
    (pass : passion o t m (i.idea o.subject) j) :
    ∃ x k, Enters m own (i.idea o.subject) j x k ∧
      Involves f (i.idea o.subject) x ∧ ¬ clear o t m x k := by
  obtain ⟨v,same,diff⟩ := pass
  rcases boundaryOrLoop h op member size v diff with ⟨x,k,entry,diff⟩|⟨x,_,loop,_⟩
  · exact ⟨x,k,entry,(requires h entry).2,fun ok => diff (ok v same)⟩
  exact (safe _ same _ loop).elim

end Ethica.Proofs.IV.InternalFeedback
