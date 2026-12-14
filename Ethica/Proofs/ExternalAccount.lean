import Ethica.Proofs.OriginOfAction

namespace Ethica.Proofs.IV

open I II III.OriginOfAction PartII

variable {X A W O Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act K D}
  {own : X → Prop} {j : K}

namespace ExternalAccount

/-- Only regresses staying entirely within the subject need meet an
answer settled at the first idea. Start with the *inputs* to the
exercise. Its output can be clear even when its production is obscure. -/
def Covered (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K D)
    (own : X → Prop) (j : K) :=
  ∀ c : Nat → X × K, m.uses (c 0) (i.idea o.subject,j) →
    (∀ n, m.uses (c (n+1)) (c n)) → (∀ n, own (c n).1) →
    ∃ n, clear o t m (c n).1 (c n).2

/-- An input entering the subject, on a route to this particular
exercise. The rest of that route stays inside. -/
def Enters (m : Mechanism f Act K D) (own : X → Prop) (y : X) (j : K)
    (x : X) (k : K) :=
  ¬ own x ∧ Path (fun u v : X × K => m.uses u v ∧ own v.1) (x,k) (y,j)

theorem requires {y x : X} {k : K} (h : Ground f) (entry : Enters m own y j x k) :
    Path f.cause x y ∧ Involves f y x := by
  have path : Path f.cause x y :=
    map_path Prod.fst _ _ (fun u v e => m.causal u v e.1) entry.2
  refine ⟨path,?_⟩
  have rest {u v : X} (way : Path f.cause u v) :
      ∀ z, Involves f u z → Involves f v z := by
    induction way with
    | edge e => exact fun _ => .via (h.cognition _ _ e)
    | step e _ ih => exact fun z need => ih z (.via (h.cognition _ _ e) need)
  exact rest path x (.self x)

/-- With no varying input at the boundary, trace the difference
back inside the subject. No finiteness or coverage is needed. -/
theorem varyingChain (h : Ground f) (op : Operation p t m)
    (member : own (i.idea o.subject))
    (v : W)
    (diff : account t m (i.idea o.subject) j o.now ≠ account t m (i.idea o.subject) j v)
    (none : ¬ ∃ x k, Enters m own (i.idea o.subject) j x k ∧
      value t m x k o.now ≠ value t m x k v) :
    ∃ c : Nat → X × K, m.uses (c 0) (i.idea o.subject,j) ∧
      (∀ n, m.uses (c (n+1)) (c n)) ∧
      (∀ n, own (c n).1 ∧ Path (fun u w : X × K => m.uses u w ∧ own w.1)
        (c n) (i.idea o.subject,j)) ∧
      ∀ n, value t m (c n).1 (c n).2 o.now ≠ value t m (c n).1 (c n).2 v := by
  have lost : ∃ z, m.uses z (i.idea o.subject,j) ∧ Varies t m o.now v z := by
    apply Classical.byContradiction
    intro absent
    exact diff ((accountIff h op).mpr (fun x k edge => Classical.byContradiction
      fun no => absent ⟨(x,k),edge,no⟩))
  obtain ⟨z,used,change⟩ := lost
  obtain ⟨_,rt,all⟩ := I.totalOperation h p op
  have src := (rt.1.2 _ (t.divine o.now).1).trans (rt.1.2 _ (t.divine v).1).symm
  obtain ⟨c,start,chain⟩ := traceFrom op.law src all change
  have first : m.uses (c 0) (i.idea o.subject,j) := start.symm ▸ used
  have varies (n : Nat) : value t m (c n).1 (c n).2 o.now ≠ value t m (c n).1 (c n).2 v := by
    intro eq
    apply (chain n).2
    intro d
    rw [readIff h op,readIff h op,eq]
  have inside (n : Nat) : own (c n).1 ∧
      Path (fun u w : X × K => m.uses u w ∧ own w.1) (c n) (i.idea o.subject,j) := by
    suffices path : Path (fun u w : X × K => m.uses u w ∧ own w.1) (c n)
        (i.idea o.subject,j) from
      ⟨Classical.byContradiction (fun out => none ⟨_,_,⟨out,path⟩,varies n⟩),path⟩
    induction n with
    | zero => exact .edge ⟨first,member⟩
    | succ n ih =>
      have localMember : own (c n).1 :=
        Classical.byContradiction fun out => none ⟨_,_,⟨out,ih⟩,varies n⟩
      exact .step ⟨(chain n).1,localMember⟩ ih
  exact ⟨c,first,fun n => (chain n).1,inside,varies⟩

/-- The very alternative that defeats explanation by the first idea
also witnesses a different contribution at an entry point. -/
theorem departure (h : Ground f) (op : Operation p t m)
    (member : own (i.idea o.subject)) (cover : Covered o t m own j)
    (v : W) (same : view o o.now = view o v)
    (diff : account t m (i.idea o.subject) j o.now ≠ account t m (i.idea o.subject) j v) :
    ∃ x k, Enters m own (i.idea o.subject) j x k ∧
      value t m x k o.now ≠ value t m x k v := by
  apply Classical.byContradiction
  intro none
  obtain ⟨c,first,chain,inside,varies⟩ := varyingChain h op member v diff none
  obtain ⟨n,known⟩ := cover c first chain (fun n => (inside n).1)
  exact varies n (known v same)

end ExternalAccount

open ExternalAccount

/-- IV.2, concerning this exercise of the constitutive idea. The
subject can contain several determinants. The first idea's view
together with the entering answers settles the account. At least
one such answer is needed in the sense that it varies on a pair
the view alone cannot separate. No unique cause is inferred. -/
theorem p2 (h : Ground f) (op : Operation p t m)
    (member : own (i.idea o.subject)) (cover : Covered o t m own j)
    (pass : passion o t m (i.idea o.subject) j) :
    First o.toActivity (i.idea o.subject) ∧
    (∃ g, Root f g ∧ f.inside (i.idea o.subject) g ∧ i.idea o.subject ≠ g) ∧
    (∃ x k, Enters m own (i.idea o.subject) j x k ∧ Path f.cause x (i.idea o.subject) ∧
      Involves f (i.idea o.subject) x ∧ ¬ clear o t m x k) ∧
    (∀ v, view o o.now = view o v →
      (∀ x k, Enters m own (i.idea o.subject) j x k → value t m x k o.now = value t m x k v) →
      account t m (i.idea o.subject) j o.now = account t m (i.idea o.subject) j v) := by
  obtain ⟨v,same,diff⟩ := pass
  obtain ⟨x,k,entry,changed⟩ := departure h op member cover v same diff
  obtain ⟨path,need⟩ := requires h entry
  obtain ⟨g,rooted⟩ := I.root h
  refine ⟨(firstIdea _ o.a3 o.focus _).mpr rfl,⟨g,rooted,(rooted.2 _).1,?_⟩,
    ⟨x,k,entry,path,need,fun known => changed (known v same)⟩,?_⟩
  · intro eq
    have sub : Substance f (i.idea o.subject) := eq.symm ▸ rooted.1.1.1
    exact entry.1 ((involvesSelf f sub need).symm ▸ member)
  · intro w agree equal
    apply Classical.byContradiction
    intro no
    obtain ⟨a,b,boundary,change⟩ := departure h op member cover w agree no
    exact change (equal a b boundary)

end Ethica.Proofs.IV
