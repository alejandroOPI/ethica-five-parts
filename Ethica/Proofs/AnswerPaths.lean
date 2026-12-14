import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.III.AnswerPaths

open I I.Unobserved

variable {X A W Act K V : Type} {f : Frame X A W} {x : X} {w v : W}
  {t : History f W Act} {m : Mechanism f Act K V}
  {p : Production f} {seen : X × K → V → Prop}

/-- A question can disclose the answer even when it sometimes
falls silent. At most one possible value can go unreported. -/
def decisive (seen : X × K → V → Prop) (i : X × K) :=
  ∀ a b, ¬ seen i a → ¬ seen i b → a = b

/-- At a varying test the actual answers differ, since the law
allows only one act at each history. -/
theorem variation (h : Ground f) (op : Operation p t m) {a b : Act} {k : K}
    (left : t.acts w x a) (right : t.acts v x b)
    (diff : Varies t m w v (x,k)) : m.test a k ≠ m.test b k := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨_,_,one⟩ := (all w x).2
  obtain ⟨_,_,two⟩ := (all v x).2
  intro eq
  apply diff
  intro z
  constructor
  · rintro ⟨c,act,rfl⟩
    exact ⟨b,right,eq.symm.trans (congrArg (fun d => m.test d k)
      ((one _ left).trans (one _ act).symm))⟩
  · rintro ⟨c,act,rfl⟩
    exact ⟨a,left,eq.trans (congrArg (fun d => m.test d k)
      ((two _ right).trans (two _ act).symm))⟩

/-- If only the subject can report, a varying chain must revisit
the subject at a question whose answer is disclosed on one side. -/
theorem distinguishes (h : Ground f) (op : Operation p t m)
    (own : ∀ i z, seen i z → i.1 = x)
    (cover : Covers m.uses (decisive seen) x)
    {a b : Act} (left : t.acts w x a) (right : t.acts v x b) (diff : a ≠ b) :
    ∃ k, m.test a k ≠ m.test b k ∧
      (seen (x,k) (m.test a k) ∨ seen (x,k) (m.test b k)) := by
  obtain ⟨c,start,chain⟩ := traceActs h p op left right diff
  obtain ⟨n,hit⟩ := cover c start fun j => (chain j).1
  have varies := (chain n).2
  generalize c n = i at hit varies
  obtain ⟨y,k⟩ := i
  have eq : y = x := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,_,all⟩ := I.totalOperation h p op
    obtain ⟨_,a',_⟩ := (all w y).2
    obtain ⟨_,b',_⟩ := (all v y).2
    exact variation h op a'.1 b'.1 varies
      (hit _ _ (fun yes => ne (own _ _ yes)) (fun yes => ne (own _ _ yes)))
  subst y
  have ne := variation h op left right varies
  refine ⟨k,ne,Classical.byContradiction fun no => ?_⟩
  exact ne (hit _ _ (fun yes => no (.inl yes)) (fun yes => no (.inr yes)))

/-- A missed chain allows a countermodel on the same frame, worlds,
questions, answer type and input relation. Each escaping question
has its own pair of unreported values. The rule reads the second
value from an earlier escaping question, if any. -/
theorem collisionAcross (p : Production f) {g : X} (divine : Divine f g)
    {uses : X × K → X × K → Prop} (causal : ∀ i j, uses i j → f.cause i.1 j.1)
    (different : w ≠ v) (miss : ¬ Covers uses (decisive seen) x) :
    ∃ (u : History f W (K → V)) (l : Mechanism f (K → V) K V),
      l.uses = uses ∧ (∀ a j, l.test a j = a j) ∧ Operation p u l ∧
      ∃ a b, u.acts w x a ∧ u.acts v x b ∧ a ≠ b ∧
        ∀ y c d, u.acts w y c → u.acts v y d →
          ∀ k, c k = d k ∨ (¬ seen (y,k) (c k) ∧ ¬ seen (y,k) (d k)) := by
  classical
  let free := escapes uses (decisive seen)
  have start : ∃ k, free (x,k) := by
    apply Classical.byContradiction
    intro no
    apply miss
    intro c first steps
    exact Classical.byContradiction fun none => no
      ⟨(c 0).2,c,Prod.ext first rfl,fun n => ⟨steps n,fun yes => none ⟨n,yes⟩⟩⟩
  obtain ⟨k,initial⟩ := start
  have pair (i) (esc : free i) : ∃ a b, a ≠ b ∧ ¬ seen i a ∧ ¬ seen i b := by
    apply Classical.byContradiction
    intro no
    apply hidden uses (decisive seen) esc
    exact fun a b first second => Classical.byContradiction fun ne => no ⟨a,b,ne,first,second⟩
  obtain ⟨fallback,_⟩ := pair _ initial
  have choosePair (i) : ∃ a b, free i → a ≠ b ∧ ¬ seen i a ∧ ¬ seen i b := by
    by_cases esc : free i
    · obtain ⟨a,b,ok⟩ := pair i esc
      exact ⟨a,b,fun _ => ok⟩
    · exact ⟨fallback,fallback,fun yes => (esc yes).elim⟩
  let lo i := Classical.choose (choosePair i)
  let hi i := Classical.choose (Classical.choose_spec (choosePair i))
  have good (i) : free i → lo i ≠ hi i ∧ ¬ seen i (lo i) ∧ ¬ seen i (hi i) :=
    Classical.choose_spec (Classical.choose_spec (choosePair i))
  let act := fun (s : W) (y : X) (j : K) =>
    if s = v ∧ free (y,j) then hi (y,j) else lo (y,j)
  let u : History f W (K → V) := {
    initial := w
    source := fun _ => g
    divine := fun _ => divine
    present := fun _ _ => True
    acts := fun s y a => a = act s y
    event := fun y _ => y
    precedes := fun s => EventOrder f (fun y _ => y) (fun y a => a = act s y) }
  let signal := fun (i : X × K) (r : X → K → V → Prop) =>
    free i ∧ ∃ j, uses j i ∧ free j ∧ r j.1 j.2 (hi j)
  let l : Mechanism f (K → V) K V := {
    test := fun a j => a j
    enabled := fun _ _ => True
    uses := uses
    causal := causal
    answer := fun _ y j r => if signal (y,j) r then hi (y,j) else lo (y,j)
    localAnswer := by
      intro _ y j r s agree
      have eq : signal (y,j) r ↔ signal (y,j) s := by
        constructor <;> rintro ⟨yes,i,edge,esc,on⟩
        · exact ⟨yes,i,edge,esc,(agree _ _ edge _).mp on⟩
        · exact ⟨yes,i,edge,esc,(agree _ _ edge _).mpr on⟩
      simp only [eq] }
  have fits (s y) : Fits u l s y (act s y) := by
    intro j
    have iff : signal (y,j) (Readout u l s) ↔ s = v ∧ free (y,j) := by
      constructor
      · rintro ⟨esc,i,_,next,b,does,eq⟩
        change b = act s i.1 at does
        subst b
        change act s i.1 i.2 = hi i at eq
        exact ⟨Classical.byContradiction fun ne =>
          (good i next).1 (by simpa [act,ne] using eq),esc⟩
      · rintro ⟨rfl,esc⟩
        obtain ⟨i,edge,next⟩ := earlierEscape uses (decisive seen) esc
        refine ⟨esc,i,edge,next,act s i.1,rfl,?_⟩
        change act s i.1 i.2 = hi i
        simp [act,free,next]
    change act s y j = if signal (y,j) (Readout u l s) then hi (y,j) else lo (y,j)
    simp only [iff,act]
  have op : Operation p u l := {
    law := by
      intro s y a
      change a = act s y ↔ _
      exact ⟨fun eq => ⟨trivial,eq.symm ▸ fits s y⟩,
        fun ok => funext fun j => (ok.2 j).trans (fits s y j).symm⟩
    realizes := fun _ _ _ => trivial
    represent := fun d y _ r => ⟨fun j => l.answer d y j r,fun _ => rfl⟩
    separate := fun _ _ => funext
    manifest := fun _ _ _ => trivial }
  refine ⟨u,l,rfl,fun _ _ => rfl,op,act w x,act v x,rfl,rfl,?_,?_⟩
  · intro eq
    exact (good _ initial).1 (by simpa [act,different,initial] using congrFun eq k)
  · rintro y _ _ rfl rfl j
    by_cases esc : free (y,j)
    · exact .inr (by simpa [act,different,esc] using (good _ esc).2)
    · exact .inl (by simp [act,esc])

/-- Restrict the comparison to the actor at the start of the chain. -/
theorem collision (p : Production f) {g : X} (divine : Divine f g)
    {uses : X × K → X × K → Prop} (causal : ∀ i j, uses i j → f.cause i.1 j.1)
    (different : w ≠ v) (miss : ¬ Covers uses (decisive seen) x) :
    ∃ (u : History f W (K → V)) (l : Mechanism f (K → V) K V),
      l.uses = uses ∧ (∀ a j, l.test a j = a j) ∧ Operation p u l ∧
      ∃ a b, u.acts w x a ∧ u.acts v x b ∧ a ≠ b ∧
        ∀ k, a k = b k ∨ (¬ seen (x,k) (a k) ∧ ¬ seen (x,k) (b k)) := by
  obtain ⟨u,l,edges,test,op,a,b,left,right,diff,hidden⟩ :=
    collisionAcross p divine causal different miss
  exact ⟨u,l,edges,test,op,a,b,left,right,diff,hidden x a b left right⟩

end Ethica.Proofs.III.AnswerPaths
