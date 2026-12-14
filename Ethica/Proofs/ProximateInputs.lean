import Ethica.Proofs.OriginOfAction
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.III.OriginOfAction

open I II I.Unobserved

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {inside : X → Prop}
  {edges : X × K → X × K → Prop} {y : X} {j : K}

/-- A uniform claim about a fixed observer, effect, domain of
contributors and graph. Every passion has an unclear immediate input
in that domain, whichever local rule and histories are used. -/
def localizes (p : Production f) (o : Observer i O) (edges : X × K → X × K → Prop)
    (inside : X → Prop) (y : X) (j : K) :=
  ∀ {Act D : Type} (t : History f W Act) (m : Mechanism f Act K D),
    m.uses = edges → Operation p t m → passion o t m y j →
      ∃ x k, edges (x,k) (y,j) ∧ inside x ∧ ¬ clear o t m x k

/-- Reuse I.33's two solutions of one law on the observer's own
worlds. Only the chosen indistinguishable world uses the second
solution. All selected proximate answers are constant everywhere.
One unselected proximate answer changes, which suffices even when
the effect's answer itself is fixed. -/
theorem missed (h : Ground f) (p : Production f)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1)
    {v : W} (same : view o o.now = view o v) (ne : o.now ≠ v)
    (miss : ¬ reaches edges inside y j) :
    ∃ (t : History f W (K → Prop)) (m : Mechanism f (K → Prop) K Prop),
      m.uses = edges ∧ Operation p t m ∧ passion o t m y j ∧
      ∀ x k, edges (x,k) (y,j) → inside x → ∀ s, value t m x k s = False := by
  classical
  let seen := fun a : X × K => edges a (y,j) ∧ inside a.1
  have gap : ∃ a, edges a (y,j) ∧ escapes edges seen a := by
    apply Classical.byContradiction
    intro none
    apply miss
    intro c start steps
    exact Classical.byContradiction fun no =>
      none ⟨c 0,start,c,rfl,fun n => ⟨steps n,fun hit => no ⟨n,hit⟩⟩⟩
  obtain ⟨⟨x,k⟩,used,esc⟩ := gap
  obtain ⟨g,root⟩ := I.root h
  let index (s : W) := decide (s = v)
  let u := histories edges seen root
  let m := propagate edges seen causal
  let t : History f W (K → Prop) := {
    initial := o.now
    source := u.source ∘ index
    divine s := u.divine (index s)
    present := u.present ∘ index
    acts := u.acts ∘ index
    event := u.event
    precedes := u.precedes ∘ index }
  have op : Operation p t m := by
    have law := Unobserved.operation p edges seen causal root
    exact ⟨fun s => law.law (index s),law.realizes,law.represent,
      law.separate,fun s => law.manifest (index s)⟩
  have answer (s z l) : value t m z l s = bit edges seen (index s) z l :=
    (readIff h op _ _ _ _).mp ⟨bit edges seen (index s) z,rfl,rfl⟩
  refine ⟨t,m,rfl,op,(origins h op o _ _).2.mpr ⟨x,k,used,?_⟩,?_⟩
  · intro known
    have eq := known v same
    rw [answer,answer] at eq
    simp [bit,index,ne,esc] at eq
  · intro z l edge member s
    have blocked : ¬ escapes edges seen (z,l) :=
      fun free => hidden edges seen free ⟨edge,member⟩
    simp [answer,bit,blocked]

/-- The only exceptional observer already distinguishes the
actual world from every other world. No second world is assumed. -/
theorem localizesIff (h : Ground f) (p : Production f)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1) :
    localizes p o edges inside y j ↔
      reaches edges inside y j ∨ ∀ v, view o o.now = view o v → o.now = v := by
  constructor
  · intro all
    by_cases hit : reaches edges inside y j
    · exact .inl hit
    right
    intro v same
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,m,eq,op,pass,fixed⟩ := missed h p causal same ne hit
    obtain ⟨x,k,edge,member,no⟩ := all t m eq op pass
    exact no (fun s _ => (fixed x k edge member _).trans (fixed x k edge member s).symm)
  · rintro (cover|unique) Act D t m rfl op pass
    · exact locate h op cover pass
    · obtain ⟨v,same,diff⟩ := pass
      exact (diff (congrArg (account t m y j) (unique v same))).elim

end Ethica.Proofs.III.OriginOfAction
