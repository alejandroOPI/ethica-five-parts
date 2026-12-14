import Ethica.Proofs.ExternalDestruction

namespace Ethica.Proofs.III

open I II PartII PartIII ExternalDestruction

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y : X} {w : W} {n : Nat} {nature : X → W → N} {world : World X}

namespace Sustaining

/-- A network of dated contributions. Each member has a supplier
inside. Other suppliers outside the collection are allowed. -/
def supplied (q : Scope f Nat) (members : X → Prop) :=
  ∀ z, members z → ∃ u, members u ∧ Link q u z

/-- No nonempty collection of the remaining members could keep
supplying its own members after this one is withdrawn. -/
def indispensable (q : Scope f Nat) (members : X → Prop) (x : X) :=
  ∀ group : X → Prop, (∀ u, group u → members u) →
    (∃ u, group u) → supplied q group → group x

end Sustaining

open Sustaining

/-- Test membership only at the encounter. Ask if the destructive
source can belong to an internally supplied remainder after deleting
the recipient. Neither the other members nor the recipient are
required to be indispensable to every possible remainder. -/
def CommonSubject.required (q : Scope f Nat) (members : X → Prop) (y x : X) :=
  ∀ group : X → Prop, (∀ u, group u → members u) →
    supplied q group → group y → group x

namespace Sustaining

/-- Remove x and allow any of the remaining members to keep
supplying one another. They cannot collectively retain every
original internal supplier of x. Other groups may persist. -/
def withdrawal (q : Scope f Nat) (members : X → Prop) (x : X) :=
  ∀ group : X → Prop, (∀ z, group z → members z) → supplied q group →
    (∀ z, members z → Link q z x → group z) → group x

theorem indispensable.withdrawal {members : X → Prop}
    (needed : indispensable q members x) (supply : supplied q members) (own : members x) :
    Sustaining.withdrawal q members x := by
  intro group sub work keep
  obtain ⟨u,inside,link⟩ := supply x own
  exact needed group sub ⟨u,keep _ inside link⟩ work

/-- If each supplier could be retained separately after removing
x, the union of all the surviving groups would retain them all. -/
theorem withdrawalIff {members : X → Prop} :
    withdrawal q members x ↔
      ∃ u, members u ∧ Link q u x ∧ CommonSubject.required q members u x := by
  constructor
  · intro loses
    let rest := fun z => ∃ group : X → Prop, (∀ a, group a → members a) ∧
      supplied q group ∧ ¬ group x ∧ group z
    have sub : ∀ z, rest z → members z := fun z ⟨_,incl,_,_,hit⟩ => incl z hit
    have live : supplied q rest := by
      rintro z ⟨g,incl,work,off,hit⟩
      obtain ⟨a,mem,link⟩ := work z hit
      exact ⟨a,⟨g,incl,work,off,mem⟩,link⟩
    have out : ¬ rest x := fun ⟨_,_,_,off,on⟩ => off on
    apply Classical.byContradiction
    intro none
    apply out (loses rest sub live ?_)
    intro u mem link
    apply Classical.byContradiction
    intro absent
    exact none ⟨u,mem,link,fun g incl work hit =>
      Classical.byContradiction fun off => absent ⟨g,incl,work,off,hit⟩⟩
  · rintro ⟨u,inside,link,need⟩ group sub work keep
    exact need group sub work (keep u inside link)

/-- A test of *how* a subject helps sustain itself. It must
supply another mode which feeds back into its own supply.
A Link is a standing condition at each date. No event is required
to bring about its own earlier occurrence. -/
def contributes (q : Scope f Nat) (x : X) := ∃ y, Link q x y ∧ Path (Link q) y x

theorem extend {z : X} (path : Path (Link q) x y) (edge : Link q y z) :
    Path (Link q) x z := by
  induction path with
  | edge first => exact .step first (.edge edge)
  | step first _ ih => exact .step first (ih edge)

/-- Members unreachable from x can supply one another without
it. If a specified member cannot persist among them, x reaches it. -/
theorem reachesRequired {members : X → Prop} (supply : supplied q members)
    (needed : CommonSubject.required q members y x) (inside : members y)
    (diff : y ≠ x) : Path (Link q) x y := by
  let missed := fun u => members u ∧ u ≠ x ∧ ¬ Path (Link q) x u
  apply Classical.byContradiction
  intro no
  have alone : supplied q missed := by
    rintro b ⟨hb,_,unreached⟩
    obtain ⟨a,ha,ab⟩ := supply b hb
    refine ⟨a,⟨ha,fun eq => unreached (.edge (eq ▸ ab)),?_⟩,ab⟩
    exact fun path => unreached (extend path ab)
  exact (needed missed (fun _ m => m.1) alone ⟨inside,diff,no⟩).2.1 rfl

theorem reaches {members : X → Prop} (supply : supplied q members)
    (needed : indispensable q members x) (z : X) (mem : members z) : Path (Link q) x z := by
  obtain ⟨u,hu,edge⟩ := supply z mem
  by_cases eq : u = x
  · exact .edge (eq ▸ edge)
  have need : CommonSubject.required q members u x :=
    fun g sub work hit => needed g sub ⟨u,hit⟩ work
  exact extend (reachesRequired supply need hu eq) edge

/-- Select a supplier without presupposing a return path. -/
theorem returningSource {members : X → Prop} (supply : supplied q members)
    (loss : withdrawal q members x) :
    ∃ u, members u ∧ Link q u x ∧ Path (Link q) x u := by
  obtain ⟨u,inside,edge,need⟩ := withdrawalIff.mp loss
  exact ⟨u,inside,edge,reachesRequired supply need inside edge.1⟩

theorem contributionFrom {u : X} (link : Link q u x) (give : Path (Link q) x u) :
    contributes q x := by
  cases give with
  | edge edge => exact ⟨_,edge,.edge link⟩
  | step edge rest => exact ⟨_,edge,extend rest link⟩

theorem contributesOfWithdrawal {members : X → Prop} (supply : supplied q members)
    (loss : withdrawal q members x) : contributes q x := by
  obtain ⟨u,_,link,give⟩ := returningSource supply loss
  exact contributionFrom link give

theorem returns {members : X → Prop} (supply : supplied q members)
    (needed : indispensable q members x) (own : members x) : contributes q x := by
  cases reaches supply needed x own with
  | edge link => exact (link.1 rfl).elim
  | step link path => exact ⟨_,link,path⟩

theorem transmits (laws : DatedLaws q) (path : Path (Link q) y x) (w : W) (n : Nat) :
    q.present y w n → q.present x w n := by
  induction path with
  | edge edge => exact laws.transmits _ _ edge.2.2.1 w n
  | step edge _ ih => exact fun live => ih (laws.transmits _ _ edge.2.2.1 w n live)

/-- A different obstruction from the loss of a supplier. An
infinite regress that never returns can supply x without using x. -/
theorem bypass (h : Ground f) (laws : DatedLaws q) (live : LiveAt q w n)
    (mode : ModeWithGap q x) (here : q.present x w n) (idle : ¬ contributes q x) :
    ∃ group, supplied q group ∧ ¬ group x ∧ (∀ z, group z → q.present z w n) ∧
      ∃ z, group z ∧ Link q z x := by
  obtain ⟨chain,start,on,step,_⟩ := I.regressFromOrigin h q laws live mode here
  have path (j : Nat) : Path (Link q) (chain (j+1)) x := by
    induction j with
    | zero => exact .edge (start ▸ (step 0).2)
    | succ j ih => exact .step (step (j+1)).2 ih
  refine ⟨fun z => ∃ j, chain (j+1) = z,?_,?_,?_,chain 1,⟨0,rfl⟩,start ▸ (step 0).2⟩
  · rintro z ⟨j,rfl⟩
    exact ⟨_,⟨j+1,rfl⟩,(step (j+1)).2⟩
  · rintro ⟨j,eq⟩
    have loop : Path (Link q) x x := eq ▸ path j
    cases loop with
    | edge link => exact link.1 rfl
    | step link rest => exact idle ⟨_,link,rest⟩
  · rintro _ ⟨j,rfl⟩
    exact on _

/-- The very contribution that is lost at the fatal date can
continue through that date with the thing's nature unchanged. The
opposing cause, by contrast, cannot be retained at the start. -/
theorem challengedFrom (laws : DatedLaws q) (attack : ExternalDestruction.Exercise q nature world)
    (danger : world.canDestroy y x) {u : X} (source : Link q u x)
    (giveTo : Path (Link q) x u) :
    ¬ world.internalTo y x ∧ ¬ Compatible world y x ∧
    ∃ z w v n t, Link q x z ∧ Path (Link q) z x ∧ n < t ∧
      q.present y w n ∧ ¬ q.present y v n ∧ nature x w = nature x v ∧
      Loss q x w n t ∧ Loss q z w n t ∧
      q.present z v n ∧ q.present z v t ∧ q.present x v t := by
  obtain ⟨w,n,t,e,lt,_,here,hit,cause,block,step,common⟩ := attack.witness y x danger
  have provide := transmits laws giveTo
  have start := provide w n here
  have loss : Loss q x w n t :=
    ⟨here,fun on => block.missing laws cause rfl here source (provide w t on) hit⟩
  obtain ⟨v,same,_,first,last⟩ :=
    (step w u source start).endpoints start (Nat.le_of_lt lt)
  have early := laws.transmits _ _ source.2.2.1 v n first
  have late := laws.transmits _ _ source.2.2.1 v t last
  have gone := block.missing laws cause same early source last
  have out : ¬ intrinsic q nature x w n y := fun within => gone (within v same early)
  obtain ⟨denied,apart⟩ := apartAt out common
  obtain ⟨z,give,back⟩ := contributionFrom source giveTo
  have send := laws.transmits _ _ give.2.2.1
  exact ⟨denied,apart,z,w,v,n,t,give,back,lt,hit,gone,same,
    loss,⟨send _ _ here,fun yes => loss.2 (transmits laws back _ _ yes)⟩,
    send _ _ early,send _ _ late,late⟩

theorem challenged (laws : DatedLaws q) (attack : ExternalDestruction.Exercise q nature world)
    (danger : world.canDestroy y x) {members : X → Prop} (supply : supplied q members)
    (lossOfSupply : withdrawal q members x) :
    ¬ world.internalTo y x ∧ ¬ Compatible world y x ∧
    ∃ z w v n t, Link q x z ∧ Path (Link q) z x ∧ n < t ∧
      q.present y w n ∧ ¬ q.present y v n ∧ nature x w = nature x v ∧
      Loss q x w n t ∧ Loss q z w n t ∧
      q.present z v n ∧ q.present z v t ∧ q.present x v t := by
  obtain ⟨_,_,edge,path⟩ := returningSource supply lossOfSupply
  exact challengedFrom laws attack danger edge path

/-- The common conclusion of III.6, independent of the criterion
used to establish that a contribution returns. -/
def Perseveres (p : Production f) (q : Scope f Nat) (nature : X → W → N)
    (world : World X) (x : X) :=
    (∃ g a, Root f g ∧ Power f g x ∧ PowersOf p g a ∧ p.express x a) ∧
    (∃ z, Link q x z ∧ f.needs z x ∧ Path (Link q) z x ∧
      ∀ v t, q.present x v t ↔ q.present z v t) ∧
    ∀ y, world.canDestroy y x → ¬ world.internalTo y x ∧ ¬ Compatible world y x ∧
      ∃ z w v n t, Link q x z ∧ Path (Link q) z x ∧ n < t ∧
        q.present y w n ∧ ¬ q.present y v n ∧ nature x w = nature x v ∧
        Loss q x w n t ∧ Loss q z w n t ∧
        q.present z v n ∧ q.present z v t ∧ q.present x v t

theorem ofSource (h : Ground f) (p : Production f) (laws : DatedLaws q)
    (attack : ExternalDestruction.Exercise q nature world)
    {u : X} (source : Link q u x) (giveTo : Path (Link q) x u) :
    Perseveres p q nature world x := by
  obtain ⟨g,rooted,power,attrs,_⟩ := I.p34 h p
  obtain ⟨a,express⟩ := p.articulate x g rooted.1.1.1 (rooted.2 x).1
  have pow : Power f g x := by rw [power]; exact ⟨a,rooted.1.1.2.1 a,express⟩
  have work := contributionFrom source giveTo
  obtain ⟨z,give,back⟩ := work
  exact ⟨⟨g,a,rooted,pow,by rw [attrs]; exact rooted.1.1.2.1 a,express⟩,
    ⟨z,give,h.cognition _ _ give.2.2.2,back,fun v t =>
      ⟨laws.transmits _ _ give.2.2.1 v t,transmits laws back v t⟩⟩,
    fun _ danger => challengedFrom laws attack danger source giveTo⟩

end Sustaining

/-- III.6. Read the contribution of a singular mode as an actual
effect that supports one of its own conditions. Articulation (I.25C)
and I.34 supply expression of divine power. The additional network
hypothesis concerns withdrawal of a member, without postulating a
response to a threat, or that any struggle is successful. -/
theorem p6 (h : Ground f) (p : Production f) (laws : DatedLaws q)
    (attack : ExternalDestruction.Exercise q nature world)
    {members : X → Prop} (supply : supplied q members)
    (lossOfSupply : withdrawal q members x) :
    (∃ g a, Root f g ∧ Power f g x ∧ PowersOf p g a ∧ p.express x a) ∧
    (∃ z, Link q x z ∧ f.needs z x ∧ Path (Link q) z x ∧
      ∀ v t, q.present x v t ↔ q.present z v t) ∧
    ∀ y, world.canDestroy y x → ¬ world.internalTo y x ∧ ¬ Compatible world y x ∧
      ∃ z w v n t, Link q x z ∧ Path (Link q) z x ∧ n < t ∧
        q.present y w n ∧ ¬ q.present y v n ∧ nature x w = nature x v ∧
        Loss q x w n t ∧ Loss q z w n t ∧
        q.present z v n ∧ q.present z v t ∧ q.present x v t := by
  obtain ⟨_,_,edge,path⟩ := returningSource supply lossOfSupply
  exact ofSource h p laws attack edge path

end Ethica.Proofs.III
