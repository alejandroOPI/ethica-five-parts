import Ethica.Proofs.Sustaining

namespace Ethica.Proofs.III.CommonSubject

open I II PartIII Sustaining ExternalDestruction

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {nature : X → W → N} {x y e : X} {w : W} {n t : Nat}

/-- Witness the exercise without requiring that parts and bearer
have the same dates. The occurrence y supplies a cut at time n. -/
structure Attack (q : Scope f Nat) (nature : X → W → N)
    (y x : X) (w : W) (n t : Nat) (e : X) : Prop where
  later : n < t
  mode : ModeWithGap q x
  here : q.present x w n
  active : q.present y w n
  edge : Link q y e
  block : cuts q nature x w n t e
  step : ∀ u z, Link q z x → q.present z u n → renews q nature x z u n

/-- The absent members form a supplied group. Every supplier
of a missing member must itself be missing by dated transmission. -/
theorem remainder (laws : DatedLaws q) {members : X → Prop} (work : supplied q members)
    (v : W) (n : Nat) :
    supplied q (fun u => members u ∧ ¬ q.present u v n) := by
  rintro b ⟨mem,off⟩
  obtain ⟨a,inside,edge⟩ := work b mem
  exact ⟨a,⟨inside,fun on => off (laws.transmits _ _ edge.2.2.1 v n on)⟩,edge⟩

/-- One comparison works for every proposed common subject.
Its absence test yields a supplied remainder containing the
threatening source and omitting the recipient. -/
theorem split (h : Ground f) (laws : DatedLaws q) (live : ∀ v j, LiveAt q v j)
    (act : Attack q nature y x w n t e) :
    Loss q x w n t ∧ ∃ v, nature x w = nature x v ∧ q.present x v n ∧
      q.present x v t ∧ ¬ q.present y v n ∧
      ∀ members, supplied q members → members y →
        ∃ group : X → Prop, (∀ u, group u → members u ∧ ¬ q.present u v n) ∧
          supplied q group ∧ group y ∧ ¬ group x := by
  have lost : Loss q x w n t :=
    ⟨act.here,(cutsIff h laws (fun v => live v t) act.mode).mp act.block w rfl act.here
      (laws.transmits _ _ act.edge.2.2.1 _ _ act.active)⟩
  obtain ⟨s,v,edge,_,_,_,same,_,first,last,late,_⟩ :=
    (III.p4 h laws (live w n) act.mode.1 lost (Nat.le_of_lt act.later) (act.step w)).1
  have early := laws.transmits _ _ edge.2.2.1 v n first
  have absent : ¬ q.present y v n := fun hit =>
    act.block v same early (laws.transmits _ _ act.edge.2.2.1 _ _ hit) s edge last
  refine ⟨lost,v,same,early,late,absent,fun members work mem =>
    ⟨_,fun _ h => h,remainder laws work v n,⟨mem,absent⟩,fun yes => yes.2 early⟩⟩

theorem incompatible (h : Ground f) (laws : DatedLaws q) (live : ∀ v j, LiveAt q v j)
    (act : Attack q nature y x w n t e)
    {members : X → Prop} (work : supplied q members) (inside : members y) :
    ¬ required q members y x := by
  obtain ⟨_,_,_,_,_,_,all⟩ := split h laws live act
  obtain ⟨group,absent,stable,threat,out⟩ := all members work inside
  exact fun need => out (need group (fun a yes => (absent a yes).1) stable threat)

/-- The criterion applies even when the subject is not itself a
member of the network. For each pair of constituents require only
that a self-supplying subgroup retaining one also retain the other.
The requirement is tested independently of destructive capacity. -/
theorem separation (h : Ground f) (laws : DatedLaws q) (live : ∀ v j, LiveAt q v j)
    (world : World X) (members : X → X → Prop)
    (work : ∀ z, supplied q (members z))
    (part : ∀ a z, world.internalTo a z → members z a)
    (bound : ∀ a b z, world.internalTo a z → world.internalTo b z →
      required q (members z) a b)
    (witness : ∀ a b, world.canDestroy a b → ∃ u j k c, Attack q nature a b u j k c) :
    E3P5 world := by
  rintro a b destroys ⟨z,first,second⟩
  obtain ⟨_,_,_,_,act⟩ := witness a b destroys
  exact incompatible h laws live act (work z) (part a z first) (bound a b z first second)

end Ethica.Proofs.III.CommonSubject
