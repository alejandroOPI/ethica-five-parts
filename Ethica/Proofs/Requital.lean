import Ethica.Proofs.Gratitude
import Ethica.Proofs.Restraint

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y F Z H M : Type} {g : Gift X Y F}

/-- How this gift was received. The giver's attitude as imagined
by the recipient can differ from the giver's actual attitude.
The image and the project of responding describe the same change
in the recipient's repertoire. -/
structure Requital (g : Gift X Y F) (Z H : Type) where
  image : Rehearsal
  ascribed : Y → Prop
  signs : Testimony image g.recipient g.giver
  later : g.now < signs.now
  benefit : ∃ k, Fits (image.own.available image.received) k ∧
    ¬ Fits (image.own.available (fun _ => False)) k
  q : Dilemma Z H
  subject : HEq image.viewer.body q.c.viewer.body
  giver : HEq image.other q.c.object
  external : q.c.object ≠ q.c.viewer.body
  initial : q.c.a.events q.c.a.neutral = image.own.number (fun _ => False)
  final : q.c.a.events (q.c.option true) = image.own.number image.received
  praises : Y → g.scene.a.Entity → Prop

namespace Requital

variable (r : Requital g Z H)

/-- The two directions of love in the scholium to III.41. -/
def welcome := (withCauses r.image.observed r.ascribed).love g.recipient ()
def warm := (withCauses r.image.response r.signs.names).love g.giver ()

def supports : Purpose → Prop
  | .love => r.warm
  | .honor => ∃ y, y ≠ g.giver ∧ r.praises y g.service

/-- Definition XXXIV. The benefactor also loves the recipient.
No victory over fear, completion or public acknowledgment is required. -/
def grateful := g.mine.love g.now g.recipient ∧ r.warm ∧ r.q.aims true
def opportunity := r.q.act.imagined true ∧ r.q.alters true

/-- The gift enlarges the recipient's capacities. The remaining
question concerns which person receives credit for that change. -/
theorem affection : r.warm ↔ r.signs.names g.giver := by
  obtain ⟨k,can,couldNot⟩ := r.benefit
  have more := Nat.lt_of_not_ge fun le =>
    couldNot ((r.image.own.test _ k).mpr (Nat.le_trans ((r.image.own.test _ k).mp can) le))
  have joy := (r.image.own.direction _).2.2.1.mpr ((r.image.own.direction _).1.mpr more)
  exact (withCausesIff _ _ _ true).trans (and_iff_right joy)

theorem response (warm : r.warm) : r.q.attitude true := by
  have glad := (r.image.own.direction _).2.2.1.mp warm.1
  have more := (r.image.own.direction _).1.mp glad
  rw [← r.initial,← r.final] at more
  exact (r.q.c.attitudeIff _ r.external).1.mpr
    ((scaleComparison r.q.c.a.bodyScale _ _).mpr more)

theorem reciprocity (notice : r.welcome) (clear : r.signs.presented)
    (unearned : r.signs.unearned) : r.warm ∧ r.q.attitude true := by
  have reply := (echoOfLove r.image g.recipient g.giver _ notice r.signs clear unearned).1
  exact ⟨reply,r.response reply⟩

/-- The means must be represented, and the forecast must open
some new capacity for the giver in every compatible case. -/
theorem effortFor (origin : Prop) :
    (origin ∧ r.warm ∧ r.q.aims true) ↔ origin ∧ r.warm ∧ r.opportunity := by
  constructor
  · rintro ⟨kind,back,aim⟩
    have path : r.q.act.imagined true := by
      obtain ⟨_,u,start,_⟩ := aim
      exact (r.q.act.routeIff r.q.actBack true).mpr ⟨u,start⟩
    exact ⟨kind,back,path,(r.q.attempt true (r.response back) (by simp) path).2.2.mp aim⟩
  · rintro ⟨kind,back,path,change⟩
    exact ⟨kind,back,(r.q.attempt true (r.response back) (by simp) path).2.2.mpr change⟩

theorem effort :
    r.grateful ↔ g.mine.love g.now g.recipient ∧ r.warm ∧ r.opportunity :=
  r.effortFor _

/-- From the recipient's side, the initial love is the love
they picture, even if the giver had another motive. -/
def intended := r.welcome ∧ r.warm ∧ r.q.aims true

theorem intendedIff :
    r.intended ↔ r.welcome ∧ r.warm ∧ r.opportunity :=
  r.effortFor _

theorem attribution (warm : r.warm) (can : r.opportunity) :
    (r.grateful ↔ r.intended) ↔ (g.mine.love g.now g.recipient ↔ r.welcome) := by
  rw [r.effort,r.intendedIff,and_iff_left ⟨warm,can⟩,and_iff_left ⟨warm,can⟩]

/-- A benefit can be offered in return even while a stronger
effort to refrain is active. Here the strengths are measured by
the distinct directed acts of III.37. -/
theorem conflict (thanks : r.grateful) (relief : r.q.c.restores)
    (damage : r.q.danger.loss) (restore : r.q.danger.restores)
    (acts : Recruitment r.q.c M) {p : I.Production r.q.c.a.frame}
    (laws : Embodiment acts.life acts.order p)
    (up : acts.separate true (r.q.c.option true))
    (down : acts.separate false (r.q.danger.option true)) :
    let n := r.q.motiveSize true
    let m := r.q.cost
    Capacity (acts.engaged true (r.q.c.option true)) n ∧
    Capacity (acts.engaged false (r.q.danger.option true)) m ∧
    (¬ r.q.prevails true n m true ↔ r.q.deter ∧ n < m) ∧
    (r.q.prevails true n m false ↔ r.q.deter ∧ n ≤ m) := by
  obtain ⟨_,back,path,helps⟩ := r.effort.mp thanks
  obtain ⟨_,_,_,_,n,m,lo,hi,test⟩ :=
    dilemmaRestraint r.q true (r.response back) relief path damage restore acts laws
  obtain ⟨_,stop,_,sizes⟩ := test helps
  obtain ⟨a,b,no⟩ := sizes up down
  subst n m
  exact ⟨lo,hi,no,stop⟩

/-- A possible outward sign. The observer records the service when
an undefeated attempt has a working channel to the giver. This
execution rule allows action in a tie. Motive is never observed. -/
def arrives (openTo : r.q.c.a.Entity → Prop) :=
  r.q.prevails true (r.q.motiveSize true) r.q.cost true ∧
    ∃ u, r.q.act.begins true u ∧ openTo u

theorem silence (thanks : r.grateful) (relief : r.q.c.restores)
    (damage : r.q.danger.loss) (restore : r.q.danger.restores)
    (acts : Recruitment r.q.c M) {p : I.Production r.q.c.a.frame}
    (laws : Embodiment acts.life acts.order p)
    (up : acts.separate true (r.q.c.option true))
    (down : acts.separate false (r.q.danger.option true))
    (openTo : r.q.c.a.Entity → Prop) :
    ¬ r.arrives openTo ↔ (r.q.deter ∧ r.q.motiveSize true < r.q.cost) ∨
      ∀ u, r.q.act.begins true u → ¬ openTo u := by
  have test := (r.conflict thanks relief damage restore acts laws up down).2.2.1
  rw [arrives,Classical.not_and_iff_not_or_not,test]
  simp only [not_exists,not_and]

theorem missing :
    ¬ r.grateful ↔ ¬ g.mine.love g.now g.recipient ∨ ¬ r.warm ∨
      ¬ r.q.act.imagined true ∨ ¬ r.q.alters true := by
  rw [r.effort,opportunity]
  simp only [Classical.not_and_iff_not_or_not]

end Requital
end Ethica.Proofs.III
