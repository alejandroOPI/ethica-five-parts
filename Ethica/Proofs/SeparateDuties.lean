import Ethica.Proofs.JointTrials
import Ethica.Proofs.CertainValue

namespace Ethica.Proofs.IV.SeparateDuties

open I II III III.OriginOfAction JointTrials GuidedLife

variable {X A W Act L U F : Type} {f : Frame X A W} {p : Production f}
  {t : History f W Act} {m : Mechanism f Act L Prop} {x : X} {k : L}
  {facts : W → F} {r : W → U → Prop}

/-- Perform with one line from one supplier. All other lines
are silent. The result is an action of the recipient. -/
def solo (m : Mechanism f Act L Prop) (g x : X) (k : L) (z : X) (l : L) (a : Prop) :=
  m.answer g x k (fun y j b => y = z ∧ j = l ∧ b = a)

def audible (m : Mechanism f Act L Prop) (g x : X) (k : L) :=
  ∀ z l, m.uses (z,l) (x,k) → solo m g x k z l True ≠ solo m g x k z l False

def play (t : History f W Act) (m : Mechanism f Act L Prop) (x : X) (k : L)
    (w : W) (z : X) (l : L) := solo m (t.source w) x k z l (value t m z l w)

/-- Distinguishing yes from no on an isolated test lets us
recover the complete account from the public performances. -/
theorem performances (h : Ground f) (op : Operation p t m) (here : W)
    (heard : audible m (t.source here) x k) (u v : W) :
    account t m x k u = account t m x k v ↔
      ∀ z l, m.uses (z,l) (x,k) → play t m x k u z l = play t m x k v z l := by
  obtain ⟨_,root,_⟩ := I.totalOperation h p op
  have same (w) := (root.1.2 _ (t.divine w).1).trans (root.1.2 _ (t.divine here).1).symm
  rw [accountIff h op]
  constructor
  · intro all z l use
    have ans := all z l use (value t m z l v)
    rw [readIff h op,readIff h op] at ans
    unfold play
    rw [same u,same v,ans.mpr rfl]
  intro all z l use a
  have eq := all z l use
  unfold play at eq
  rw [same u,same v] at eq
  have fixed : value t m z l u = value t m z l v := by
    by_cases first : value t m z l u <;> by_cases last : value t m z l v
    · exact propext (iff_of_true first last)
    · rw [eq_true first,eq_false last] at eq
      exact (heard z l use eq).elim
    · rw [eq_false first,eq_true last] at eq
      exact (heard z l use eq.symm).elim
    · exact propext (iff_of_false first last)
  rw [readIff h op,readIff h op,fixed]

/-- Feasible comparisons and partner responses can differ from
line to line. There need be no rehearsal testing them all. -/
theorem publicRule (h : Ground f) (op : Operation p t m) (here : W)
    (heard : audible m (t.source here) x k)
    (tests : X → L → W → U → Prop)
    (cover : ∀ z l, m.uses (z,l) (x,k) → ∀ w v, facts w = facts v → Reach (tests z l) w v)
    (concord : ∀ z l, m.uses (z,l) (x,k) → ∃ partner : U → Prop,
      matchOn (tests z l) (fun w => play t m x k w z l) partner) :
    uniform facts t m x k := by
  have all (w) : guides facts t m x k w := by
    apply (inputsIff h op).mpr
    intro v eq
    apply (performances h op here heard w v).mpr
    intro z l use
    obtain ⟨_,agree⟩ := concord z l use
    exact invariant agree (cover z l use w v eq)
  exact (uniformIff h op here).mpr ⟨all here,fun v _ => all v⟩

end Ethica.Proofs.IV.SeparateDuties
