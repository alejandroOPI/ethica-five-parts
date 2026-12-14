import Ethica.Proofs.Sustaining
import Ethica.Proofs.Certainty
import Ethica.Proofs.OpposedExercise

namespace Ethica.Proofs.IV

open I II III PartII PartIII III.Sustaining III.ExternalDestruction

variable {X A W N O : Type} {f : Frame X A W} {q : Scope f Nat}
  {world : World X} {nature : X → W → N} {x y z : X} {team : X → Prop}

namespace AgreeingPower

/-- Two participants in one organization. The withdrawal test
concerns every nonempty self-supplying remainder, independently
of which participant benefits from the organization. -/
def shared (q : Scope f Nat) (x y : X) :=
  ∃ team, supplied q team ∧ team x ∧ team y ∧
    indispensable q team x ∧ indispensable q team y

/-- Agreement can be limited to one activity in common. The
two organizations need not share their other participants. -/
def overlap (q : Scope f Nat) (x y : X) :=
  ∃ z, shared q x z ∧ shared q z y

theorem together (one : shared q x y) : overlap q x y := by
  obtain ⟨g,good,a,b,u,v⟩ := one
  exact ⟨y,⟨g,good,a,b,u,v⟩,g,good,b,b,v,v⟩

theorem directions (one : shared q x y) :
    Path (Link q) x y ∧ Path (Link q) y x := by
  obtain ⟨_,good,a,b,u,v⟩ := one
  exact ⟨reaches good u _ b,reaches good v _ a⟩

theorem along (first : Path (Link q) x z) (last : Path (Link q) z y) :
    Path (Link q) x y := by
  induction first with
  | edge edge => exact .step edge last
  | step edge _ ih => exact .step edge (ih last)

/-- An alleged assailant sustained by the victim is also
present when the victim's internal supplier is renewed. Its
effect cannot then exclude all supply on the later date. -/
theorem harmless (law : DatedLaws q) (attack : Exercise q nature world)
    (supply : supplied q team) (need : indispensable q team y) (own : team y)
    (path : Path (Link q) y x) : ¬ world.canDestroy x y := by
  intro harm
  obtain ⟨w,n,k,e,lt,_,here,_,hit,cut,step,_⟩ := attack.witness x y harm
  obtain ⟨z,inside,back⟩ := supply y own
  have present := transmits law (reaches supply need z inside) w n here
  obtain ⟨v,same,_,early,late⟩ :=
    (step w z back present).endpoints present (Nat.le_of_lt lt)
  have victim := law.transmits _ _ back.2.2.1 v n early
  have attacker := transmits law path v n victim
  exact cut v same victim (law.transmits _ _ hit.2.2.1 v n attacker) z back late

/-- A positive, presently exercised contribution returns to the
source and also serves the recipient. The same output is used. -/
def helps (q : Scope f Nat) (x y : X) (n : Nat) (w : W) :=
  q.present x w n ∧ ∃ u, Link q x u ∧ q.present u w n ∧
    Path (Link q) u x ∧ Path (Link q) u y

/-- If the observer genuinely knows the current availability
of the source, the standing comparison transfers the very same
answer to the usefulness of its exercise, at all reflections. -/
theorem recognition {i : Ideas f} (o : Observer i O) (report : O → Prop)
    (a : Form.Display o) {n k : Nat}
    (same : ∀ w t, helps q x y t w ↔ q.present x w t)
    (known : a.knowsAgain (Certainty.right o report (fun w => q.present x w n)) k o.now) :
    a.knowsAgain (Certainty.right o report (helps q x y n)) k o.now := by
  have eq : helps q x y n = (fun w => q.present x w n) :=
    funext fun w => propext (same w n)
  rw [eq]
  exact known

/-- IV.30's test for coexistence, when the dated activities
are read as exercises in the same body. -/
theorem room (law : DatedLaws q) (agree : overlap q x y)
    {r : CausalAccount f} {body : X} (budget : HinderingImage.Resource r body y)
    (n : Nat) (on : ∃ w, q.present x w n)
    (left : ∀ w, q.present x w n ↔ IdeaEvents.input r w body x)
    (right : ∀ w, q.present y w n → IdeaEvents.input r w body y) :
    Compatible (CounteringAffect.exercises r body) x y ∧
      OpposedExercise.fits budget (budget.load x) ∧ ¬ CounteringAffect.crowds r body x y := by
  obtain ⟨z,first,second⟩ := agree
  obtain ⟨w,here⟩ := on
  have actual := (left w).mp here
  have together : Compatible (CounteringAffect.exercises r body) x y :=
    ⟨x,⟨⟨w,actual⟩,fun _ hit => hit⟩,⟨w,actual⟩,fun v hit =>
      right v (transmits law (along (directions first).1 (directions second).1) v n
        ((left v).mpr hit))⟩
  exact ⟨together,OpposedExercise.fitsPart budget together,
    fun clash => (CounteringAffect.excludes clash).2 together⟩

/-- The recipient can still be maintained by some internally
supplied group after the removal of one contributor. -/
def replacement (q : Scope f Nat) (team : X → Prop) (x y : X) :=
  ∃ group : X → Prop, (∀ u, group u → team u ∧ u ≠ x) ∧ group y ∧ supplied q group

/-- Exact condition for membership and usefulness to coincide
at every choice of contributor. Only remainders retaining the
recipient matter. Minimality among *all* groups is stronger. -/
theorem comparison (supply : supplied q team) (there : team y) :
    (∀ x, team x ↔ ¬ replacement q team x y) ↔
      ∀ group, (∀ u, group u → team u) → group y → supplied q group →
        ∀ x, team x → group x := by
  constructor
  · intro accord group sub here works x mem
    apply Classical.byContradiction
    intro gone
    exact (accord x).mp mem ⟨group,fun u hit => ⟨sub u hit,fun eq =>
      gone (eq ▸ hit)⟩,here,works⟩
  intro minimal x
  constructor
  · rintro yes ⟨group,sub,here,works⟩
    exact (sub _ (minimal group (fun u hit => (sub u hit).1) here works x yes)).2 rfl
  intro need
  exact Classical.byContradiction fun out =>
    need ⟨team,fun u hit => ⟨hit,fun eq => out (eq ▸ hit)⟩,there,supply⟩

/-- IV.31C. Compare two sources by inclusion, with a strict
witness, across a fixed family of organizations. -/
def more (a b : (X → Prop) → Prop) :=
  (∀ g, a g → b g) ∧ ∃ g, b g ∧ ¬ a g

theorem moreIff (teams : (X → Prop) → Prop)
    (active : ∀ g, teams g → supplied q g ∧ g y)
    (minimal : ∀ g, teams g → ∀ u, g u → indispensable q g u) (x z : X) :
    more (fun g => teams g ∧ g x) (fun g => teams g ∧ g z) ↔
    more (fun g => teams g ∧ ¬ replacement q g x y)
         (fun g => teams g ∧ ¬ replacement q g z y) := by
  have eq (u : X) : (fun g => teams g ∧ g u) =
      (fun g => teams g ∧ ¬ replacement q g u y) := by
    funext g
    apply propext
    refine and_congr_right fun member => ?_
    obtain ⟨supply,own⟩ := active g member
    exact (comparison supply own).mpr (fun h sub here work x mem =>
      minimal g member x mem h sub ⟨_,here⟩ work) u
  rw [eq x,eq z]

end AgreeingPower
open AgreeingPower

/-- IV.31. A positive power common to two organizations lets
a contribution to the first flow on to the second. The argument
concerns preservation. It requires no increase in a score. -/
theorem p31 (a4 : A4 f) (law : DatedLaws q) (attack : Exercise q nature world)
    (agree : overlap q x y) :
    ¬ world.canDestroy x y ∧ ¬ world.canDestroy y x ∧
    (∃ u, Link q x u ∧ f.needs u x ∧ Path (Link q) u x ∧ Path (Link q) u y) ∧
    (∀ w t, q.present x w t ↔ q.present y w t) ∧
    ∀ w t, helps q x y t w ↔ q.present x w t := by
  obtain ⟨z,first,second⟩ := agree
  have xy := along (directions first).1 (directions second).1
  have yx := along (directions second).2 (directions first).2
  obtain ⟨_,left,a,_,one,_⟩ := first
  obtain ⟨_,right,_,b,_,two⟩ := second
  obtain ⟨u,link,back⟩ := Sustaining.returns left one a
  have forward := along back xy
  exact ⟨harmless law attack right two b yx,harmless law attack left one a xy,
    ⟨u,link,a4 _ _ link.2.2.2,back,forward⟩,fun w t => ⟨transmits law xy w t,transmits law yx w t⟩,
    fun w t => ⟨And.left,fun on => ⟨on,u,link,law.transmits _ _ link.2.2.1 w t on,back,forward⟩⟩⟩

end Ethica.Proofs.IV
