import Ethica.Proofs.PassiveAgreement
import Ethica.Proofs.AgreeingPower
import Ethica.Proofs.JudgingDesire
import Ethica.Proofs.RationalSources

namespace Ethica.Proofs.IV

open I II III PartII III.Sustaining III.OriginOfAction II.LocalKinds II.ConsequentIdeas
open AgreeingPower RationalSources

variable {X A W O J F K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {q : Scope f Nat} {x y z a b : X} {e : W → (X → Prop) → Prop}
  {pool : (X → Prop) → Prop} {stock : J → W → F}

namespace MutualReason

/-- IV.31C compared across different participants. An activity
may be available to one person and irrelevant to the other. -/
def organized (q : Scope f Nat) (pool : (X → Prop) → Prop) :=
  ∀ g, pool g → supplied q g ∧ ∀ z, g z → indispensable q g z

def services (q : Scope f Nat) (pool : (X → Prop) → Prop) (x a : X) (g : X → Prop) :=
  (pool g ∧ g x) ∧ ¬ replacement q g a x

def better (q : Scope f Nat) (pool : (X → Prop) → Prop) (x a b : X) :=
  more (services q pool x b) (services q pool x a)

/-- Only activities that distinguish the alternatives are at
issue. The people need not have identical activities overall. -/
def common (pool : (X → Prop) → Prop) (x y a b : X) :=
  ∀ g, pool g → ¬ (g a ↔ g b) → (g x ↔ g y)

theorem serviceIff (good : organized q pool) :
    services q pool x a = fun g => (pool g ∧ g x) ∧ g a := by
  funext g
  apply propext
  refine and_congr_right fun use => ?_
  obtain ⟨haveAll,minimal⟩ := good _ use.1
  exact ((AgreeingPower.comparison haveAll use.2).mpr
    (fun h sub key on u included => minimal u included h sub ⟨_,key⟩ on) a).symm

theorem test (good : organized q pool) :
    better q pool x a b ↔
      (∀ g, pool g → g x → g b → g a) ∧ ∃ g, pool g ∧ g x ∧ g a ∧ ¬ g b := by
  have iff := moreIff (fun g => pool g ∧ g x)
    (fun g use => ⟨(good g use.1).1,use.2⟩)
    (fun g use => (good g use.1).2) b a
  refine iff.symm.trans ?_
  constructor
  · rintro ⟨keep,g,⟨mem,on⟩,off⟩
    exact ⟨fun h ok here present => (keep h ⟨⟨ok,here⟩,present⟩).2,
      g,mem.1,mem.2,on,fun yes => off ⟨mem,yes⟩⟩
  rintro ⟨keep,g,ok,here,on,off⟩
  exact ⟨fun h use => ⟨use.1,keep h use.1.1 use.1.2 use.2⟩,
    g,⟨⟨ok,here⟩,on⟩,fun yes => off yes.2⟩

theorem carry (good : organized q pool) (share : common pool x y a b)
    (first : better q pool x a b) : better q pool y a b ∧ shared q x y := by
  obtain ⟨keep,g,ok,here,on,off⟩ := (test good).mp first
  have there := (share g ok (fun same => off (same.mp on))).mp here
  obtain ⟨supply,minimal⟩ := good g ok
  refine ⟨(test good).mpr ⟨?_,g,ok,there,on,off⟩,
    g,supply,here,there,minimal x here,minimal y there⟩
  intro h yes member before
  apply Classical.byContradiction
  intro no
  exact no (keep h yes ((share h yes (fun same => no (same.mpr before))).mpr member) before)

theorem exclusive (first : better q pool x a b) : ¬ better q pool x b a :=
  fun other => by obtain ⟨g,hit,no⟩ := first.2; exact no (other.1 g hit)

/-- IV.35C1. Maximum usefulness to someone on this range of
activities amounts to participating in all of them. The person
is an admissible comparator. -/
def best (q : Scope f Nat) (pool : (X → Prop) → Prop) (x a : X) :=
  ∀ b g, services q pool x b g → services q pool x a g

theorem maximum (good : organized q pool) :
    best q pool x a ↔ ∀ g, pool g → g x → g a := by
  constructor
  · intro great g ok on
    have wins := great x g
    rw [serviceIff good,serviceIff good] at wins
    exact (wins ⟨⟨ok,on⟩,on⟩).2
  intro all b g
  rw [serviceIff good,serviceIff good]
  exact fun hit => ⟨hit.1,all g hit.1.1 hit.1.2⟩

/-- IV.35C2. Once both sides can use the same activities, a
maximal choice for one is maximal for the other. One inclusion
of activities suffices for this direction. -/
theorem maximalForOther (good : organized q pool)
    (included : ∀ g, pool g → g y → g x) (mine : best q pool x a) :
    best q pool y a :=
  (maximum good).mpr fun g ok member =>
    (maximum good).mp mine g ok (included g ok member)

variable {book : EvidenceBook i W K} {can : (K → Prop) → Prop} {keys : K → Prop}

/-- Take the offered organizations from rational evidence before
forming judgments of comparative usefulness. -/
theorem infer (proof : From stock e) (q : Scope f Nat) (x a b : X) :
    From stock (fun w => better q (e w) x a b) :=
  .infer (fun _ : Unit => e) (fun table => better q (table ()) x a b) (fun _ => proof)

/-- II.41 applied to a comparative proposition, rather than
assuming that any personal preference reveals actual benefit. -/
theorem truth (h : Ground f) (base : ∀ j, Reason o (stock j))
    (proof : From stock e) (fit : FullAccount.Fit book can o.now) (use : can keys)
    (read : ∀ v, book.agrees o.now v keys → view o o.now = view o v)
    (image : K) (key : keys image) (mental : i.aspect (book.idea o.now image) = i.thought)
    (mode : ¬ Substance f (book.idea o.now image))
    (accepted : ¬ book.excluded can (fun v => better q (e v) x a b = True) o.now) :
    better q (e o.now) x a b := by
  have route : Origin book keys (fun (_ : Unit) _ => True) o.now .reason
      (fun w => better q (e w) x a b) := .observed (origin base (infer proof q x a b)) read
  have eq := (II.p41 h fit route use id (fun _ => True) image
    ⟨keys,use,key⟩ mental mode).1 (by intro eq; cases eq) True accepted
  exact Eq.mp eq trivial

end MutualReason
open MutualReason

/-- IV.35. The two participants may have different evidence.
The step from a true private judgment to a common advantage
requires agreement on the discriminating activities. Other
activities and irrelevant aspects of their views can differ. -/
theorem p35 {B N : Type} {nature : X → W → N} {world : PartIII.World X}
    {book : EvidenceBook i W K} {can : (K → Prop) → Prop} {keys : K → Prop}
    (h : Ground f) (law : DatedLaws q) (attack : III.ExternalDestruction.Exercise q nature world)
    (base : ∀ j, Reason o (stock j)) (proof : From stock e)
    (fit : FullAccount.Fit book can o.now) (use : can keys)
    (read : ∀ v, book.agrees o.now v keys → view o o.now = view o v)
    (image : K) (key : keys image) (mental : i.aspect (book.idea o.now image) = i.thought)
    (mode : ¬ Substance f (book.idea o.now image))
    (accepted : ¬ book.excluded can (fun v => better q (e v) x a b = True) o.now)
    (good : organized q (e o.now)) (share : common (e o.now) x y a b)
    (other : W → B) (access : Profiles.Settled other e o.now)
    (here : q.present x o.now 0) :
    better q (e o.now) x a b ∧ better q (e o.now) y a b ∧
    PassiveAgreement.agree (view o) other o.now o.now
      (fun v => better q (e v) x a b) (fun v => better q (e v) y a b) ∧
    shared q x y ∧ helps q x y 0 o.now ∧ helps q y x 0 o.now ∧
    ¬ world.canDestroy x y ∧ ¬ world.canDestroy y x := by
  have mine := truth h base proof fit use read image key mental mode accepted
  obtain ⟨theirs,team⟩ := carry good share mine
  have rev : shared q y x := by
    obtain ⟨g,on,one,two,left,right⟩ := team
    exact ⟨g,on,two,one,right,left⟩
  obtain ⟨safe,also,_,when,on⟩ := IV.p31 h.cognition law attack (together team)
  have back := (IV.p31 h.cognition law attack (together rev)).2.2.2.2
  refine ⟨mine,theirs,PassiveAgreement.criterion.mpr ?_,team,
    (on _ _).mpr here,(back _ _).mpr ((when _ _).mp here),safe,also⟩
  exact ⟨propext (iff_of_true mine theirs),(origin base (infer proof q x a b)).settled,
    fun v same => congrArg (fun g => better q g y a b) (access v same)⟩

namespace MutualReason

open III.FavouredBelief III.PromotingAction III.StrengthOfDesire JudgingDesire ConsciousValue

/-- IV.19 concerns the agent's actual first operation. Interpret
the forecast states as delivering the two alternative providers.
No assumption that the intended result occurs is needed. -/
theorem begins {Y A' V B H : Type} {f' : Frame Y A' V} {i' : Ideas f'}
    {agent : Observer i' B} {d : Trials agent Nat} {r : CausalAccount f'}
    {panel : Y → Prop} {c : Circuit d r panel} {target move : Y} {up : Bool}
    {u v : Nat} {occasion : FavouredBelief.Occasion d r panel target move up} {plan : PromotingAction.Plan Y}
    (j : JudgingDesire.Appraisal c occasion u v H) (known : certain c u v)
    (ready : Ready occasion plan) (commanded : reports c occasion plan)
    (supply : Bool → X) (prefer : better q pool x (supply up) (supply (!up))) :
    occasion.aim ∧ Starts occasion plan (c.source move) ∧ command occasion (c.source move) ∧
      ∀ setting : Bool, (plan.forecast target (c.source move) up ↔ setting = true) →
      better q pool x (supply setting) (supply (!setting)) := by
  obtain ⟨_,_,aim,motion,turns,ordered⟩ := IV.p19 j known ready commanded
  refine ⟨aim,motion,ordered,?_⟩
  intro setting interpretation
  have eq : up = setting := by
    cases up <;> cases setting <;> first | rfl | simp [Plan.turns] at turns interpretation
    · exact (turns.1 interpretation).elim
    · exact (interpretation turns.1).elim
  exact eq ▸ prefer

end MutualReason
end Ethica.Proofs.IV
