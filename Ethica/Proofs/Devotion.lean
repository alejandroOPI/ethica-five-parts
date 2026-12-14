import Ethica.Proofs.Renewal
import Ethica.Proofs.Jealousy

namespace Ethica.Proofs.V

open PartIII Affect

variable {X A W Y S O : Type} {f : I.Frame X A W} {i : II.Ideas f}

/-- Compare perfection by the attributes actually expressed. -/
def expressed (f : I.Frame X A W) (g : X) (w : W) (a : A) :=
  f.holds w g ∧ f.has g a

def gains (profile : W → A → Prop) (before after : W) :=
  ∃ a, profile after a ∧ ¬ profile before a

/-- Canonical ideas have a left inverse. The stronger reading
about arbitrary representations by causal histories needs the
extra individuation hypothesis of II.32. -/
theorem p17 (h : I.Ground f) (i : II.Ideas f) :
    ∃ g, I.Root f g ∧
      (∀ w, expressed f g w = f.has g) ∧
      (∀ w v, ¬ gains (expressed f g) w v ∧ ¬ gains (expressed f g) v w) ∧
      (∀ {B : Type} (j : II.Judgment X X B), j.signal = i.idea → III.Active j ∧ ¬ III.Passive j) ∧
      (II.FiniteAnalysis f (fun _ => True) → II.DistinctPasts f →
        ∀ y x, II.ParallelContent i y x → f.inside y g ∧ i.object y = x) := by
  obtain ⟨g,r,_,always⟩ := I.p19 h
  have fixed (w) : expressed f g w = f.has g :=
    funext fun a => propext ⟨And.right,fun _ => always a w⟩
  have no (w v) : ¬ gains (expressed f g) w v := by
    rintro ⟨a,_,missing⟩
    exact missing (always a w)
  refine ⟨g,r,fixed,fun w v => ⟨no w v,no v w⟩,?_,?_⟩
  · intro B j complete
    apply activeOfClear
    intro x y same
    rw [complete] at same
    exact congrArg j.reality (by simpa only [i.faithful] using congrArg i.object same)
  · intro back distinct
    obtain ⟨z,root,right⟩ := II.identityReport i h distinct (II.ParallelContent i)
      (II.narrowAnalysis back (fun _ _ => trivial)) (fun _ _ => id)
    rwa [r.1.2 z root.1.1.1] at right

variable (u : IV.Student i)

/-- The subject considers a particular affection with its first
cause in view. Hatred additionally requires a loss of power in
that very episode. -/
def contemplating (g : X) (s : u.Situations) :=
  ∃ a, u.exp.occurs s a ∧ refers i (study u.mind) a g

def resents (g : X) (old : u.Situations → O) :=
  contemplating u g u.exp.here ∧ III.growth (II.Reflection u.exp) old u.exp.here

theorem reflectionRetains : PartII.Determines (II.Reflection u.exp) u.exp.signal := by
  exact fun s t => (II.reflectionIff u.exp s t).mp

theorem p18 (h : I.Ground f) (p : I.Production f) {g : X} (r : I.Root f g)
    (old : u.Situations → O) (prior : PartII.Determines u.exp.signal old) :
    III.Active (II.essenceView i) ∧
    III.activeAffect old (II.Reflection u.exp) u.exp.here (contemplating u g) ∧
    ¬ resents u g old := by
  obtain ⟨z,root,adequate,all⟩ := p14 u.exp h p u.affected
  rw [r.1.2 z root.1.1.1] at all
  obtain ⟨a,event⟩ := u.affected
  have here : contemplating u g u.exp.here :=
    ⟨a,(u.exp.actual a).mpr event,(all _ event).1⟩
  have known : PartII.Determines (II.Reflection u.exp) (contemplating u g) := by
    intro s t same
    have facts : u.exp.occurs s = u.exp.occurs t :=
      funext fun e => III.reflectedEvent u.exp e s t same
    unfold contemplating
    rw [facts]
  have active := (III.activeAffectIff old _ _ _).mpr
    ⟨(III.judgedIff _ _ _).mpr ⟨here,known⟩,
      fun s t same => prior s t (reflectionRetains u s t same)⟩
  refine ⟨adequate,active,fun hate => ?_⟩
  rcases III.activeJudgment _ _ _ _ .pain (fun _ _ => hate.2) active with eq | eq <;> cases eq

/-- Forecasts need not be correct about the outcome. They must
respect the nature of the being whose reciprocal joy is sought.
An expected return of love would require a gain credited to me. -/
def returned (profile : W → A → Prop) (before : W) (me : X) (outcome : W × X) :=
  gains profile before outcome.1 ∧ outcome.2 = me

theorem p19 (h : I.Ground f) (i : II.Ideas f) {g : X} (r : I.Root f g)
    {c : III.Scene Y} (means : III.Means c) (before : W) (me : X)
    (expects : c.a.Entity → W × X → Prop) :
    ¬ means.aims true expects (returned (expressed f g) before me) := by
  obtain ⟨z,root,_,no,_⟩ := p17 h i
  rw [r.1.2 z root.1.1.1] at no
  rintro ⟨_,a,_,⟨outcome,possible⟩,goal⟩
  exact (no before outcome.1).1 (goal outcome possible).1

/-- Count a conscious love or a sorrow once per person. The initial
state carries no evidence, as in IV.36. -/
noncomputable def devotion (g : X) : Affect := by
  classical
  exact ⟨if ∃ a, u.mind.event u.mind.body a ∧
      love u.exp id III.blank (II.Reflection u.exp) (study u.mind) a g then 1 else 0,
    if resents u g III.blank then 1 else 0⟩

theorem firstLove (h : I.Ground f) (p : I.Production f) {g : X} (r : I.Root f g) :
    devotion u g = positive 1 := by
  classical
  obtain ⟨v,absent,_⟩ := u.remove u.exp.here
  have prior : ¬ III.knows III.blank u.exp.here (fun t => u.exp.live t u.mind.mind) :=
    fun knows => absent (((II.unitedPresence u.exp h u.corresponding).1.2.2 v).mp (knows v rfl))
  obtain ⟨z,rz,all⟩ := p15 (U := Unit) u.exp id h p u.corresponding u.localReports
    u.remove (fun _ _ eq => congrArg (II.Reflection u.exp) eq)
    III.blank (fun _ _ _ => rfl) prior u.affected
  rw [r.1.2 z rz.1.1.1] at all
  obtain ⟨a,event⟩ := u.affected
  have no := (p18 u h p r III.blank (fun _ _ _ => rfl)).2.2
  unfold devotion
  rw [ite_eq_left ⟨a,event,(all a event).1⟩,ite_eq_right no]
  rfl

variable {P : Type} (group : P → IV.Student i)

/-- A list records the people imagined to share the bond.
The gain per response is uniform here. -/
noncomputable def company (g : X) (k : Nat) (mine : Affect) : List P → Affect
  | [] => mine
  | y :: ys => (company g k mine ys).add (III.scale k (devotion (group y) g))

def sharesRecognition (v : IV.Student i) (source : X) :=
  ∀ {Z D : Type} {c : III.Scene Z} {other : v.Situations → D}
    (e : IV.Exchange c (II.Reflection v.exp) other),
    ¬ PartII.Determines (II.Reflection v.exp) other →
    ∀ a, v.mind.event v.mind.body a →
      e.means.aims true e.expects (fun w => IV.exercises (e.receives w) (v.recognizes source a))

/-- Measure what one would lose by sharing the good. A premium for
social rank in its own right violates this valuation. -/
def valuesKnowledge (v : IV.Student i) (g : X) (bonus : Nat) :=
  0 < bonus → ∃ a, f.has g a ∧ ¬ v.grasps g a

theorem weightedCompany (h : I.Ground f) (p : I.Production f) (me : P)
    {k : Nat} (care : 0 < k) :
    ∃ g, I.Root f g ∧ IV.Highest f g ∧
      (∀ y, sharesRecognition (group y) g) ∧
      (∀ {Z : Type} {c : III.Scene Z} (means : III.Means c) (rival : X)
          (suspects : X → Prop) (project : Prop) (bonus : Nat),
        valuesKnowledge (group me) g bonus →
        let e := III.triangle g rival 1 (III.frustration means k 1 1 bonus) suspects project
        ¬ e.hate 1 g ∧ ¬ III.envies e rival k 1) ∧
      (∀ people, company group g k (devotion (group me) g) people =
        positive (1 + people.length * k)) ∧
      ∀ few many : List P, few.length < many.length →
        (company group g k (devotion (group me) g) few).joy <
        (company group g k (devotion (group me) g) many).joy := by
  obtain ⟨g,r,highest,_,joy,grasp,_⟩ := IV.commonStudent h p i group
  have loves (y) := firstLove (group y) h p r
  let crowd := company group g k (devotion (group me) g)
  have count (people : List P) : crowd people = positive (1 + people.length * k) := by
    induction people with
    | nil => simpa [crowd,company] using loves me
    | cons y ys ih =>
      change (crowd ys).add (III.scale k (devotion (group y) g)) = _
      rw [ih,loves y]
      simp [III.scale,add,positive,Nat.succ_mul,Nat.add_assoc]
  refine ⟨g,r,highest,?_,?_,count,?_⟩
  · intro y Z D c other e gap a event
    exact (IV.educationalExchange e gap).1 _ ((IV.exerciseIff _ _).mp ((joy y).2 a event).2)
  · intro Z c means rival suspects project bonus value e
    have no : ¬ 0 < (III.frustration means k 1 1 bonus).pain := by
      intro pain
      obtain ⟨a,has,missing⟩ := value
        (((III.frustrationIff means care Nat.zero_lt_one 1 bonus).mp pain).2.2)
      exact missing ((grasp me a).mpr has)
    have cases := III.attitudes g rival 1 (III.frustration means k 1 1 bonus) suspects project
    exact ⟨fun hate => no (cases.1.mp hate).2,fun envy => no (cases.2.mp envy.1).2⟩
  · intro few many more
    change (crowd few).joy < (crowd many).joy
    have seeksFew : seeks (crowd few) := by rw [count]; exact Nat.add_pos_left (by decide) _
    have yes : seeks (devotion (group me) g) := by rw [loves]; exact Nat.zero_lt_one
    refine Nat.lt_of_lt_of_le (III.weightedAgreement care _ _ seeksFew yes).2.1 ?_
    change (crowd (me :: few)).joy ≤ _
    rw [count,count]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right k more) _

end Ethica.Proofs.V
