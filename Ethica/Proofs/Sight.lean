import Ethica.Proofs.Requital

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y F Z H W O : Type} {g : Gift X Y F}

/-- A report to the giver selects a class of possible receptions.
Even an incorrect verdict has to fit some reception in that class. -/
structure Notice (cases : W → Requital g Z H) (O : Type) where
  signal : W → O
  verdict : O → Prop
  supported : ∀ w, ∃ v, signal w = signal v ∧ verdict (signal w) = (cases v).grateful

namespace Notice

variable {cases : W → Requital g Z H} (r : Notice cases O) (w : W)

def judgment : II.Judgment W O Prop :=
  ⟨r.signal,fun v => (cases v).grateful,r.verdict,r.supported⟩

/-- Read "sees" as a negative judgment that leaves no
incompatible answer open on the present evidence. -/
def sees := ¬ r.verdict (r.signal w) ∧ ¬ II.CanDoubt r.judgment w

theorem seesIff : r.sees w ↔ ∀ v, r.signal w = r.signal v → ¬ (cases v).grateful := by
  constructor
  · rintro ⟨no,sure⟩ v eq yes
    exact sure ⟨_,⟨v,eq.symm,rfl⟩,fun h => no (Eq.mp h yes)⟩
  · intro none
    have clear : II.ClearAt r.judgment w :=
      fun v eq => propext ⟨fun h => (none w rfl h).elim,fun h => (none v eq h).elim⟩
    obtain ⟨v,eq,answer⟩ := r.supported w
    exact ⟨fun yes => none v eq (Eq.mp answer yes),(II.certaintyReport _ _).mp clear |>.2.1⟩

theorem certainty (seen : r.sees w) :
    ¬ (cases w).grateful ∧ ∀ n, II.Reflects r.judgment n w := by
  have none := (r.seesIff w).mp seen
  have clear : II.ClearAt r.judgment w :=
    fun v eq => propext ⟨fun h => (none w rfl h).elim,fun h => (none v eq h).elim⟩
  exact ⟨none w rfl,((II.certaintyReport _ _).mp clear).1⟩

def survives (why : Purpose) := ∃ v, r.signal w = r.signal v ∧ (cases v).supports why

open Classical in
noncomputable def keeps (why : Purpose) : Bool := if r.survives w why then true else false

def hurt (why : Purpose) := avoids (g.scene.reaction (r.keeps w why))

theorem appearance (why : Purpose) :
    g.scene.seen (r.keeps w why) (g.scene.time+1) ↔ r.survives w why := by
  rw [(g.scene.appearances _).2]
  simp [keeps]

/-- III.41 can explain why praise is accompanied by reciprocal
love when it is tied to a loving reception. An independent audience
need not register any of these signs. -/
def personal := ∀ v, r.signal w = r.signal v → (cases v).supports .honor →
  g.mine.love g.now g.recipient ∧ (cases v).welcome ∧
    (cases v).signs.presented ∧ (cases v).signs.unearned

def available (why : Purpose) := ∀ v, r.signal w = r.signal v →
  (cases v).supports why → (cases v).opportunity

def unresponsive := ∀ v, r.signal w = r.signal v → ¬ (cases v).intended

theorem oneSided (no : ¬ g.mine.love g.now g.recipient) :
    r.sees w ∧ (¬ r.unresponsive w ↔ ∃ v, r.signal w = r.signal v ∧
      (cases v).welcome ∧ (cases v).warm ∧ (cases v).opportunity) := by
  refine ⟨(r.seesIff _).mpr fun _ _ h => no h.1,?_⟩
  simp only [unresponsive,Requital.intendedIff,Classical.not_forall,exists_prop,
    Classical.not_not]

theorem denied (why : Purpose) (seen : r.sees w) :
    r.survives w why ↔ ∃ v, r.signal w = r.signal v ∧ (cases v).supports why ∧
      (¬ g.mine.love g.now g.recipient ∨ ¬ (cases v).warm ∨
        ¬ (cases v).q.act.imagined true ∨ ¬ (cases v).q.alters true) := by
  constructor
  · rintro ⟨v,eq,hope⟩
    exact ⟨v,eq,hope,(cases v).missing.mp ((r.seesIff w).mp seen v eq)⟩
  · rintro ⟨v,eq,hope,_⟩
    exact ⟨v,eq,hope⟩

end Notice

def Scene.lostTest (c : Scene X) := ∃ k,
  Fits (c.activity (c.option true)) k ∧ ¬ Fits (c.activity (c.option false)) k

theorem Scene.lostTestIff (c : Scene X) :
    c.lostTest ↔ c.a.body (c.option false) < c.a.body (c.option true) := by
  rw [Measures.body,Measures.body,scaleComparison c.a.bodyScale]
  constructor
  · rintro ⟨k,before,gone⟩
    exact Nat.lt_of_not_ge fun le => gone ((fitsIffCount (c.a.countBody _) k).mpr
      (Nat.le_trans ((c.a.countBody _).2 k before) le))
  · intro less
    exact ⟨_,(c.a.countBody _).1,fun h => Nat.not_le_of_lt less ((c.a.countBody _).2 _ h)⟩

variable {cases : W → Requital g Z H}

/-- III.42. The report must exclude the very response imagined
by the giver, and losing it must cost a capacity. Each condition
can be tested independently of the giver's present sadness. -/
theorem expectedReward [DecidableEq Y] (g : Gift X Y F) (why : Purpose)
    (praise : g.scene.a.Entity → Prop) (motive : g.motivated praise why)
    {cases : W → Requital g Z H} (r : Notice cases O) (w : W) :
    seeks g.esteem ∧ g.scene.affirms ∧
    (r.hurt w why ↔ g.scene.lostTest ∧ ¬ r.survives w why) ∧
    (r.sees w → ¬ (cases w).grateful ∧ (∀ n, II.Reflects r.judgment n w) ∧
      (g.scene.lostTest → (¬ r.hurt w why ↔
        ∃ v, r.signal w = r.signal v ∧ (cases v).supports why ∧
          (¬ g.mine.love g.now g.recipient ∨ ¬ (cases v).warm ∨
            ¬ (cases v).q.act.imagined true ∨ ¬ (cases v).q.alters true))) ∧
      (r.available w why → (why = .honor → r.personal w) →
        (r.hurt w why ↔ g.scene.lostTest))) ∧
    (g.scene.noReplacement → g.scene.lostTest) := by
  obtain ⟨_,_,glad,love⟩ := g.anticipation praise why motive
  obtain ⟨affirm,_,_,reaction,loss⟩ := lovedOption g.scene g.initial love g.kept
  have exactLoss : r.hurt w why ↔ g.scene.lostTest ∧ ¬ r.survives w why := by
    rw [Notice.hurt,reaction,r.appearance,g.scene.lostTestIff,and_comm]
  refine ⟨glad,affirm,exactLoss,?_,fun fixed => g.scene.lostTestIff.mpr
    ((reaction false).mp ((loss fixed false).2.mpr rfl)).2⟩
  intro seen
  obtain ⟨trueHere,reflect⟩ := r.certainty w seen
  refine ⟨trueHere,reflect,?_,?_⟩
  · intro drop
    rw [exactLoss,and_iff_right drop,Classical.not_not]
    exact r.denied w why seen
  · intro means honor
    have excluded : ¬ r.survives w why := by
      rintro ⟨v,eq,hope⟩
      apply (r.seesIff w).mp seen v eq
      apply (cases v).effort.mpr
      have path := means v eq hope
      cases why with
      | love => exact ⟨(show g.FromLove from motive).loves,hope,path⟩
      | honor =>
        obtain ⟨kind,heard,source,innocent⟩ := honor rfl v eq hope
        exact ⟨kind,((cases v).reciprocity heard source innocent).1,path⟩
    exact exactLoss.trans (and_iff_left excluded)

namespace Notice

variable (r : Notice cases O) (w : W) (why : Purpose)

/-- Refining the evidence preserves a determination of ingratitude.
It can remove grounds for hope. -/
def refines {P : Type} (s : Notice cases P) :=
  ∀ u v, s.signal u = s.signal v → r.signal u = r.signal v

theorem finer {P : Type} (s : Notice cases P) (more : r.refines s) :
    (r.sees w → s.sees w) ∧ (s.survives w why → r.survives w why) := by
  refine ⟨fun seen => (s.seesIff w).mpr fun v eq =>
    (r.seesIff w).mp seen v (more _ _ eq),?_⟩
  rintro ⟨v,eq,yes⟩
  exact ⟨v,more _ _ eq,yes⟩

def full (cases : W → Requital g Z H) : Notice cases W where
  signal := id
  verdict v := (cases v).grateful
  supported v := ⟨v,rfl,rfl⟩

/-- Does the implication from seen ingratitude to sadness hold
through every further discrimination of the present possibilities? -/
def robust := ∀ {P : Type} (s : Notice cases P), r.refines s →
  ∀ v, r.signal w = r.signal v → s.sees v → s.hurt v why

theorem robustIff [DecidableEq Y] (praise : g.scene.a.Entity → Prop) (motive : g.motivated praise why)
    (loss : g.scene.lostTest) :
    r.robust w why ↔ ∀ v, r.signal w = r.signal v → (cases v).supports why →
      g.mine.love g.now g.recipient ∧ (cases v).warm ∧ (cases v).opportunity := by
  constructor
  · intro always v same hope
    apply (cases v).effort.mp
    apply Classical.byContradiction
    intro no
    have known : (full cases).sees v := by
      rw [seesIff]
      intro u eq
      change v = u at eq
      exact eq ▸ no
    have hurt := always (full cases) (fun _ _ eq => congrArg r.signal eq) v same known
    exact ((expectedReward g why praise motive (full cases) v).2.2.1.mp hurt).2 ⟨v,rfl,hope⟩
  · rintro localRule P s more v same seen
    refine (expectedReward g why praise motive s v).2.2.1.mpr ⟨loss,?_⟩
    rintro ⟨u,eq,hope⟩
    exact (s.seesIff v).mp seen u eq
      ((cases u).effort.mpr (localRule u (same.trans (more _ _ eq)) hope))

/-- Instead of a failure of reciprocity in fact, suppose the report
excludes a loving effort in response to a gift *taken* as loving. -/
def fromRecipient := ∀ {P : Type} (s : Notice cases P), r.refines s →
  ∀ v, r.signal w = r.signal v → s.unresponsive v → s.hurt v why

theorem intentionIff [DecidableEq Y] (praise : g.scene.a.Entity → Prop)
    (motive : g.motivated praise why) (loss : g.scene.lostTest) :
    r.fromRecipient w why ↔ ∀ v, r.signal w = r.signal v → (cases v).supports why →
      (cases v).welcome ∧ (cases v).warm ∧ (cases v).opportunity := by
  constructor
  · intro allReports v same hope
    apply (cases v).intendedIff.mp
    apply Classical.byContradiction
    intro no
    have absent : (full cases).unresponsive v := by
      intro u eq
      change v = u at eq
      exact eq ▸ no
    have pain := allReports (full cases) (fun _ _ eq => congrArg r.signal eq) v same absent
    exact ((expectedReward g why praise motive (full cases) v).2.2.1.mp pain).2 ⟨v,rfl,hope⟩
  · rintro rule P s more v same none
    apply (expectedReward g why praise motive s v).2.2.1.mpr
    refine ⟨loss,?_⟩
    rintro ⟨u,eq,hope⟩
    exact none u eq ((cases u).intendedIff.mpr (rule u (same.trans (more _ _ eq)) hope))

/-- In every reception preserving the prospect of praise, the
recipient sees the gift as an unearned expression of love. -/
def understood := ∀ v, r.signal w = r.signal v → (cases v).supports .honor →
    (cases v).welcome ∧ (cases v).signs.presented ∧ (cases v).signs.unearned

/-- The recipient's response follows from III.41. With actual
reciprocity, praise still possible forces one further requirement. -/
theorem praiseIff [DecidableEq Y] (praise : g.scene.a.Entity → Prop)
    (motive : g.motivated praise .honor) (loss : g.scene.lostTest)
    (link : r.understood w) (means : r.available w .honor) :
    r.fromRecipient w .honor ∧
      (r.robust w .honor ↔ (r.survives w .honor → g.mine.love g.now g.recipient)) := by
  have response : r.fromRecipient w .honor := by
    apply (r.intentionIff w .honor praise motive loss).mpr
    intro v same hope
    obtain ⟨gift,signs,free⟩ := link v same hope
    exact ⟨gift,((cases v).reciprocity gift signs free).1,means v same hope⟩
  refine ⟨response,?_⟩
  rw [r.robustIff w .honor praise motive loss]
  constructor
  · rintro allCases ⟨v,same,hope⟩
    exact (allCases v same hope).1
  · intro kind v same hope
    exact ⟨kind ⟨v,same,hope⟩,
      ((r.intentionIff w .honor praise motive loss).mp response v same hope).2⟩

theorem loveIff [DecidableEq Y] (motive : g.FromLove) (loss : g.scene.lostTest) :
    r.robust w .love ↔ r.available w .love := by
  rw [r.robustIff w .love (fun _ => False) motive loss]
  exact ⟨fun h v eq yes => (h v eq yes).2.2,
    fun h v eq yes => ⟨motive.loves,yes,h v eq yes⟩⟩

/-- Detecting every ungrateful reception requires separating
it from each grateful one. -/
theorem distinguishes :
    (∀ v, ¬ (cases v).grateful → r.sees v) ↔
      ∀ u v, ¬ (cases u).grateful → (cases v).grateful → r.signal u ≠ r.signal v := by
  exact ⟨fun known u v no yes same => (r.seesIff u).mp (known u no) v same yes,
    fun split u no => (r.seesIff u).mpr fun v same yes => split u v no yes same⟩

end Notice

end Ethica.Proofs.III
