import Ethica.Proofs.Esteem
import Ethica.Proofs.Conflict

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y F Z W : Type}

/-- The particular gift did please the recipient. Whether it is
credited to the giver and whether that deed is praised remain
separate. A return service might be unavailable or costly. -/
structure Receipt (g : Gift X Y F) (Z : Type) where
  reaction : Encounter Y F
  later : Nat
  afterGift : g.now < later
  sees : reaction.seen later g.giver
  benefit : Affect
  pleases : seeks benefit
  felt : reaction.felt later benefit
  praise : g.scene.a.Entity → Prop
  choices : RivalEfforts Z
  care : Nat
  risk : Nat
  cares : reaction.credits later g.giver benefit → 0 < care
  responds : reaction.credits later g.giver benefit →
    seeks (pull true care benefit.joy) → choices.scenes.pleasant.gain
  expects : choices.scenes.pleasant.a.Entity → Affect → Prop
  possible : ∀ u, choices.act.serves true u → ∃ a, expects u a
  prospect : ∀ u, choices.act.serves true u → ∀ a, expects u a → a = positive benefit.joy
  refrain : 0 < risk → choices.alarm.preventable choices.abstain

namespace Receipt

variable {g : Gift X Y F} (r : Receipt g Z)

def credited := r.reaction.credits r.later g.giver r.benefit

/-- Definition of the Affects XXXIV, read first as a loving
endeavor directed to the benefactor. No delivery is required. -/
def grateful := r.credited ∧ r.choices.act.aims true r.expects (approves true)
def able := r.choices.act.imagined true

/-- On a second reading the endeavor must also hold its own
against any motive to refrain. -/
def effective := r.grateful ∧ r.choices.prevails (strength true r.care r.benefit.joy r.risk 1) true
def safe := r.risk ≤ r.care * r.benefit.joy

theorem responseIff :
    (r.credited → r.reaction.love r.later g.giver) ∧
    (r.grateful ↔ r.credited ∧ r.able) ∧ (r.effective ↔ (r.credited ∧ r.able) ∧ r.safe) := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) r.pleases
  have act (credit : r.credited) (can : r.able) :=
    scaledConflict r.choices true (r.cares credit) pos r.risk Nat.zero_lt_one
      (r.responds credit) can r.expects r.possible r.prospect r.refrain
  have first : r.grateful ↔ r.credited ∧ r.able := by
    refine ⟨?_,fun ⟨credit,can⟩ => ⟨credit,(act credit can).1⟩⟩
    rintro ⟨credit,_,u,begun,_⟩
    exact ⟨credit,(r.choices.act.routeIff r.choices.actBack true).mpr ⟨u,begun⟩⟩
  refine ⟨fun cause => ⟨_,Or.inl ⟨r.sees,r.felt⟩,cause,pos⟩,first,?_⟩
  rw [effective,first]
  exact and_congr_right fun h => (act h.1 h.2).2.1

end Receipt

inductive Purpose
  | love
  | honor

namespace Gift

variable (g : Gift X Y F)

/-- The honor motive requires anticipated praise for this very
action. Its audience need not be the recipient. -/
def motivated (expectsPraise : g.scene.a.Entity → Prop) : Purpose → Prop
  | .love => g.FromLove
  | .honor => expectsPraise g.service ∧ g.predicted.credits g.now g.giver g.image.observed

theorem anticipation [DecidableEq Y] (expectsPraise : g.scene.a.Entity → Prop)
    (why : Purpose) (motive : g.motivated expectsPraise why) :
    (why = .love → g.aims ∧ g.accepted) ∧ (why = .honor → expectsPraise g.service) ∧
    seeks g.esteem ∧ (g.scene.attitude g.initial).love g.scene.object () := by
  have report : (why = .love → g.aims ∧ g.accepted) ∧
      (why = .honor → expectsPraise g.service) ∧ seeks g.esteem := by
    cases why with
    | love =>
      obtain ⟨aim,yes,warm,_⟩ := forecastReturn g motive
      exact ⟨fun _ => ⟨aim,yes⟩,by simp,warm⟩
    | honor =>
      obtain ⟨praise,assigned⟩ := motive
      have id := g.identifies _ _ assigned
      exact ⟨by simp,fun _ => praise,(rehearsedCredit _ _ _).1.mpr ⟨id.symm,g.pleasure⟩⟩
  have glad : seeks g.image.response := by
    have h := report.2.2
    unfold esteem attributed at h
    split at h
    · exact h
    · exact (Nat.lt_irrefl _ h).elim
  exact ⟨report.1,report.2.1,report.2.2,
    (g.scene.attitudeIff _ g.external).1.mpr (g.initialRise glad)⟩

end Gift

/-- Evidence about the result of the service. Different possible
explanations of the same report can disagree about credit or risk. -/
structure Reception (g : Gift X Y F) (Z W : Type) where
  possible : W → Prop
  live : ∃ w, possible w
  account : W → Receipt g Z

namespace Reception

variable {g : Gift X Y F} (r : Reception g Z W)

def supports (why : Purpose) (w : W) :=
  match why with
  | .love => (r.account w).credited
  | .honor => (r.account w).praise g.service

def rulesOut (claim : W → Prop) := ∀ w, r.possible w → ¬ claim w

open Classical in
/-- The next observation vetoes the imagined source of joy only
if every compatible account rules it out. -/
noncomputable def retains (why : Purpose) : Bool :=
  if ∃ w, r.possible w ∧ r.supports why w then true else false

theorem excluded (why : Purpose) :
    r.retains why = false ↔ r.rulesOut (r.supports why) := by
  simp [retains,rulesOut]

def ungrateful := r.rulesOut fun w => (r.account w).grateful
def restrained := r.rulesOut fun w => (r.account w).effective

/-- Does the hope of praise depend on the recipient's recognition?
For a gift seeking returned affection this is automatic. -/
def depends (why : Purpose) :=
  ∀ w, r.possible w → r.supports why w → (r.account w).credited

theorem affection : r.depends .love := fun _ _ h => h

def opportunity := ∀ w, r.possible w → (r.account w).credited → (r.account w).able

theorem absentCredit (means : r.opportunity) :
    r.ungrateful ↔ r.rulesOut (fun w => (r.account w).credited) := by
  apply forall_congr'
  intro w
  apply forall_congr'
  intro ok
  exact not_congr ((r.account w).responseIff.2.1.trans
    ⟨And.left,fun yes => ⟨yes,means w ok yes⟩⟩)

end Reception

/-- III.42, recognition reading. Under a fixed background, being pained by the report
is equivalent to loss of every remaining ground for the hoped-for
response. Failure of an effective return is weaker than absence of
the endeavor. The final equivalence identifies the exceptions. -/
theorem recognitionLoss [DecidableEq Y] (g : Gift X Y F) (why : Purpose)
    (expectsPraise : g.scene.a.Entity → Prop) (motive : g.motivated expectsPraise why)
    (r : Reception g Z W) (fixed : g.scene.noReplacement) :
    let hurt := avoids (g.scene.reaction (r.retains why))
    seeks g.esteem ∧ g.scene.affirms ∧
    (hurt ↔ r.rulesOut (r.supports why)) ∧
    (r.ungrateful → r.depends why → r.opportunity → hurt) ∧
    (why = .love → r.opportunity → (hurt ↔ r.ungrateful)) ∧
    (r.restrained → (¬ hurt ↔ ∃ w, r.possible w ∧ r.supports why w ∧
      (¬ (r.account w).credited ∨ ¬ (r.account w).able ∨ ¬ (r.account w).safe))) := by
  intro hurt
  obtain ⟨_,_,glad,love⟩ := g.anticipation expectsPraise why motive
  obtain ⟨effort,_,_,_,loss⟩ := lovedOption g.scene g.initial love g.kept
  have precise := (loss fixed (r.retains why)).2.trans (r.excluded why)
  refine ⟨glad,effort,precise,?_,?_,?_⟩
  · exact fun absent link means => precise.mpr fun w ok yes =>
      (r.absentCredit means).mp absent w ok (link w ok yes)
  · rintro rfl means
    exact precise.trans (r.absentCredit means).symm
  · intro none
    constructor
    · intro no
      have remains : ∃ w, r.possible w ∧ r.supports why w :=
        Classical.byContradiction fun all => no (precise.mpr fun w ok yes => all ⟨w,ok,yes⟩)
      obtain ⟨w,ok,yes⟩ := remains
      refine ⟨w,ok,yes,?_⟩
      by_cases credit : (r.account w).credited
      · by_cases can : (r.account w).able
        · exact Or.inr (Or.inr fun safe => none w ok ((r.account w).responseIff.2.2.mpr ⟨⟨credit,can⟩,safe⟩))
        · exact Or.inr (Or.inl can)
      · exact Or.inl credit
    · rintro ⟨w,ok,yes,_⟩ pain
      exact precise.mp pain w ok yes

/-- The love reading only needs ability in accounts which credit
the giver. Restraint does not by itself rule out the endeavor. -/
theorem loveLoss [DecidableEq Y] (g : Gift X Y F) (love : g.FromLove)
    (r : Reception g Z W) (fixed : g.scene.noReplacement) (can : r.opportunity) :
    avoids (g.scene.reaction (r.retains .love)) ↔ r.ungrateful :=
  (recognitionLoss g .love (fun _ => False) love r fixed).2.2.2.2.1 rfl can

/-- For a known absence of gratitude despite available means,
the dependence of praise on recognition is also necessary. -/
theorem honorLoss [DecidableEq Y] (g : Gift X Y F)
    (expectsPraise : g.scene.a.Entity → Prop) (honor : g.motivated expectsPraise .honor)
    (r : Reception g Z W) (fixed : g.scene.noReplacement)
    (can : r.opportunity) (absent : r.ungrateful) :
    avoids (g.scene.reaction (r.retains .honor)) ↔ r.depends .honor := by
  have test := recognitionLoss g .honor expectsPraise honor r fixed
  exact ⟨fun pain w ok yes => (test.2.2.1.mp pain w ok yes).elim,
    fun dep => test.2.2.2.1 absent dep can⟩

end Ethica.Proofs.III
