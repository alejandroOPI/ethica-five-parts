import Ethica.Proofs.SeparateDuties
import Ethica.Proofs.MutualReason

namespace Ethica.Proofs.IV

open I II III PartIII III.OriginOfAction III.ActualEssence III.AwareEffort
open II.ConsequentIdeas GuidedLife OwnLaws ReasonEnd RationalSources SelfPreservation JointTrials

variable {X A W O Act L F G T N J U : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L Prop}
  {x z : X} {q : Scope f Nat} {nature : X → W → N} {world : World X}
  {out : Output X L Prop} {members : X → Prop} {facts : W → F} {self : W → T}
  {panel : L → Prop} {stock : J → W → G} {danger : W → W → Prop}

namespace CivicAccord

/-- The converse at issue in IV.40. Compare all grounds of an
exercise with the partner's report. The feasible trials need
only connect alternatives at a fixed reading. -/
theorem rule (h : Ground f) (op : Operation p t m) (here : W)
    {k : L} {r : W → U → Prop}
    (cover : ∀ w v, facts w = facts v → Reach r w v)
    (concord : ∃ partner : U → _, matchOn r (account t m x k) partner) :
    uniform facts t m x k := by
  obtain ⟨partner,agree⟩ := concord
  have works : ∀ w, guides facts t m x k w := fun w =>
    (inputsIff h op).mpr fun v same => invariant agree (cover w v same)
  exact (uniformIff h op here).mpr ⟨works here,fun v _ => works v⟩

/-- Every duty on the agreed list has to be performed.
Neither the list nor the signs of success depend on the supplier. -/
def fulfils (panel : L → Prop) (_ : Prop) (answer : L → Prop) :=
  ∀ k, panel k → answer k

theorem retained (panel : L → Prop) : ReasonEnd.monotone panel (fulfils panel) :=
  fun _ _ _ keep all j key => keep j key (all j key)

open MutualReason

/-- A public choice between two providers honours a participant's
strict rankings. Ties and incomparability leave both options open. -/
def honours (q : Scope f Nat) (pool : (X → Prop) → Prop) (x a b : X) (take : Bool) :=
  (better q pool x a b → take = true) ∧ (better q pool x b a → take = false)

variable {pool : (X → Prop) → Prop} {y a b : X}

theorem decision (first : better q pool x a b) :
    (∃ take, honours q pool x a b take ∧ honours q pool y a b take) ↔
      ¬ better q pool y b a := by
  constructor
  · rintro ⟨_,one,two⟩ second
    exact Bool.false_ne_true ((two.2 second).symm.trans (one.1 first))
  intro no
  exact ⟨true,⟨fun _ => rfl,fun bad => (exclusive first bad).elim⟩,
    fun _ => rfl,fun bad => (no bad).elim⟩

theorem sharedChoice (good : organized q pool) (share : common pool x y a b)
    (first : better q pool x a b) :
    AgreeingPower.shared q x y ∧
      ∃ take, honours q pool x a b take ∧ honours q pool y a b take := by
  obtain ⟨second,together⟩ := carry good share first
  exact ⟨together,(decision first).mpr (exclusive second)⟩

end CivicAccord

open CivicAccord SeparateDuties

/-- IV.40. A contribution whose withdrawal breaks a common
undertaking, and a disturbance frustrating that same undertaking.
Recover both comparisons from the shared sources. Extract which
exercise the contributor sustains and which the disturbance stops. -/
theorem p40 (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0)
    (base : ∀ j, Reason o (stock j)) (access : From stock facts)
    (via : ∀ k, panel k → ∃ y, route q out (i.idea o.subject) y k)
    (fromView : ∀ k, panel k → covers t m (view o) self o.now (i.idea o.subject) k)
    (fromSelf : ∀ k, panel k → covers t m self facts o.now (i.idea o.subject) k)
    (heard : ∀ k, panel k → audible m (t.source o.now) (i.idea o.subject) k)
    (trials : X → L → W → U → Prop)
    (cover : ∀ k, panel k → ∀ y l, m.uses (y,l) (i.idea o.subject,k) →
      ∀ w v, facts w = facts v → Reach (trials y l) w v)
    (concord : ∀ k, panel k → ∀ y l, m.uses (y,l) (i.idea o.subject,k) →
      ∃ partner : U → Prop, matchOn (trials y l)
        (fun w => play t m (i.idea o.subject) k w y l) partner)
    (kept : ∀ k, panel k → value t m (i.idea o.subject) k o.now)
    (withdraw : ∃ k, panel k ∧ ¬ without t m (i.idea o.subject) o.now z k)
    (risk : ∀ u v, facts u = facts v → ∀ d, danger u d ↔ danger v d)
    (breach : ∃ v, danger o.now v ∧ ∃ k, panel k ∧ ¬ value t m (i.idea o.subject) k v) :
    let x := i.idea o.subject
    (∀ bad, From stock (CertainValue.appraisal t m x z (fulfils panel) True danger bad) ∧
      CertainValue.appraisal t m x z (fulfils panel) True danger bad o.now) ∧
    (∃ k, panel k ∧ value t m x k o.now ∧ ¬ without t m x o.now z k ∧
      Reason o (account t m x k) ∧ effort q t m out x o.now k ∧
      f.cause z x ∧ ∃ j, m.uses (z,j) (x,k) ∧ clear o t m z j) ∧
    ∃ v k, danger o.now v ∧ panel k ∧ ¬ value t m x k v ∧
      byNature t m self o.now x k ∧ effort q t m out x o.now k := by
  intro x
  have tests : Panel o q t m out self facts panel :=
    ⟨via,fun k key => publicRule h op o.now (heard k key) trials (cover k key)
      (concord k key),fromView,fromSelf⟩
  obtain ⟨j,key,gone⟩ := withdraw
  have no : ¬ fulfils panel True (without t m x o.now z) := fun all => gone (all j key)
  obtain ⟨first,source⟩ := IV.p26 (e := True) h op law here (origin base access)
    tests (retained panel) kept no id
  obtain ⟨v,harm,k,on,off⟩ := breach
  obtain ⟨_,mine,active,_⟩ := first k on (kept k on)
  exact ⟨fun bad => ⟨CertainValue.derived h op access tests (retained panel)
    (fun _ => risk) z True,kept,no,fun _ => ⟨v,harm,fun all => off (all k on)⟩⟩,
    source,v,k,harm,on,off,mine,active⟩

end Ethica.Proofs.IV
