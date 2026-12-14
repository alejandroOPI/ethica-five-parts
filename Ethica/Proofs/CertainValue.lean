import Ethica.Proofs.ReasonEnd
import Ethica.Proofs.RationalSources
import Ethica.Proofs.LocalKinds
import Ethica.Proofs.Certainty

namespace Ethica.Proofs.IV

open I II III PartIII III.OriginOfAction III.ActualEssence III.AwareEffort
open II.ConsequentIdeas II.Certainty II.LocalKinds ReasonEnd RationalSources SelfPreservation

variable {X A W O Act L F G T N K J : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L Prop}
  {x z : X} {q : Scope f Nat} {nature : X → W → N} {world : World X}
  {out : Output X L Prop} {members : X → Prop} {facts : W → F} {self : W → T}
  {panel : L → Prop} {verdict : Prop → (L → Prop) → Prop} {e : Prop}
  {stock : J → W → G} {danger : W → W → Prop} {adverse : Bool}
  {b : EvidenceBook i W K} {can : (K → Prop) → Prop} {keys : K → Prop}

namespace CertainValue

/-- IV.D1 and D2. A good contributes to securing the end. For the
adverse judgment, a specified disturbance can prevent enjoyment
of that good. There need not be any actual loss on this occasion. -/
def appraisal (t : History f W Act) (m : Mechanism f Act L Prop) (x z : X)
    (verdict : Prop → (L → Prop) → Prop) (e : Prop) (danger : W → W → Prop)
    (adverse : Bool) (w : W) :=
  verdict e (fun k => value t m x k w) ∧ ¬ verdict e (without t m x w z) ∧
    (adverse = true → ∃ v, danger w v ∧ ¬ verdict e (fun k => value t m x k v))

/-- The complete account of an exercise also determines the
outcome of the probe that omits a given contributor. -/
theorem probeEqual (h : Ground f) (op : Operation p t m) {j : L} {u v : W}
    (same : account t m x j u = account t m x j v) (z : X) :
    without t m x u z j = without t m x v z j := by
  obtain ⟨_,rooted,_⟩ := I.totalOperation h p op
  have src := (rooted.1.2 _ (t.divine u).1).trans (rooted.1.2 _ (t.divine v).1).symm
  unfold without
  rw [src]
  exact m.localAnswer _ _ _ _ _ fun y l edge d =>
    and_congr_right fun _ => (accountIff h op).mp same y l edge d

/-- The entire comparative question is inferable from the fixed
stock. No new observation of the hypothetical outcome is needed.
For an adverse judgment the stock must also locate the possible
disturbances, though no answer about their effects is assumed. -/
theorem derived (h : Ground f) (op : Operation p t m)
    (useFacts : From stock facts) (tests : Panel o q t m out self facts panel)
    (more : ReasonEnd.monotone panel verdict)
    (access : adverse = true → ∀ u v, facts u = facts v → ∀ d, danger u d ↔ danger v d)
    (z : X) (e : Prop) :
    From stock (appraisal t m (i.idea o.subject) z verdict e danger adverse) := by
  obtain ⟨decode,law⟩ := factor.mp useFacts
  let question := appraisal t m (i.idea o.subject) z verdict e danger adverse
  apply factor.mpr
  refine ⟨fun packet => ∃ u, readings stock u = packet ∧ question u, fun v => propext ?_⟩
  refine ⟨?_,fun yes => ⟨v,rfl,yes⟩⟩
  rintro ⟨u,same,yes,no,risk⟩
  have eq : facts u = facts v := (law u).symm.trans ((congrArg decode same).trans (law v))
  have seen (j) (key : panel j) :
      account t m (i.idea o.subject) j u = account t m (i.idea o.subject) j v := by
    obtain ⟨read,rule⟩ := tests.rule j key
    rw [← rule,← rule,eq]
  refine ⟨more e _ _ (fun j key => Eq.mp (congrArg Prod.fst (seen j key))) yes,
    fun hit => no (more e _ _ (fun j key => Eq.mpr (probeEqual h op (seen j key) z)) hit),?_⟩
  intro bad
  obtain ⟨d,possible,loss⟩ := risk bad
  exact ⟨d,(access bad u v eq d).mp possible,loss⟩

/-- II.41 and the converse in II.43S. An unrefuted answer
obtained from the original sources is right and can be known
to be right at every level of faithful reflection. -/
theorem assured (h : Ground f) (base : ∀ j, Reason o (stock j)) {target : W → Prop}
    (proof : From stock target) (fit : FullAccount.Fit b can o.now) (use : can keys)
    (read : ∀ v, b.agrees o.now v keys → view o o.now = view o v)
    (report : O → Prop)
    (accepted : ¬ b.excluded can (fun v => target v = report (view o o.now)) o.now) :
    right o report target o.now ∧
    ∀ (a : Form.Display o) n, a.knowsAgain (right o report target) n o.now := by
  have known := origin base proof
  have route : Origin b keys (fun (_ : Unit) _ => True) o.now .reason target :=
    .observed known read
  have correct : right o report target o.now :=
    route.unrefuted h fit use (by intro eq; cases eq) accepted
  exact ⟨correct,fun a n => (reflectionIff a report target n o.now).mpr ⟨correct,known.settled⟩⟩

/-- A risk to the good may affect a different exercise from the
one lost under withdrawal. Trace a lost exercise to a changed
input in an admitted history. -/
theorem impediment (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0) (reason : Reason o facts)
    (tests : Panel o q t m out self facts panel)
    (more : ReasonEnd.monotone panel verdict)
    (risk : appraisal t m (i.idea o.subject) z verdict e danger true o.now) :
    let x := i.idea o.subject
    ∃ v j, danger o.now v ∧ panel j ∧ value t m x j o.now ∧ ¬ value t m x j v ∧
      Reason o (account t m x j) ∧ effort q t m out x o.now j ∧
      ∃ y k, m.uses (y,k) (x,j) ∧ value t m y k o.now ≠ value t m y k v := by
  intro x
  obtain ⟨v,possible,loss⟩ := risk.2.2 rfl
  obtain ⟨j,key,yes,no⟩ :=
    (difference more risk.1 loss).resolve_left (fun bad => bad.2 bad.1)
  obtain ⟨route,_,work,_⟩ := exercise h op law here reason tests key yes
  refine ⟨v,j,possible,key,yes,no,route,work,?_⟩
  apply Classical.byContradiction
  intro none
  have eq : account t m x j o.now = account t m x j v := by
    apply (accountIff h op).mpr
    intro y k edge d
    have same : value t m y k o.now = value t m y k v :=
      Classical.byContradiction fun diff => none ⟨y,k,edge,diff⟩
    rw [readIff h op,readIff h op,same]
  exact no (Eq.mp (congrArg Prod.fst eq) yes)

end CertainValue
open CertainValue

/-- IV.27 with the end held fixed. The report names the benefit
of z, or the danger to that benefit. The end and the permitted
scope of its assessment must be specified independently. -/
theorem p27 (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0) (base : ∀ j, Reason o (stock j))
    (useFacts : From stock facts) (tests : Panel o q t m out self facts panel)
    (more : ReasonEnd.monotone panel verdict)
    (access : adverse = true → ∀ u v, facts u = facts v → ∀ d, danger u d ↔ danger v d)
    (fit : FullAccount.Fit b can o.now) (use : can keys)
    (read : ∀ v, b.agrees o.now v keys → view o o.now = view o v)
    (report : O → Prop) (yes : report (view o o.now))
    (accepted : ¬ b.excluded can (fun v =>
      CertainValue.appraisal t m (i.idea o.subject) z verdict e danger adverse v = report (view o o.now)) o.now) :
    let x := i.idea o.subject
    (∀ (a : Form.Display o) n,
      a.knowsAgain (right o report (CertainValue.appraisal t m x z verdict e danger adverse)) n o.now) ∧
    (∃ j, panel j ∧ value t m x j o.now ∧ ¬ without t m x o.now z j ∧
      Reason o (account t m x j) ∧ effort q t m out x o.now j ∧
      f.cause z x ∧ ∃ k, m.uses (z,k) (x,j) ∧ clear o t m z k) ∧
    (adverse = true → ∃ v j, danger o.now v ∧ panel j ∧ value t m x j o.now ∧
      ¬ value t m x j v ∧ Reason o (account t m x j) ∧ effort q t m out x o.now j ∧
      ∃ y k, m.uses (y,k) (x,j) ∧ value t m y k o.now ≠ value t m y k v) := by
  intro x
  have proof := derived h op useFacts tests more access z e
  obtain ⟨correct,again⟩ := assured h base proof fit use read report accepted
  have trueHere : CertainValue.appraisal t m x z verdict e danger adverse o.now := Eq.mp correct yes
  have reason := origin base useFacts
  refine ⟨again,(IV.p26 h op law here reason tests more trueHere.1 trueHere.2.1 id).2,?_⟩
  rintro rfl
  exact impediment h op law here reason tests more trueHere

end Ethica.Proofs.IV
