import Ethica.Proofs.OwnLaws
import Ethica.Proofs.FirstVirtue

namespace Ethica.Proofs.IV

open I II III PartIII II.ConsequentIdeas III.OriginOfAction
open III.ActualEssence III.AwareEffort OwnLaws SelfPreservation

variable {X A W O F T N Act L D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L D}
  {x y : X} {k j : L} {w v : W} {self : W → T} {facts : W → F}

namespace GuidedLife

/-- Audit of II.40's broad interface. The fields of Perceived,
taken alone, allow a world-dependent feature with equal values
at every bearer. With one encounter this admits every locally
settled question. Fix the source independently before testing
whether it suffices to guide a particular action. -/
theorem unrestricted {G : Type} {d : Trials o Nat} {r : CausalAccount f}
    {a z : X} {n : Nat} {feature : W → X → G}
    (now : d.date n = o.now) (hit : CommonFeatures.Perceived d r a n x z feature) :
    Reason o facts ↔ Profiles.Settled (view o) facts o.now := by
  refine ⟨fun route => route.settled,fun access => ?_⟩
  have known : Profiles.Settled (view o) facts (d.date n) := now.symm ▸ access
  have projected : CommonFeatures.Perceived d r a n x z (fun w _ => facts w) :=
    ⟨hit.subject,hit.encounter,hit.own,rfl,known,known⟩
  exact .internal d now projected

/-- Test all actual inputs of the response against one fixed
source of rational information, at the point of acting. -/
def guides (facts : W → F) (t : History f W Act) (m : Mechanism f Act L D)
    (y : X) (j : L) (w : W) :=
  ∀ z l, m.uses (z,l) (y,j) → Profiles.Settled facts (value t m z l) w

theorem inputsIff (h : Ground f) (op : Operation p t m) :
    guides facts t m y j w ↔ Profiles.Settled facts (account t m y j) w := by
  constructor
  · intro all v same
    apply (accountIff h op).mpr
    intro z l edge a
    rw [readIff h op,readIff h op,all z l edge v same]
  intro fixed z l edge v same
  have before := (readIff h op w z l _).mpr rfl
  exact ((readIff h op v z l _).mp (((accountIff h op).mp (fixed v same) z l edge _).mp before)).symm

theorem understanding (h : Ground f) (op : Operation p t m)
    (reason : Reason o facts) (guided : guides facts t m y j o.now) :
    action o t m y j :=
  (origins h op o y j).1.mpr fun z l edge =>
    (guided z l edge).refine reason.settled

/-- To pass from IV.D8 to guidance the rational facts need to
distinguish just the configurations of inputs that matter here.
For the reverse implication the person's description must carry
the relevant information in the observer's view. -/
theorem localIff (h : Ground f) (op : Operation p t m)
    (reason : Reason o facts)
    (fromView : covers t m (view o) self o.now y j)
    (fromSelf : covers t m self facts o.now y j) :
    byNature t m self o.now y j ↔ guides facts t m y j o.now :=
  ⟨fun own => (inputsIff h op).mpr
    (transfer h op fromSelf ((criterion h op).mp own)),
   fun guided => (criterion h op).mpr
    (transfer h op fromView (understanding h op reason guided))⟩

/-- A single explanation that works at *every* reading of the
chosen facts. The account includes both the answer and its sources. -/
def uniform (facts : W → F) (t : History f W Act) (m : Mechanism f Act L D)
    (y : X) (j : L) :=
  ∃ explain : F → _, ∀ w, explain (facts w) = account t m y j w

theorem uniformIff (h : Ground f) (op : Operation p t m) (here : W) :
    uniform facts t m y j ↔
    guides facts t m y j here ∧ ∀ v, facts here ≠ facts v → guides facts t m y j v := by
  constructor
  · rintro ⟨explain,works⟩
    have all (u) : guides facts t m y j u := by
      apply (inputsIff h op).mpr
      intro v eq
      rw [← works,← works,eq]
    exact ⟨all _,fun v _ => all v⟩
  rintro ⟨localTest,elsewhere⟩
  classical
  let choose (b : F) := if yes : ∃ u, facts u = b then Classical.choose yes else here
  refine ⟨fun b => account t m y j (choose b),fun u => ?_⟩
  have matchFacts : facts (choose (facts u)) = facts u := by
    have yes : ∃ a, facts a = facts u := ⟨u,rfl⟩
    simpa only [choose,dite_eq_left yes] using Classical.choose_spec yes
  by_cases eq : facts here = facts u
  · have stable := (inputsIff h op).mp localTest
    exact (stable _ (eq.trans matchFacts.symm)).symm.trans (stable _ eq)
  exact ((inputsIff h op).mp (elsewhere _ eq) _ matchFacts.symm).symm

theorem infer (reason : Reason o facts) (law : uniform facts t m y j) :
    Reason o (account t m y j) := by
  obtain ⟨explain,works⟩ := law
  rw [← funext works]
  exact .infer (fun _ : Unit => facts) (fun read => explain (read ())) (fun _ => reason)

/-- Where the hypotheses of IV.22C hold for the whole person,
an affirmative exercise justified here persists in every case
admitted by the first foundation of the powers. This does not
require the other histories to be equally transparent to us. -/
theorem basis {q : Scope f Nat} {m : Mechanism f Act L Prop}
    {nature : X → W → N} {world : World X} {out : Output X L Prop} {members : X → Prop}
    (h : Ground f) (op : Operation p t m) (o : Observer i O) (self : W → T)
    (facts : W → F) (reason : Reason o facts)
    (law : Laws q nature world out x members)
    (back : ∀ k, returnsOn q out x k)
    (control : ∀ v, q.present x v 0 → ∀ k, effort q t m out x v k →
      SelfPreservation.controls q t m x self v k)
    (here : q.present x o.now 0) (life : RecordsLife q t m x 0 j True)
    (yes : value t m x k o.now = True)
    (fromView : covers t m (view o) self o.now x k)
    (guided : guides facts t m x k o.now) :
    ∀ C, FirstVirtue.first q x (own q t m x self) o.now C →
      C = FirstVirtue.same q x (striving q t m out x) o.now ∧
      ∀ v, C v → own q t m x self v j ∧ effort q t m out x v j ∧
        own q t m x self v k ∧ effort q t m out x v k := by
  have active := understanding h op reason guided
  have virtue := (criterion h op).mpr (transfer h op fromView active)
  have mine := (contributes h op law here (back k) yes virtue).1
  obtain ⟨unique,live⟩ := FirstVirtue.corollary h op law back self control here life
  intro C first
  have eq := (unique C).mp first
  refine ⟨eq,fun v admit => ?_⟩
  have other := (first.1.2 v admit).2 k |>.mp mine
  obtain ⟨one,two⟩ := live v (eq ▸ admit)
  exact ⟨one,two,other,(FirstVirtue.foundation h op law self (first.1.2 v admit).1 (back k)).1 other⟩

end GuidedLife

open GuidedLife

/-- IV.24 for an affirmative exercise of this mind with a route
of return. The local and the reusable readings of reason have
different requirements. IV.22 grounds the credited power in an
actual exercise of striving on the very same route. -/
theorem p24 {q : Scope f Nat} {m : Mechanism f Act L Prop}
    {nature : X → W → N} {world : World X} {out : Output X L Prop} {members : X → Prop}
    (h : Ground f) (op : Operation p t m) (o : Observer i O) (self : W → T)
    (facts : W → F) (reason : Reason o facts)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0)
    (via : route q out (i.idea o.subject) y j)
    (yes : value t m (i.idea o.subject) j o.now = True)
    (fromView : covers t m (view o) self o.now (i.idea o.subject) j)
    (fromSelf : covers t m self facts o.now (i.idea o.subject) j) :
    let x := i.idea o.subject
    (byNature t m self o.now x j ↔ guides facts t m x j o.now) ∧
    (guides facts t m x j o.now → action o t m x j ∧
      SelfPreservation.own q t m x self o.now j ∧ effort q t m out x o.now j ∧
      indefinite q nature t m out x y j o.now) ∧
    (uniform facts t m x j ↔ byNature t m self o.now x j ∧
      ∀ v, facts o.now ≠ facts v → guides facts t m x j v) := by
  intro x
  have test := localIff h op reason fromView fromSelf
  have back : returnsOn q out x j := ⟨y,via.1,via.2 _⟩
  refine ⟨test,fun guided => ?_,(uniformIff h op o.now).trans (and_congr_left' test.symm)⟩
  have mine := (contributes h op law here back yes (test.mpr guided)).1
  exact ⟨understanding h op reason guided,mine,
    (FirstVirtue.foundation h op law self here back).1 mine,onRoute h op law.returning via here⟩

end Ethica.Proofs.IV
