import Ethica.Proofs.OriginOfAction
import Ethica.Proofs.SharedKnowledge
import Ethica.Proofs.MissingPremises

namespace Ethica.Proofs.III.EncounterOrigins

open I II PartII II.IdeaParts II.BodilyDispositions II.ExternalPresence II.CommonFeatures
open II.Profiles hiding Settled clear
open OriginOfAction

variable {X A W V K J B C M F T U L D Act : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body x : X} {n : Nat}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act L D}
  {pieces : J → X} {children : J → B → X}

/-- The current sensation records the idea of the tested response
when the body actually contributes to that response. -/
def report (i : Ideas f) (r : CausalAccount f) (body e : X) (w : W) (z : X) :=
  IdeaEvents.input r w body e ∧ z = i.idea e

/-- One registered experiment for both corollaries cited by III.3.
The contact found by II.38 has to be the tested response of II.29.
The final field is a physical restriction on the gate of II.26.
Other stimuli may distinguish the situations outside this test. -/
structure Encounter (d : Trials o Nat) (n : Nat) (a : Panel r body x C M)
    (c : C) (feature : W → X → F) (T U : Type) where
  date : d.date n = o.now
  reg : d.Registered r body
  distinct : body ≠ x
  test : Test d r body n x
  known : ExternalPresence.knows d n x
  extended : i.aspect x = i.extension
  part : X → X → Prop
  common : Common f part (fun _ y => i.aspect y = i.extension) feature
  marks : ∀ e, contact d.event r d.date n body x e →
    ∃ response : CommonFeatures.Response r body x e part feature T, diagonal response.mix
  tested : ∀ e, contact d.event r d.date n body x e → a.profile (d.date n) c = e
  marked : test.gate (a.profile (d.date n) c)
  context : W → U
  change : Variation a context (d.date n) c
  gate : ∀ v, f.holds v body → a.profile (d.date n) c = a.profile v c →
    ∀ e, test.gate e → (IdeaEvents.input r (d.date n) body e ↔ IdeaEvents.input r v body e)

variable {d : Trials o Nat} {a : Panel r body x C M} {c : C} {feature : W → X → F}

/-- II.29 supplies a physical alternative. Use the very same alternative
at the gate, at the whole mind and at the untested idea. -/
theorem contrast (h : Ground f) (ev : BodyEvidence o p r body K)
    (s : Encounter d n a c feature T U) :
    Profiles.Settled (view o) (fun w => feature w body) o.now ∧
    ¬ Profiles.Settled (fun w => repeatForm i (report i r body (a.profile (d.date n) c) w) 1)
      (ideasOf i a) o.now ∧
    ∃ v k, k ≠ c ∧ view o o.now = view o v ∧ a.profile o.now c = a.profile v c ∧
      ideasOf i a o.now k ≠ ideasOf i a v k := by
  obtain ⟨⟨e,seen⟩,_,_⟩ := II.p38 d h p ev s.reg s.distinct s.test s.known s.extended
    s.common s.marks
  have hit := seen.encounter.hit
  let signal := report i r body (a.profile (d.date n) c)
  have localReport : a.localizes s.context signal (d.date n) c := by
    intro v alive _ _ fixed
    funext z
    exact propext (and_congr (s.gate v alive fixed _ s.marked) Iff.rfl)
  obtain ⟨_,_,_,data,_,loss⟩ := II.byRepeatedProfiles d h p ev s.reg hit a (s.tested e hit)
    s.change localReport (again := fun w => repeatForm i (signal w) 1)
    (fun v => sameForm i _ _ 1)
  obtain ⟨v,k,ne,_,fixed,diff,_,prior,_⟩ := data.variation
  obtain ⟨req,law,_,acts⟩ := prior
  have alive := r.sufficient body req law v acts
  rw [← s.date]
  refine ⟨seen.internal,loss,v,k,ne,s.test.localView v (s.gate v alive fixed),fixed,?_⟩
  intro eq
  apply diff
  simpa only [ideasOf,i.faithful] using congrArg i.object eq

/-- The tested exercise draws all its inputs from the common feature.
Each bodily answer can be read as a response to its setting. Neither
condition refers to an observer or to adequacy. -/
structure Reading (t : History f W Act) (m : Mechanism f Act L D) (a : Panel r body x C M)
    (c : C) (feature : W → X → F) (query : C → L) : Prop where
  inputs : ∀ z l, m.uses (z,l) (body,query c) →
    ∃ encode : F → D, ∀ w, value t m z l w = encode (feature w body)
  answers : ∀ k, ∃ decode : D → X, ∀ w, decode (value t m body (query k) w) = a.profile w k

/-- III.3 applied twice in one composite mind. The witness for the
passion is a proximate input changing across the very pair of worlds
from II.29. Neither the other setting nor its question is preselected. -/
theorem exercises {query : C → L} (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r body K) (build : Formation r body pieces)
    (sub : ∀ u, Formation r (pieces u) (children u))
    (s : Encounter d n a c feature T U) (link : Reading t m a c feature query) :
    action o t m body (query c) ∧
    ∃ v k, k ≠ c ∧ query k ≠ query c ∧ view o o.now = view o v ∧
      feature o.now body = feature v body ∧ ideasOf i a o.now k ≠ ideasOf i a v k ∧
      passion o t m body (query k) ∧ ∃ z l, m.uses (z,l) (body,query k) ∧
        accounts i body pieces (fun _ => True) z ∧ ¬ clear o t m z l ∧
        value t m z l o.now ≠ value t m z l v := by
  obtain ⟨common,_,v,k,ne,same,_,diff⟩ := contrast h ev s
  have cover := atBody i pieces m body
  have act : action o t m body (query c) := by
    apply (III.p3 h op ev build sub (cover (query c))).2.2.2.1.mpr
    intro z l use _ w eq
    obtain ⟨encode,law⟩ := link.inputs z l use
    rw [law,law]
    exact congrArg encode (common w eq)
  obtain ⟨decode,law⟩ := link.answers k
  have change : account t m body (query k) o.now ≠ account t m body (query k) v := by
    intro eq
    apply diff
    unfold ideasOf
    rw [← law,← law v]
    exact congrArg (fun b => i.idea (decode b)) (congrArg Prod.fst eq)
  obtain ⟨z,l,use,member,varies⟩ := locateChange h op (cover (query k)) change
  have unclear : ¬ clear o t m z l := fun know => varies (know v same)
  obtain ⟨_,whole,_,_,passive⟩ := III.p3 h op ev build sub (cover (query k))
  have subject := (II.p26 d h p ev s.reg s.distinct s.test).1
  have path := inMind h.cognition subject whole member
  have pass := passive.mpr ⟨z,l,use,by rw [← subject]; exact path,path,member,unclear⟩
  exact ⟨act,v,k,ne,fun eq => change (by rw [eq]; exact act v same),same,common v same,diff,pass,
    z,l,use,member,unclear,varies⟩

end Ethica.Proofs.III.EncounterOrigins
