import Ethica.Proofs.EncounterOrigins
import Ethica.Proofs.EffortOrigins

namespace Ethica.Proofs.III.EncounterOrigins

open I II PartII II.IdeaParts II.Profiles OriginOfAction EffortOrigins

variable {X A W V K J B C M F T U L D Act : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {body x : X} {n : Nat}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act L D}
  {pieces : J → X} {children : J → B → X}
  {d : Trials o Nat} {a : Panel r body x C M} {c : C} {feature : W → X → F}

/-- The answers to corresponding questions distinguish the same
histories. This says nothing about the inputs used in either order. -/
def corresponding (i : Ideas f) (t : History f W Act) (m : Mechanism f Act L D)
    (body : X) (query : C → L) :=
  ∀ k w v, value t m (i.idea body) (query k) w = value t m (i.idea body) (query k) v ↔
    value t m body (query k) w = value t m body (query k) v

/-- What transfers to a formal exercise of the idea of the body?
A change in an answer suffices for passion. At the tested setting
the known answer must also reveal the sources used by thought. -/
theorem formalExercise {query : C → L} (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r body K) (build : Formation r body pieces)
    (sub : ∀ u, Formation r (pieces u) (children u))
    (s : Encounter d n a c feature T U) (link : Reading t m a c feature query)
    (matchAnswers : corresponding i t m body query) :
    action o t m body (query c) ∧
    OriginOfAction.clear o t m (i.idea body) (query c) ∧
    (action o t m (i.idea body) (query c) ↔ reveals o t m (i.idea body) (query c)) ∧
    ∃ k, k ≠ c ∧ query k ≠ query c ∧ passion o t m body (query k) ∧
      passion o t m (i.idea body) (query k) := by
  obtain ⟨act,v,k,ne,other,same,_,diff,pass,_⟩ := exercises h op ev build sub s link
  have known : OriginOfAction.clear o t m (i.idea body) (query c) :=
    fun w eq => (matchAnswers c _ _).mpr (congrArg Prod.fst (act w eq))
  have test := (origins h op o (i.idea body) (query c)).1
  refine ⟨act,known,⟨fun yes w eq _ z j used => test.mp yes z j used w eq,
    fun read => test.mpr fun z j used w eq => read w eq (known w eq) z j used⟩,
    k,ne,other,pass,v,same,?_⟩
  intro fixed
  have equal := (matchAnswers k _ _).mp (congrArg Prod.fst fixed)
  obtain ⟨decode,law⟩ := link.answers k
  apply diff
  unfold ideasOf
  rw [← law,← law v,equal]

end Ethica.Proofs.III.EncounterOrigins
