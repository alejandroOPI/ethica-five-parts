import Ethica.Proofs.ResemblingAffect
import Ethica.Proofs.TemporalRecall
import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.III

open I II PartII IdeaEvents Coactivation Imagery BodilyDispositions TemporalRecall
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect

variable {X A W V K S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {panel : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop} {x : X}
  {t n : Nat} {archive : Archive X K} {a : Topic X} {before : Trials o S}

namespace DatedAffect

/-- II.44S. The observer can read the present phase from the current
view. The pictured phase has its own cue. Neither phase is inferred
from the index of a trial or the date of the original encounter. -/
structure Clock (X V : Type) where
  read : V → Phase
  sun : Phase → X
  different : Function.Injective sun

def date (clock : Clock X V) (n : Nat) (slot : Phase) :=
  tense (clock.read (o.view (i.idea o.subject) (d.date n))) slot

/-- Presenting an object as past or future means joining its
current image to that of a time. In particular the dated image
still requires a positive presentation in the sense of II.17. -/
def Pictured (r : CausalAccount f) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (c : Clock X V) (t n : Nat)
    (slot : Phase) (when : Ordering) (x : X) :=
  date d c n slot = when ∧ Image d r marks excludes t n (c.sun slot) ∧
    Image d r marks excludes t n x

variable {c : Clock X V} {slot : Phase}

/-- This form accepts the mark of time itself or the output of the
cycle of II.44S (Day.all). Each of the two images is separately
subject to exclusion. -/
structure Occasion (r : CausalAccount f) (archive : Archive X K)
    (marks : X → X → K → Prop) (excludes : X → X → Prop)
    (c : Clock X V) (t n : Nat) (slot : Phase) (x : X) : Prop where
  memory : Memory d r archive marks t n
  light : archive.met t (c.sun slot)
  met : archive.met t x
  distinct : c.sun slot ≠ x
  lit : TemporalRecall.lit d o.subject archive marks n (c.sun slot)
  link : coupled d o.subject archive marks n (c.sun slot)
  clear : ¬ veto d o.subject excludes n (c.sun slot)
  free : ¬ veto d o.subject excludes n x

theorem picture (h : Ground f) (reg : d.Registered r o.subject)
    (atDate : Occasion d r archive marks excludes c t n slot x) :
    Pictured d r marks excludes c t n slot (date d c n slot) x := by
  obtain ⟨e,hit⟩ := atDate.memory.met _ atDate.light
  obtain ⟨k,key⟩ := archive.nonempty (c.sun slot)
  have code := atDate.memory.code _ atDate.light e hit
  have cue : Image d r marks excludes t n (c.sun slot) :=
    ⟨e,hit,(II.p17 d h reg hit (.inr rfl) ⟨k,(code k).mpr key⟩
      (Nat.le_of_lt atDate.memory.past) atDate.clear).mpr
        (fun j mark => atDate.lit j ((code j).mp mark))⟩
  exact ⟨rfl,cue,companion d h reg atDate.memory atDate.light atDate.met
    atDate.link atDate.free cue⟩

/-- III.16's feature test also supplies a clock cue when the original
clock is absent. The new appearance can contain unrelated features. -/
theorem lightByFeature {F : Type} {q : ResemblingAffect.Reading X F K}
    {e y z : X} {g : F}
    (store : Memory d r archive marks t n) (met : archive.met t (c.sun slot))
    (first : contact d.event r d.date t o.subject (c.sun slot) z)
    (old : ResemblingAffect.calibrated i q marks (c.sun slot) z)
    (event : contact d.event r d.date n o.subject y e)
    (fresh : ResemblingAffect.calibrated i q marks (c.sun slot) e)
    (only : ∀ j, ResemblingAffect.used i q (c.sun slot) z j → j = g)
    (noticed : q.notices (i.idea e) g) :
    lit d o.subject archive marks n (c.sun slot) := by
  have copy := (ResemblingAffect.oneFeature d store met first old fresh only noticed).2
  exact fun k key => ⟨e,event.1,copy k key⟩

/-- Project to the bodily marks of the object alone. We require
an actual contribution from the body, and no particular token or
event of the solar cue survives this projection merely as such. -/
def constitution (r : CausalAccount f) (archive : Archive X K) (marks : X → X → K → Prop)
    (x : X) (n : Nat) (k : K) :=
  archive.code x k ∧ ∃ z, ImaginedAffection.Actual d r o.subject n z ∧ marks x z k

theorem sameMarks (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (met : archive.met t x)
    (current : Image d r marks excludes t n x) :
    constitution d r archive marks x t = constitution d r archive marks x n := by
  obtain ⟨z,hit⟩ := store.met x met
  funext k
  apply propext
  exact ⟨fun old => ⟨old.1,RecalledAffect.carrier d h reg store met current old.1⟩,
    fun now => ⟨now.1,z,ImaginedAffection.actual d h reg hit.1,
      (store.code x met z hit k).mpr now.1⟩⟩

/-- An explicit reading of "in se sola considerata". The effective
inputs to the selected responses can read the object's marks but
cannot vary independently at that profile. No mental effect, feeling
or date label occurs in this condition. -/
def isolated (r : CausalAccount f) (panel : X → Prop)
    (archive : Archive X K) (marks : X → X → K → Prop) (x : X) (t : Nat) :=
  ∀ e, panel e → ∀ req, r.rule e req → ∀ u, req u →
    Profiles.Settled (constitution d r archive marks x)
      (fun j => r.exerts (d.date j) u e) t

/-- A change of the contributing token need not matter. It is
enough to preserve the availability of at least one complete route
to each achievable effect, in both directions. -/
def available (r : CausalAccount f) (j : Nat) (e : X) :=
  ∃ req, r.rule e req ∧ ∀ u, req u → r.exerts (d.date j) u e

theorem samePowersIff (h : Ground f) (need : requiresBody r o.subject panel)
    (first : TrialsOfPower (atTime d t) r panel)
    (second : TrialsOfPower (atTime d n) r panel) :
    thinking (atTime d t) r panel = thinking (atTime d n) r panel ↔
    ∀ e, panel e → (available d r t e ↔ available d r n e) := by
  have test {j : Nat} (works : TrialsOfPower (atTime d j) r panel) (e : X) (check : panel e) :
      thinking (atTime d j) r panel (i.idea e) ↔ available d r j e := by
    rw [correspondence h need works]
    constructor
    · rintro ⟨u,⟨_,_,req,law,_,action⟩,eq⟩
      have same : u = e := by simpa only [i.faithful] using congrArg i.object eq
      subst u
      exact ⟨req,law,action⟩
    · rintro ⟨req,law,action⟩
      exact ⟨e,⟨check,(),req,law,need _ check _ law,action⟩,rfl⟩
  constructor
  · intro eq e check
    rw [← test first e check,← test second e check,eq]
  intro routes
  funext z
  apply propext
  by_cases check : ∃ e, panel e ∧ i.idea e = z
  · obtain ⟨e,yes,rfl⟩ := check
    exact (test first e yes).trans ((routes e yes).trans (test second e yes).symm)
  exact ⟨fun got => (check got.1).elim,fun got => (check got.1).elim⟩

/-- A weaker exact test for a single remembered affect. Different
inputs or different sufficient rules may supply the same result. -/
theorem recursIff (h : Ground f) (reg : d.Registered r o.subject)
    (atDate : Occasion d r archive marks excludes c t n slot a.source)
    (need : requiresBody r o.subject panel) (base : TrialsOfPower before r panel)
    (probe : TrialsOfPower (atTime d n) r panel)
    (old : Felt d before r panel marks excludes t t a) :
    Felt d before r panel marks excludes t n a ↔
    (a.helps = true ↔ ∃ req, r.rule a.effect req ∧
      ∀ u, req u → r.exerts (d.date n) u a.effect) :=
  returnIff d h need base probe old (picture d h reg atDate).2.2

end DatedAffect
open DatedAffect

/-- III.18. The same object is presented together with the mark
of another time. Its own marks suffice to fix the tested bodily
inputs. III.15's comparison and III.11 then preserve the complete
repertoires on this panel and thus the change from a fixed baseline. -/
theorem p18 {c : Clock X V} {slot : Phase}
    (h : Ground f) (reg : d.Registered r o.subject)
    (atDate : Occasion d r archive marks excludes c t n slot a.source)
    (need : requiresBody r o.subject panel)
    (thenTest : TrialsOfPower (atTime d t) r panel)
    (nowTest : TrialsOfPower (atTime d n) r panel)
    (old : Felt d before r panel marks excludes t t a)
    (alone : isolated d r panel archive marks a.source t) :
    Pictured d r marks excludes c t n slot (date d c n slot) a.source ∧
    constitution d r archive marks a.source t = constitution d r archive marks a.source n ∧
    bodily (atTime d t) r panel = bodily (atTime d n) r panel ∧
    thinking (atTime d t) r panel = thinking (atTime d n) r panel ∧
    Felt d before r panel marks excludes t n a := by
  have shown := picture d h reg atDate
  have same := sameMarks d h reg atDate.memory atDate.met shown.2.2
  have inputs : fixed d r panel t n :=
    fun e test req rule u part => Iff.of_eq (alone e test req rule u part n same)
  obtain ⟨body,mind⟩ := unchanged d h need thenTest nowTest inputs
  exact ⟨shown,same,body,mind,shown.2.2,body ▸ old.2.1,mind ▸ old.2.2⟩

end Ethica.Proofs.III
