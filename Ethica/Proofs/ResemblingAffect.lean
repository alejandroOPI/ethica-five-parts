import Ethica.Proofs.AccidentalAffect
import Ethica.Proofs.Attribution

namespace Ethica.Proofs.III

open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect

variable {X A W O K F : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  (d : Trials o Nat) {r : CausalAccount f} {panel : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {t n base bare solo : Nat} {archive : Archive X K} {a : Topic X} {x y e z : X}

namespace ResemblingAffect

/-- Features of an affection as read from its idea. A feature
can leave several marks. Other features of that same idea can
play no role in recognizing this cue. -/
structure Reading (X F K : Type) where
  notices : X → F → Prop
  encodes : X → F → K → Prop

variable {q : Reading X F K}

/-- Calibrate the marks of a given carrier. The same reading
is applied to the two impressions being compared. -/
def calibrated (i : Ideas f) (q : Reading X F K) (marks : X → X → K → Prop)
    (x z : X) :=
  ∀ k, marks x z k ↔ ∃ g, q.notices (i.idea z) g ∧ q.encodes x g k

def used (i : Ideas f) (q : Reading X F K) (x z : X) (g : F) :=
  q.notices (i.idea z) g ∧ ∃ k, q.encodes x g k

/-- When marks identify the features which produced them, the
precise price of copying the old cue on one carrier is recurrence
of every noticed feature used for that cue. The new thing may
have other features, including other noticed features. -/
theorem copyIff (store : Memory d r archive marks t n) (met : archive.met t x)
    (first : contact d.event r d.date t o.subject x z)
    (old : calibrated i q marks x z) (fresh : calibrated i q marks x e)
    (distinct : ∀ g j k, q.encodes x g k → q.encodes x j k → g = j) :
    (∀ k, archive.code x k → marks x e k) ↔
      ∀ g, used i q x z g → q.notices (i.idea e) g := by
  have code := store.code x met z first
  constructor
  · rintro copy g ⟨seen,k,tag⟩
    obtain ⟨j,now,alias⟩ := (fresh k).mp (copy k ((code k).mp ((old k).mpr ⟨g,seen,tag⟩)))
    exact (distinct j g k alias tag) ▸ now
  · intro recur k key
    obtain ⟨g,seen,tag⟩ := (old k).mp ((code k).mpr key)
    exact (fresh k).mpr ⟨g,recur g ⟨seen,k,tag⟩,tag⟩

/-- If only one feature of the first impression feeds this cue,
noticing that feature again suffices. Injectivity is unnecessary.
That very feature must have been noticed on the first encounter. -/
theorem oneFeature {g : F} (store : Memory d r archive marks t n)
    (met : archive.met t x) (first : contact d.event r d.date t o.subject x z)
    (old : calibrated i q marks x z) (fresh : calibrated i q marks x e)
    (only : ∀ j, used i q x z j → j = g) (noticed : q.notices (i.idea e) g) :
    used i q x z g ∧ ∀ k, archive.code x k → marks x e k := by
  have test (k) (key : archive.code x k) : used i q x z g ∧ q.encodes x g k := by
    obtain ⟨j,seen,tag⟩ := (old k).mp ((store.code x met z first k).mpr key)
    have eq := only j ⟨seen,k,tag⟩
    subst j
    exact ⟨⟨seen,k,tag⟩,tag⟩
  obtain ⟨k,key⟩ := archive.nonempty x
  exact ⟨(test k key).1,fun j code => (fresh j).mpr ⟨g,noticed,(test j code).2⟩⟩

/-- A reading of III.15C and III.13S. An external cause is
credited when the subject perceives an affection of their body
produced in contact with something absent from the comparison,
and this affection in turn contributes to another bodily event.
The filter expresses any additional demands on causal attribution.
Joy and sadness here measure the gain or loss of one thought. -/
def context (r : CausalAccount f) (panel : X → Prop) (base n : Nat) (effect : X)
    (accept : X → Prop) : V.Context Unit X X where
  joy _ := new (thinking (atTime d base) r panel) (thinking (atTime d n) r panel) (i.idea effect)
  sadness _ := new (thinking (atTime d n) r panel) (thinking (atTime d base) r panel) (i.idea effect)
  withIdea _ := (d.during n).sees
  presents p y := ∃ u, p = i.idea u ∧ contact d.event r d.date n o.subject y u ∧
    ¬ f.holds (d.date base) y ∧
    (∃ z, d.event n o.subject z ∧ input r (d.date n) u z ∧ Path f.cause y z) ∧ accept y

/-- No inference from the fact of the feeling alone to attribution.
The contact also supplies an immediate II.17 presentation of y. -/
theorem attachmentIff (h : Ground f) (reg : d.Registered r o.subject)
    (off : ¬ f.holds (d.date base) y)
    (result : Incidental d r panel marks excludes base bare solo t n y e a) :
    presents d o.subject Eq (fun _ _ => False) n e n y ∧
    ∀ accept, (context d r panel base n a.effect accept).attachment y a.helps () ↔ accept y := by
  have felt (accept) : (context d r panel base n a.effect accept).feeling a.helps () := by
    have change := result.change.2.2
    cases dir : a.helps <;> rw [dir] at change <;> exact change
  refine ⟨(II.p17 d h reg result.cause (.inr rfl) ⟨e,rfl⟩ (Nat.le_refl n)
    (by rintro ⟨_,_,bad⟩; exact bad)).mpr (fun _ key => ⟨e,result.cause.1,key⟩),?_⟩
  intro accept
  rw [V.Context.attachmentIff,and_iff_right (felt accept)]
  exact ⟨fun ⟨_,_,_,_,_,_,_,allowed⟩ => allowed,fun yes =>
    ⟨_,d.represented h reg n e result.cause.1,e,rfl,result.cause,off,result.path,yes⟩⟩

/-- The incidental cause qualifies on the contrast reading.
If only immediate inputs count, the same feeling and presentation
fail to give attachment to this object. -/
theorem incidentalAttachment (h : Ground f) (reg : d.Registered r o.subject)
    (off : ¬ f.holds (d.date base) y)
    (result : Incidental d r panel marks excludes base bare solo t n y e a) :
    (context d r panel base n a.effect (fun _ => True)).attachment y a.helps () ∧
    ¬ (context d r panel base n a.effect (fun v => input r (d.date n) v a.effect)).attachment
      y a.helps () := by
  have iff := (attachmentIff d h reg off result).2
  exact ⟨(iff _).mpr trivial,fun yes => result.indirect ((iff _).mp yes)⟩

end ResemblingAffect
open ResemblingAffect

/-- III.16. The idea of a new impression displays a feature
which supplied the old cue. The corresponding exercise in
isolation leaves both tested powers unchanged. III.15 supplies
the learned effect, with attribution as in III.15C above. -/
theorem p16 {q : Reading X F K} {g : F}
    (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (left : archive.met t x)
    (right : archive.met t a.source) (link : coupled d o.subject archive marks n x)
    (react : Responsive d (atTime d base) r panel archive marks excludes t n a)
    (old : Felt d (atTime d base) r panel marks excludes t t a)
    (test : Controls d r panel base bare solo n y e)
    (first : contact d.event r d.date t o.subject x z)
    (read : calibrated i q marks x z) (fresh : calibrated i q marks x e)
    (only : ∀ j, used i q x z j → j = g) (noticed : q.notices (i.idea e) g)
    (clear : ¬ veto d o.subject excludes n x)
    (via : relay d r archive marks n e a.source)
    (away : ¬ f.holds (d.date n) a.source) :
    (d.during t).sees (i.idea z) ∧ used i q x z g ∧
    (d.during n).sees (i.idea e) ∧ (d.during solo).sees (i.idea e) ∧
    bodily (atTime d bare) r panel = bodily (atTime d solo) r panel ∧
    Image d r marks excludes t n x ∧ y ≠ a.source ∧
    Incidental d r panel marks excludes base bare solo t n y e a ∧
    (context d r panel base n a.effect (fun _ => True)).attachment y a.helps () ∧
    ¬ (context d r panel base n a.effect (fun v => input r (d.date n) v a.effect)).attachment
      y a.helps () := by
  obtain ⟨oldFeature,copy⟩ := oneFeature d store left first read fresh only noticed
  obtain ⟨cue,different,result⟩ :=
    III.p15 d h reg store left right link react old test copy clear via away
  exact ⟨d.represented h reg t z first.1,oldFeature,d.represented h reg n e test.now.1,
    d.represented h reg solo e test.alone.1,
    (unchanged d h react.need test.untrained test.single test.neutral).1,cue,different,
    result,incidentalAttachment d h reg test.off result⟩

end Ethica.Proofs.III
