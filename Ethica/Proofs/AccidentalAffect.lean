import Ethica.Proofs.RecalledAffect

namespace Ethica.Proofs.III

open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect

variable {X A W V K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {panel : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {t n base bare solo : Nat} {archive : Archive X K} {a : Topic X} {x y e : X}

namespace AccidentalAffect

/-- Compare the possible contributions to the tested results. Untested
events such as a fresh contact with the cue may differ freely. -/
def fixed (r : CausalAccount f) (panel : X → Prop) (u v : Nat) :=
  ∀ z, panel z → ∀ req, r.rule z req → ∀ p, req p →
    (r.exerts (d.date u) p z ↔ r.exerts (d.date v) p z)

theorem unchanged (h : Ground f) (need : requiresBody r o.subject panel)
    {u v : Nat} (first : TrialsOfPower (atTime d u) r panel)
    (second : TrialsOfPower (atTime d v) r panel) (same : fixed d r panel u v) :
    bodily (atTime d u) r panel = bodily (atTime d v) r panel ∧
    thinking (atTime d u) r panel = thinking (atTime d v) r panel := by
  have eq : bodily (atTime d u) r panel = bodily (atTime d v) r panel := by
    funext z
    apply propext
    constructor
    · rintro ⟨test,_,req,law,own,acts⟩
      exact ⟨test,(),req,law,own,fun p hp => (same _ test _ law p hp).mp (acts p hp)⟩
    · rintro ⟨test,_,req,law,own,acts⟩
      exact ⟨test,(),req,law,own,fun p hp => (same _ test _ law p hp).mpr (acts p hp)⟩
  refine ⟨eq,?_⟩
  funext z
  apply propext
  rw [correspondence h need first,correspondence h need second,eq]

/-- The ordinary producer y of affection e can be the original
cue x or another thing with its marks. Use a reference without y
after learning, and two controls before learning, without and with
the same contact. The dates index trials, not a single chronology. -/
structure Controls (r : CausalAccount f) (panel : X → Prop)
    (base bare solo n : Nat) (y e : X) : Prop where
  off : ¬ f.holds (d.date base) y
  absent : ¬ f.holds (d.date bare) y
  alone : contact d.event r d.date solo o.subject y e
  now : contact d.event r d.date n o.subject y e
  untrained : TrialsOfPower (atTime d bare) r panel
  single : TrialsOfPower (atTime d solo) r panel
  compare : fixed d r panel base bare
  neutral : fixed d r panel bare solo
  indirect : ∀ z, panel z → ∀ req, r.rule z req → ¬ req y

/-- At least one diagnostic mark of the companion can currently
be produced only through an exercise by the cue's affection.
This local restriction is silent about which marks recur. -/
def relay (r : CausalAccount f) (archive : Archive X K) (marks : X → X → K → Prop)
    (n : Nat) (e x : X) :=
  ∃ k, archive.code x k ∧ ∀ z, d.event n o.subject z → marks x z k →
    ∀ req, r.rule z req → req o.subject → (∀ p, req p → r.exerts (d.date n) p z) → req e

/-- The measured change disappears both without this cue and
without the acquired link. Its ordinary exercise produces an
affection on the route to a mark, not the tested result directly. -/
structure Incidental (r : CausalAccount f) (panel : X → Prop) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (base bare solo t n : Nat) (y e : X) (a : Topic X) : Prop where
  cause : contact d.event r d.date n o.subject y e
  indirect : ¬ input r (d.date n) y a.effect
  path : ∃ z, d.event n o.subject z ∧ input r (d.date n) e z ∧ Path f.cause y z
  unaffected : thinking (atTime d bare) r panel = thinking (atTime d solo) r panel
  reference : thinking (atTime d base) r panel = thinking (atTime d bare) r panel
  change : Felt d (atTime d base) r panel marks excludes t n a
  trained : shift a.helps (thinking (atTime d solo) r panel)
    (thinking (atTime d n) r panel) (i.idea a.effect)
  producer : Source d (atTime d base) r n a
  controls : Controls d r panel base bare solo n y e
  absent : ¬ f.holds (d.date n) a.source

/-- A fresh contact can reinstate an earlier cue. Only its old
marks are required, so the new impression may contain more. -/
theorem byContact (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (met : archive.met t x)
    (hit : contact d.event r d.date n o.subject y e)
    (copy : ∀ k, archive.code x k → marks x e k)
    (free : ¬ veto d o.subject excludes n x) :
    Image d r marks excludes t n x := by
  obtain ⟨z,old⟩ := store.met x met
  obtain ⟨k,key⟩ := archive.nonempty x
  have law := store.code x met z old
  exact ⟨z,old,(II.p17 d h reg old (.inr rfl) ⟨k,(law k).mpr key⟩
    (Nat.le_of_lt store.past) free).mpr fun j ink => ⟨e,hit.1,copy j ((law j).mp ink)⟩⟩

/-- The local reading measures a particular assistance or restraint.
III.11S can also be read as a net transition. A finite maximum on
the smaller side and no losses in the opposite direction suffice. -/
def side (up : Bool) (before after : X → Prop) := if up then before else after

theorem netChange
    (inc : Incidental d r panel marks excludes base bare solo t n y e a)
    {k : Nat}
    (bounded : Capacity (side a.helps (thinking (atTime d base) r panel)
      (thinking (atTime d n) r panel)) k)
    (noOffset : ∀ z, side a.helps (thinking (atTime d base) r panel)
      (thinking (atTime d n) r panel) z →
        side a.helps (thinking (atTime d n) r panel) (thinking (atTime d base) r panel) z) :
    moreWays (side a.helps (thinking (atTime d base) r panel) (thinking (atTime d n) r panel))
      (side a.helps (thinking (atTime d n) r panel) (thinking (atTime d base) r panel)) := by
  have change : new (side a.helps (thinking (atTime d base) r panel) (thinking (atTime d n) r panel))
      (side a.helps (thinking (atTime d n) r panel) (thinking (atTime d base) r panel))
      (i.idea a.effect) := by
    have gained := inc.change.2.2
    cases flag : a.helps <;> rw [flag] at gained <;> exact gained
  exact ⟨k+1,adjoinMovement bounded.1 noOffset change.1 change.2,
    fun fit => Nat.not_succ_le_self _ (bounded.2 _ fit)⟩

theorem oneQuestion
    (inc : Incidental d r panel marks excludes base bare solo t n y e a)
    (only : ∀ z, panel z → z = a.effect) :
    moreWays (side a.helps (thinking (atTime d base) r panel) (thinking (atTime d n) r panel))
      (side a.helps (thinking (atTime d n) r panel) (thinking (atTime d base) r panel)) := by
  have none : ∀ z, ¬ side a.helps (thinking (atTime d base) r panel)
      (thinking (atTime d n) r panel) z := by
    have gained := inc.change.2.2
    cases flag : a.helps <;> rw [flag] at gained
    all_goals
      rintro _ ⟨⟨z,check,rfl⟩,acts⟩
      exact gained.2 ((only _ check) ▸ (show thinking _ _ _ (i.idea z) from ⟨⟨z,check,rfl⟩,acts⟩))
  refine netChange d inc (k := 0) ⟨⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩,?_⟩
    (fun z hit => (none z hit).elim)
  rintro k ⟨f,ok,_⟩
  exact Nat.le_of_not_lt fun pos => none _ (ok ⟨0,pos⟩)

/-- "Anything" here ranges over possible external cues with an
available comparison. A thing present in every trial cannot
meet that demand in this trial family. -/
theorem noRemoval (always : ∀ j, f.holds (d.date j) y) :
    ¬ Incidental d r panel marks excludes base bare solo t n y e a :=
  fun inc => inc.controls.off (always base)

end AccidentalAffect
open AccidentalAffect

/-- III.15. A cue need not itself be an affect in the strict
sense of III.D3. Use the image direction of the proof of III.14.
The topic can be an assistance or a restraint. -/
theorem p15 (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (left : archive.met t x)
    (right : archive.met t a.source) (link : coupled d o.subject archive marks n x)
    (react : Responsive d (atTime d base) r panel archive marks excludes t n a)
    (old : Felt d (atTime d base) r panel marks excludes t t a)
    (test : Controls d r panel base bare solo n y e)
    (copy : ∀ k, archive.code x k → marks x e k)
    (clear : ¬ veto d o.subject excludes n x)
    (via : relay d r archive marks n e a.source)
    (away : ¬ f.holds (d.date n) a.source) :
    Image d r marks excludes t n x ∧ y ≠ a.source ∧
    Incidental d r panel marks excludes base bare solo t n y e a := by
  have cue := byContact d h reg store left test.now copy clear
  obtain ⟨feeling,producer⟩ := fromImage d h reg store left right link react.free
    react.need react.base react.probe react.route react.same old cue
  obtain ⟨k,key,path⟩ := via
  obtain ⟨z,actual,ink⟩ := RecalledAffect.carrier d h reg store right feeling.1 key
  obtain ⟨req,law,own,active⟩ := actual.input
  have used := path z actual.event ink req law own active
  have alone := (unchanged d h react.need test.untrained test.single test.neutral).2
  have baseEq := (unchanged d h react.need react.base test.untrained test.compare).2
  have tested : panel a.effect := by
    have change := feeling.2.1
    unfold shift at change
    split at change <;> exact change.1.1
  have hit := test.now
  obtain ⟨_,_,partners,rule,_,supplies,works⟩ := hit
  refine ⟨cue,fun eq => away (eq ▸ r.present _ _ _ (works _ supplies)),test.now,?_,
    ⟨z,actual.event,⟨req,law,used,active⟩,.step (r.produces _ _ rule _ supplies)
      (.edge (r.produces _ _ law _ used))⟩,alone,baseEq,feeling,?_,producer,test,away⟩
  · rintro ⟨ps,law,member,_⟩
    exact test.indirect _ tested ps law member
  · rw [← alone,← baseEq]
    exact feeling.2.2

end Ethica.Proofs.III
