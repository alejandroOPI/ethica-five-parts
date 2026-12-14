import Ethica.Proofs.PraisedEstimate
import Ethica.Proofs.MisplacedEsteem
import Ethica.Proofs.FeltIncapacity
import Ethica.Proofs.HatredExchange

namespace Ethica.Proofs.IV

open I II III III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HatredExchange III.SharedTransition III.ResistedBelief III.FeltIncapacity
open SelfError

variable {X A W O S B Y T : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {l n k : Nat} {x : X}

namespace Visitors

/-- A source can supply at most one endorsement. A visitor
may repeat an earlier endorsement or withdraw one. Reports
are compared with the subject's opinion, not with reality. -/
def backing (prior : T → Prop) (source : T) (opinion report : Nat) (t : T) :=
  if opinion ≤ report then prior t ∨ t = source else prior t ∧ t ≠ source

/-- The opportunity for each exercise has its own minimum
number of distinct sources. Measure the input to the thought,
before asking whether that exercise actually occurs. -/
def reads (c : Circuit d r panel) (need : X → Nat) (support : T → Prop) (n : Nat) :=
  ∀ e, panel e → (inputOn c n e ↔ Fits support (need e))

def newly (panel : X → Prop) (need : X → Nat) (fewer more : T → Prop) :=
  ∃ e, panel e ∧ ¬ Fits fewer (need e) ∧ Fits more (need e)

/-- III.26S's selection principle is used for one question
about oneself. The pleasure is measured by a new exercise
of the channel at that very question. -/
theorem pride (j : Judgment S B Nat) (s : S) (ch : Channel Y) (tests : List Nat)
    (pick : adopts j s (ch.response tests)) (ask : k ∈ tests)
    (due : j.reality s < k) (openCase : ∃ v, j.signal s = j.signal v ∧ k ≤ j.reality v) :
    j.reality s < estimate j s ∧ ¬ ClearAt j s ∧ CanDoubt j s ∧
    ch.exercise k (estimate j s) ∧ ¬ ch.exercise k (j.reality s) ∧
    ch.response tests (j.reality s) < ch.response tests (estimate j s) := by
  have yes : k ≤ estimate j s := ((lovedIff j s ch tests).mp pick k ask).mpr openCase
  have bad : wrong j s (k ≤ ·) := fun eq => Nat.not_le_of_lt due (eq.mp yes)
  obtain ⟨off,doubt⟩ := (errorOpens j s bad).2
  exact ⟨Nat.lt_of_lt_of_le due yes,off,doubt,(ch.exerciseIff _ _).mpr yes,
    mt (ch.exerciseIff _ _).mp (Nat.not_le_of_lt due),
    (ch.order _ _ _).mpr ⟨k,ask,due,yes⟩⟩

variable {need : X → Nat} {fewer more : T → Prop}

theorem crossing (first : c.Trial l) (last : c.Trial n)
    (before : Visitors.reads c need fewer l) (after : Visitors.reads c need more n)
    (keep : ∀ u, fewer u → more u) (finite : ∃ m, Capacity (body d r panel l) m) :
    (moreWays (mind d r panel l) (mind d r panel n) ↔ newly panel need fewer more) ∧
    (∀ e, panel e → (c.calls l n true e ↔ ¬ Fits fewer (need e) ∧ Fits more (need e))) ∧
    (∀ e, panel e → (c.calls n l false e ↔ ¬ Fits fewer (need e) ∧ Fits more (need e))) := by
  have a (e) (key : panel e) :=
    ((onIff c first key).symm.trans (before e key))
  have b (e) (key : panel e) :=
    ((onIff c last key).symm.trans (after e key))
  have change (e) (key : panel e) : new (body d r panel l) (body d r panel n) e ↔
      ¬ Fits fewer (need e) ∧ Fits more (need e) := by
    rw [new,a _ key,b _ key,and_comm]
  refine ⟨?_,fun e key => (c.callsIff first last key).trans (change _ key),
    fun e key => (c.callsIff last first key).trans (change _ key)⟩
  constructor
  · intro up
    obtain ⟨e,hit,off⟩ := SupportForImages.witness up
    obtain ⟨u,on,rfl⟩ := (correspondence c.ground c.need last.power e).mp hit
    exact ⟨u,on.1,(change u on.1).mp ⟨on,fun old =>
      off ((correspondence c.ground c.need first.power _).mpr ⟨u,old,rfl⟩)⟩⟩
  rintro ⟨e,key,cut⟩
  have extra := (change _ key).mpr cut
  have retained (z) (yes : body d r panel l z) : body d r panel n z := by
    obtain ⟨family,inside,distinct⟩ := (a z yes.1).mp yes
    exact (b _ yes.1).mpr ⟨family,fun j => keep _ (inside j),distinct⟩
  obtain ⟨m,bound⟩ := finite
  have next := adjoinMovement bound.1 retained extra.1 extra.2
  exact ⟨m+1,(thresholds c.ground c.need last.power _).mp next,
    fun yes => Nat.not_succ_le_self _ (bound.2 _ ((thresholds c.ground c.need first.power _).mpr yes))⟩

/-- A visitor is credited through a perceived affection that
requires the visitor. The interpretation need not imply direct
contact on this trial. -/
def visit (d : Trials o Nat) (n : Nat) (x : X) :=
  x ≠ o.subject ∧ ∃ z, d.event n o.subject z ∧ f.cause x z

theorem credit (c : Circuit d r panel) (base : Nat) (hit : Visitors.visit d n x) :
    (state d r panel base n).cause x () := by
  obtain ⟨_,z,ev,path⟩ := hit
  exact ⟨_,d.represented c.ground c.reg _ _ ev,_,rfl,ev,
    natureOfCause c.ground.cognition path,.edge path⟩

theorem echo (prior : T → Prop) (who : T) (claim praise : Nat)
    (positive : claim ≤ praise) (known : prior who) :
    backing prior who claim praise = prior := by
  funext t
  rw [backing,ite_eq_left positive]
  exact propext ⟨fun h => h.elim id (fun eq => eq.symm ▸ known),Or.inl⟩

/-- The visitor's presence may be independent of every control
called for by a lost exercise. Direct that control against the
visit only if its exercise precludes the visit in the forecast. -/
def avoids (c : Circuit d r panel) (m : c.Means) (l n : Nat)
    (present : X → Bool → Prop) :=
  ∃ op, c.wants m l n false op ∧ present op false ∧ ¬ present op true

theorem avoidsIff (m : c.Means) (first : c.Trial l) (last : c.Trial n)
    (before : Visitors.reads c need fewer l) (after : Visitors.reads c need more n)
    (present : X → Bool → Prop) :
    avoids c m n l present ↔
    ∃ e, panel e ∧ ¬ Fits fewer (need e) ∧ Fits more (need e) ∧ c.useful m e ∧
      present (m.move (c.wire e)) false ∧ ¬ present (m.move (c.wire e)) true := by
  have change (e) (key : panel e) : new (body d r panel l) (body d r panel n) e ↔
      ¬ Fits fewer (need e) ∧ Fits more (need e) := by
    rw [new,← onIff c first key,← onIff c last key,before e key,after e key,and_comm]
  constructor
  · rintro ⟨op,want,stops⟩
    obtain ⟨e,hit,use,rfl⟩ := (c.wantsIff m last first op).mp want
    have key : panel e := hit.1.1
    exact ⟨e,key,((change _ key).mp hit).1,((change _ key).mp hit).2,use,stops⟩
  rintro ⟨e,key,no,yes,use,stops⟩
  exact ⟨_,(c.wantsIff m last first _).mpr ⟨e,(change e key).mpr ⟨no,yes⟩,use,rfl⟩,stops⟩

/-- One concrete reading of sustaining the favourable judgment.
The tested question selects an occurrence of the very thought
watched on the positive occasion of III.25. -/
theorem preserve {a : X} (j : Judgment S B Nat) (s : S) (ch : Channel X)
    (tests : List Nat) (pick : adopts j s (ch.response tests)) (ask : k ∈ tests)
    (due : j.reality s < k) (openCase : ∃ v, j.signal s = j.signal v ∧ k ≤ j.reality v)
    (q : FavouredBelief.Occasion d r panel x a true) (h : Ground f)
    (reg : d.Registered r o.subject)
    (initial : mind d r panel q.base (i.idea a) ↔ ch.exercise k (j.reality s))
    (endorsed : mind d r panel q.date (i.idea a) ↔ ch.exercise k (estimate j s)) :
    q.feels ∧ q.aim := by
  obtain ⟨_,_,_,now,old,_⟩ := pride j s ch tests pick ask due openCase
  have hit : q.feels := ⟨endorsed.mpr now,mt initial.mp old⟩
  exact ⟨hit,q.personal h reg hit⟩

/-- IV.57S. Under the relative description even a correct
self-assessment can coexist with false superiority. If the
other is judged favourably, inflation must be on my side. -/
theorem relative {D : Type} (me : Judgment S B Nat) (other : Judgment S D Nat)
    (s : S) (order : me.reality s ≤ other.reality s)
    (above : estimate other s < estimate me s) :
    (me.reality s < estimate me s ∧ ¬ ClearAt me s) ∨
    (estimate other s < other.reality s ∧ ¬ ClearAt other s) := by
  by_cases inflated : me.reality s < estimate me s
  · have error : wrong me s (me.reality s < ·) :=
      fun eq => Nat.lt_irrefl _ (eq.mp inflated)
    exact .inl ⟨inflated,(errorOpens _ _ error).2.1⟩
  have below : estimate other s < other.reality s := by omega
  have error : wrong other s (· < other.reality s) :=
    fun eq => Nat.lt_irrefl _ (eq.mp below)
  exact .inr ⟨below,(errorOpens _ _ error).2.1⟩

/-- If only felt inferiority is burdensome, a peer's setbacks
produce relief at exactly the tested distances above one's own
standing. Further setbacks below equality bring no further gain. -/
theorem companions (ch : Channel Y) (tests : List Nat) (own high low : Nat) :
    ch.reverseResponse tests (high - own) < ch.reverseResponse tests (low - own) ↔
      ∃ k ∈ tests, 0 < k ∧ low < own + k ∧ own + k ≤ high := by
  rw [ch.reverseOrder]
  exact exists_congr fun k => and_congr_right fun _ => by omega

end Visitors
open Visitors

/-- IV.57. The visitor comparisons start with one stock of
backing. The two roles may be played by the same person on
different occasions. The opinion is held fixed throughout. -/
theorem visitors (j : Judgment S B Nat) (s : S) (ch : Channel Y) (tests : List Nat)
    (pick : adopts j s (ch.response tests)) (ask : k ∈ tests)
    (due : j.reality s < k) (openCase : ∃ v, j.signal s = j.signal v ∧ k ≤ j.reality v)
    (prior : T → Prop) (warm cold : T) (praise : Nat) (high : estimate j s ≤ praise)
    {a b : Nat} {x y : X} (baseline : c.Trial n) (first : c.Trial a) (second : c.Trial b)
    (one : Visitors.visit d a x) (two : Visitors.visit d b y)
    (need : X → Nat) (initial : Visitors.reads c need prior n)
    (more : Visitors.reads c need (backing prior warm (estimate j s) praise) a)
    (less : Visitors.reads c need (backing prior cold (estimate j s) (j.reality s)) b)
    (small : ∃ m, Capacity (body d r panel n) m)
    (least : ∃ m, Capacity (body d r panel b) m) :
    j.reality s < estimate j s ∧ ¬ ClearAt j s ∧ CanDoubt j s ∧
    ch.response tests (j.reality s) < ch.response tests (estimate j s) ∧
    ((state d r panel n a).love x () ↔ ∃ e, panel e ∧ c.calls n a true e) ∧
    ((state d r panel n b).hate y () ↔ ∃ e, panel e ∧ c.calls n b false e) ∧
    ((state d r panel n a).love x () ↔ newly panel need prior (fun t => prior t ∨ t = warm)) ∧
    ((state d r panel n b).hate y () ↔ newly panel need (fun t => prior t ∧ t ≠ cold) prior) := by
  obtain ⟨inflated,no,doubt,_,_,joy⟩ := Visitors.pride j s ch tests pick ask due openCase
  have add : backing prior warm (estimate j s) praise = (fun t => prior t ∨ t = warm) := by
    funext; rw [backing,ite_eq_left high]
  have sub : backing prior cold (estimate j s) (j.reality s) = (fun t => prior t ∧ t ≠ cold) := by
    funext; rw [backing,ite_eq_right (Nat.not_le_of_lt inflated)]
  rw [add] at more
  rw [sub] at less
  obtain ⟨rise,calls,_⟩ := crossing baseline first initial more (fun _ => Or.inl) small
  obtain ⟨fall,_,lost⟩ := crossing second baseline less initial (fun _ => And.left) least
  have loves := (and_iff_left (credit c n one)).trans rise
  have hates := (and_iff_left (credit c n two)).trans fall
  exact ⟨inflated,no,doubt,joy,loves.trans (exists_congr fun e =>
    and_congr_right fun key => (calls e key).symm),hates.trans (exists_congr fun e =>
    and_congr_right fun key => (lost e key).symm),loves,hates⟩

end Ethica.Proofs.IV
