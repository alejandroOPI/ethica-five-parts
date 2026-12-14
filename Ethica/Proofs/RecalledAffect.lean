import Ethica.Proofs.AssociatedImages
import Ethica.Proofs.HinderingImage

namespace Ethica.Proofs.III

open I II PartII Coactivation Imagery BodilyDispositions PowerVariation HelpfulImage

variable {X A W V K S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {before : Trials o S} {panel : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {t n : Nat} {archive : Archive X K}

namespace RecalledAffect

/-- Identify an affect by the represented object, a particular
ability and the direction of the change. The two affects may
involve different abilities and different directions. -/
structure Topic (X : Type) where
  source : X
  effect : X
  helps : Bool

def shift (up : Bool) (old current : X → Prop) :=
  if up then new old current else new current old

/-- A single original encounter may leave more than one trace.
Use the very same source when tracing the present affection. -/
def Image (r : CausalAccount f) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (t n : Nat) (x : X) :=
  ∃ e, contact d.event r d.date t o.subject x e ∧
    presents d o.subject (marks x) excludes t e n x

/-- III.D3, on the reading of assistance and restraint in III.11.
Remembering an object is only one clause. The ability in question
and the corresponding thought are tested against a fixed comparison. -/
def Felt (before : Trials o S) (r : CausalAccount f) (panel : X → Prop)
    (marks : X → X → K → Prop) (excludes : X → X → Prop) (t n : Nat) (a : Topic X) :=
  Image d r marks excludes t n a.source ∧
  shift a.helps (bodily before r panel) (bodily (atTime d n) r panel) a.effect ∧
  shift a.helps (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a.effect)

/-- The archive can be read from either end. The source has
the same code on all its registered contacts at this encounter.
No contact with that source is required at the later date. -/
structure Memory (r : CausalAccount f) (archive : Archive X K)
    (marks : X → X → K → Prop) (t n : Nat) : Prop where
  past : t < n
  met : ∀ x, archive.met t x → ∃ e, contact d.event r d.date t o.subject x e
  code : ∀ x, archive.met t x → ∀ e, contact d.event r d.date t o.subject x e →
    ∀ k, marks x e k ↔ archive.code x k
  cut : ∀ k, archive.pattern t k → archive.depth k ≤ archive.impacts t k
  keep : ∀ k, archive.pattern t k → ∀ u, t < u → u ≤ n → ¬ archive.erased t u k

variable {cue x : X} {a b : Topic X}

theorem companion (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (left : archive.met t cue)
    (right : archive.met t x) (link : coupled d o.subject archive marks n cue)
    (clear : ¬ veto d o.subject excludes n x) (trigger : Image d r marks excludes t n cue) :
    Image d r marks excludes t n x := by
  obtain ⟨e,hit,image⟩ := trigger
  have log : recorded d r o.subject archive marks t := by
    intro y seen
    obtain ⟨z,event⟩ := store.met y seen
    exact ⟨z,event,store.code y seen z event⟩
  exact II.p18 d h reg archive store.past left log (store.code cue left e hit)
    store.cut store.keep link image x right clear

/-- The physical carriers of one diagnostic mark. We extract an
actual current affection and its perception without assuming the
old affection token, the original object or its action still exists. -/
theorem carrier (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (met : archive.met t x)
    (image : Image d r marks excludes t n x) {k : K} (key : archive.code x k) :
    ∃ z, ImaginedAffection.Actual d r o.subject n z ∧ marks x z k := by
  obtain ⟨e,hit,showing⟩ := image
  obtain ⟨z,on,_,mark⟩ := showing.2.2.2.2.2.2.2.1 k ((store.code _ met e hit k).mpr key)
  exact ⟨z,ImaginedAffection.actual d h reg on,mark⟩

/-- A positive route replaces the old carrier inside an exercised
rule, keeping its partners. A negative route makes the activity
of the carrier too expensive to combine with at least one premise
of every rule. Both concern just one bodily ability. -/
def Route (r : CausalAccount f) (marks : X → X → K → Prop) (archive : Archive X K)
    (t n : Nat) (a : Topic X) :=
  ∃ k, archive.code a.source k ∧
    if a.helps then
      ∃ e, contact d.event r d.date t o.subject a.source e ∧ apart r (d.date t) (d.date n) e a.effect ∧
        ∀ z, d.event n o.subject z → marks a.source z k →
          accepts r (· = a.effect) e z ∧
          (r.exerts (d.date t) e a.effect → r.exerts (d.date n) z a.effect)
    else
      ∃ cost : HinderingImage.Resource r o.subject a.effect,
        ∀ z, d.event n o.subject z → marks a.source z k →
          ∀ req, r.rule a.effect req → ∃ y, req y ∧
            cost.limit (d.date n) < cost.load z + cost.cost y

theorem bodilyReturn (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (met : archive.met t a.source)
    (need : requiresBody r o.subject panel) (route : Route d r marks archive t n a)
    (old : shift a.helps (bodily before r panel) (bodily (atTime d t) r panel) a.effect)
    (now : Image d r marks excludes t n a.source) :
    shift a.helps (bodily before r panel) (bodily (atTime d n) r panel) a.effect := by
  obtain ⟨k,key,law⟩ := route
  obtain ⟨z,actual,ink⟩ := carrier d h reg store met now key
  unfold shift at old ⊢
  split at law
  · rename_i yes
    rw [ite_eq_left yes] at old ⊢
    obtain ⟨e,_,other,applyRule⟩ := law
    obtain ⟨able,acts⟩ := applyRule z actual.event ink
    obtain ⟨⟨check,_,req,rule,body,exert⟩,no⟩ := old
    refine ⟨⟨check,(),?_⟩,no⟩
    by_cases used : req e
    · obtain ⟨alt,allow,all⟩ := able _ rfl req rule used
      refine ⟨alt,allow,need _ check _ allow,?_⟩
      intro u input
      rcases all u input with rfl | ⟨ne,part⟩
      · exact acts (exert _ used)
      · exact other _ ne (exert _ part)
    exact ⟨req,rule,body,fun u part => other u (fun eq => used (eq ▸ part)) (exert u part)⟩
  · rename_i no
    rw [ite_eq_right no] at old ⊢
    obtain ⟨cost,high⟩ := law
    refine ⟨old.1,?_⟩
    rintro ⟨_,_,req,rule,_,active⟩
    obtain ⟨y,mem,over⟩ := high z actual.event ink _ rule
    obtain ⟨_,_,body,use⟩ := actual.input
    exact Nat.not_le_of_lt over (cost.joint _ _ _ (use _ body) (active y mem))

/-- The remaining gap after II.18 can be tested exactly. At
the new date a bodily rule for the effect must be exercisable
just in the positive case. This needs no hypothesis of unchanged
inputs or of a unique causal route. -/
theorem returnIff (h : Ground f) (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (probe : TrialsOfPower (atTime d n) r panel)
    (old : Felt d before r panel marks excludes t t a)
    (now : Image d r marks excludes t n a.source) :
    Felt d before r panel marks excludes t n a ↔
      (a.helps = true ↔ ∃ req, r.rule a.effect req ∧
        ∀ u, req u → r.exerts (d.date n) u a.effect) := by
  have tested : panel a.effect := by
    have earlier := old.2.1
    unfold shift at earlier
    split at earlier <;> exact earlier.1.1
  have active : bodily (atTime d n) r panel a.effect ↔
      ∃ req, r.rule a.effect req ∧ ∀ u, req u → r.exerts (d.date n) u a.effect := by
    constructor
    · rintro ⟨_,_,req,rule,_,use⟩
      exact ⟨req,rule,use⟩
    · rintro ⟨req,rule,use⟩
      exact ⟨tested,(),req,rule,need _ tested _ rule,use⟩
  have matchAt {T : Type} (tr : Trials o T) (works : TrialsOfPower tr r panel) :
      thinking tr r panel (i.idea a.effect) ↔ bodily tr r panel a.effect := by
    refine (correspondence h need works _).trans ⟨?_,fun hit => ⟨_,hit,rfl⟩⟩
    rintro ⟨z,hit,eq⟩
    have same : z = a.effect := by simpa only [i.faithful] using congrArg i.object eq
    exact same ▸ hit
  have first := old.2.1
  simp only [Felt,now,true_and,shift,← active] at first ⊢
  cases flag : a.helps <;> simp [flag,new,matchAt _ base,matchAt _ probe] at first ⊢ <;> grind

/-- A controlled comparison in III.11, localized to the companion's
panel. The changed contributor need not be the original object. -/
def Comparison (before : Trials o S) (r : CausalAccount f) (panel : X → Prop) (n : Nat) :=
  ∃ u, control before (atTime d n) r panel u ∧ control (atTime d n) before r panel u

/-- The source of the new feeling can differ from both objects of
the original encounter. III.11 gives its actual contribution and
that of its idea, on the side where the ability is available. -/
def Source (before : Trials o S) (r : CausalAccount f) (n : Nat) (a : Topic X) :=
  ∃ u s, let w := if a.helps then d.date n else before.date s
         let v := if a.helps then before.date s else d.date n
         decisive r w v u a.effect ∧ decisive r w v (i.idea u) (i.idea a.effect)

/-- Only a cue image is needed in this direction. It may itself
be neutral as in the demonstration of III.15. -/
theorem fromImage (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (met : archive.met t cue)
    (other : archive.met t a.source) (link : coupled d o.subject archive marks n cue)
    (clear : ¬ veto d o.subject excludes n a.source)
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (probe : TrialsOfPower (atTime d n) r panel)
    (route : Route d r marks archive t n a) (same : Comparison d before r panel n)
    (old : Felt d before r panel marks excludes t t a)
    (trigger : Image d r marks excludes t n cue) :
    Felt d before r panel marks excludes t n a ∧ Source d before r n a := by
  have shown := companion d h reg store met other link clear trigger
  have change := bodilyReturn d h reg store other need route old.2.1 shown
  obtain ⟨u,up,down⟩ := same
  obtain ⟨_,_,higher,lower,_⟩ := III.p11 h need base probe up down
  refine ⟨⟨shown,change,?_⟩,?_⟩
  · unfold shift at change ⊢
    split at change
    · rename_i yes
      rw [ite_eq_left yes]
      exact (higher _ change).1
    · rename_i no
      rw [ite_eq_right no]
      exact (lower _ change).1
  · unfold shift at change
    split at change
    · rename_i yes
      obtain ⟨_,_,s,_,_,both⟩ := higher _ change
      exact ⟨u,s,by simpa only [yes,ite_true,atTime] using both⟩
    · rename_i no
      obtain ⟨_,_,_,s,_,both⟩ := lower _ change
      exact ⟨u,s,by simpa only [ite_eq_right no,atTime] using both⟩

/-- Assumptions used when this topic is the companion being recalled.
They include neither a current presentation nor a current affect. -/
structure Responsive (before : Trials o S) (r : CausalAccount f)
    (panel : X → Prop) (archive : Archive X K) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (t n : Nat) (a : Topic X) : Prop where
  free : ¬ veto d o.subject excludes n a.source
  need : requiresBody r o.subject panel
  base : TrialsOfPower before r panel
  probe : TrialsOfPower (atTime d n) r panel
  route : Route d r marks archive t n a
  same : Comparison d before r panel n

end RecalledAffect

open RecalledAffect

/-- III.14. Simultaneous affects, followed on a later occasion
by either one. The companion occurs at that very date. Each
direction keeps its own ability and sign; no claim about the
magnitude of a transition or a numerical sum is needed. -/
theorem p14 (h : Ground f) (reg : d.Registered r o.subject)
    {left right : X → Prop} {a b : Topic X}
    (store : Memory d r archive marks t n)
    (log : ∀ x, x = a.source ∨ x = b.source → ∀ e, contact d.event r d.date t o.subject x e → archive.met t x)
    (paired : Felt d before r left marks excludes t t a ∧
      Felt d before r right marks excludes t t b)
    (cueA : coupled d o.subject archive marks n a.source)
    (cueB : coupled d o.subject archive marks n b.source)
    (reactA : Responsive d before r left archive marks excludes t n a)
    (reactB : Responsive d before r right archive marks excludes t n b) :
    (Felt d before r left marks excludes t n a →
      Felt d before r right marks excludes t n b ∧ Source d before r n b) ∧
    (Felt d before r right marks excludes t n b →
      Felt d before r left marks excludes t n a ∧ Source d before r n a) := by
  obtain ⟨e,hit,_⟩ := paired.1.1
  obtain ⟨z,other,_⟩ := paired.2.1
  exact ⟨fun trigger => fromImage d h reg store (log _ (.inl rfl) e hit) (log _ (.inr rfl) z other) cueA
    reactB.free reactB.need reactB.base reactB.probe reactB.route reactB.same paired.2 trigger.1,
    fun trigger => fromImage d h reg store (log _ (.inr rfl) z other) (log _ (.inl rfl) e hit) cueB
    reactA.free reactA.need reactA.base reactA.probe reactA.route reactA.same paired.1 trigger.1⟩

end Ethica.Proofs.III
