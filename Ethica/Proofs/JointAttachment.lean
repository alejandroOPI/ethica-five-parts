import Ethica.Proofs.ResemblingAffect

namespace Ethica.Proofs.III

open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect ResemblingAffect

variable {X A W O K F : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  (d : Trials o Nat) {r : CausalAccount f} {gain loss : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {t n base bare solo : Nat} {archive : Archive X K} {a : Topic X} {x y e z b : X}

namespace JointAttachment

/-- A reading of "per se". The contact itself consumes a resource,
before the association as well as after it. The obstruction holds
for every rule for the response, independently of the memory store.
The missing contributor need not be the object doing the inhibiting. -/
def obstructs (r : CausalAccount f) (body e b : X) :=
  ∃ cost : HinderingImage.Resource r body b,
    ∀ w req, r.rule b req → ∃ u, req u ∧ cost.limit w < cost.load e + cost.cost u

theorem blocked {w : W} {body : X} (limit : obstructs r body e b)
    (active : r.exerts w body e) : ¬ f.holds w b := by
  intro yes
  obtain ⟨cost,blocks⟩ := limit
  obtain ⟨req,rule,use⟩ := r.covers w b yes
  obtain ⟨u,mem,over⟩ := blocks w req rule
  exact Nat.not_le_of_lt over (cost.joint w e u active (use u mem))

/-- Test the putative ordinary source in two paired comparisons.
An occurrence at baseline supplies the positive half of the test. -/
structure TrialsOfLoss (r : CausalAccount f) (loss : X → Prop)
    (base bare solo n : Nat) (e b : X) : Prop where
  question : loss b
  ready : f.holds (d.date base) b
  need : requiresBody r o.subject loss
  cost : obstructs r o.subject e b
  before : TrialsOfPower (atTime d base) r loss
  after : TrialsOfPower (atTime d n) r loss
  prior : TrialsOfPower (atTime d bare) r loss
  alone : TrialsOfPower (atTime d solo) r loss
  same : fixed d r loss base bare
  learned : Comparison d (atTime d base) r loss n
  unlearned : Comparison d (atTime d bare) r loss solo

def Hurt (r : CausalAccount f) (loss : X → Prop) (u v : Nat) (y b : X) :=
  new (bodily (atTime d v) r loss) (bodily (atTime d u) r loss) b ∧
  new (thinking (atTime d v) r loss) (thinking (atTime d u) r loss) (i.idea b) ∧
  Source d (atTime d u) r v ⟨y,b,false⟩

theorem direct {u v : Nat} (h : Ground f) (need : requiresBody r o.subject loss)
    (before : TrialsOfPower (atTime d u) r loss) (after : TrialsOfPower (atTime d v) r loss)
    (same : Comparison d (atTime d u) r loss v)
    (ready : bodily (atTime d u) r loss b) (cost : obstructs r o.subject e b)
    (hit : contact d.event r d.date v o.subject y e) :
    Hurt d r loss u v y b := by
  obtain ⟨_,_,_,_,body,_,use⟩ := hit
  have no := blocked cost (use _ body)
  have lost : new (bodily (atTime d v) r loss) (bodily (atTime d u) r loss) b :=
    ⟨ready,fun ⟨_,_,acts⟩ => no (occurs acts)⟩
  obtain ⟨p,up,down⟩ := same
  obtain ⟨thought,_,_,s,_,both⟩ := (III.p11 h need before after up down).2.2.2.1 b lost
  exact ⟨lost,thought,p,s,both⟩

/-- A separate rule of attribution for ordinary hurt. A perceived
contact qualifies when its own load blocks the tested response.
No further event on a route through memory is required. -/
def obstructionCredit (r : CausalAccount f) (loss : X → Prop) (u v : Nat)
    (b : X) : V.Context Unit X X :=
  { context d r loss u v b (fun _ => True) with
    presents := fun p y => ∃ e, p = i.idea e ∧ contact d.event r d.date v o.subject y e ∧
      ¬ f.holds (d.date u) y ∧ obstructs r o.subject e b }

theorem ordinaryHate {u v : Nat} (h : Ground f) (reg : d.Registered r o.subject)
    (off : ¬ f.holds (d.date u) y) (hit : contact d.event r d.date v o.subject y e)
    (cost : obstructs r o.subject e b) (pain : Hurt d r loss u v y b) :
    (obstructionCredit d r loss u v b).hate y () :=
  ⟨pain.2.1,_,d.represented h reg v e hit.1,e,rfl,hit,off,cost⟩

/-- Combine two questions in one episode. The very same accompanying
idea and the very same reading of causal credit serve both feelings. -/
def episode (r : CausalAccount f) (gain loss : X → Prop) (base n : Nat)
    (good bad : X) (accept : X → Prop) : V.Context Unit X X :=
  { context d r gain base n good accept with
    sadness := (context d r loss base n bad accept).sadness }

def Joint (r : CausalAccount f) (gain loss : X → Prop) (base n : Nat)
    (good bad y : X) (accept : X → Prop) :=
  let c := episode d r gain loss base n good bad accept
  c.hate y () ∧ c.love y ()

theorem credit (h : Ground f) (reg : d.Registered r o.subject)
    (joy : a.helps = true)
    (inc : Incidental d r gain marks excludes base bare solo t n y e a)
    (pain : Hurt d r loss base n y b) (accept : X → Prop) :
    Joint d r gain loss base n a.effect b y accept ↔ accept y := by
  have check := (attachmentIff d h reg inc.controls.off inc).2 accept
  rw [joy] at check
  exact ⟨fun both => check.mp both.2,fun ok =>
    let love := check.mpr ok
    ⟨⟨pain.2.1,love.2⟩,love⟩⟩

/-- Measuring each of the two tested thoughts once. Equality of
original joy and ordinary hurt propagates precisely when the gain
retains its weight, given stability of the cost of the lost thought.
No such invariance is used to establish either attachment. -/
theorem balance {good bad : X} {accept : X → Prop}
    (both : Joint d r gain loss base n good bad y accept)
    (weight : Nat → X → Nat)
    (equal : weight t (i.idea good) = weight solo (i.idea bad))
    (stable : weight solo (i.idea bad) = weight n (i.idea bad)) :
    let c := episode d r gain loss base n good bad accept
    amount (fun _ => weight n (i.idea good)) (c.love y) [()] =
      amount (fun _ => weight n (i.idea bad)) (c.hate y) [()] ↔
    weight n (i.idea good) = weight t (i.idea good) := by
  intro c
  have hate : c.hate y () := both.1
  have love : c.love y () := both.2
  simp [amount,hate,love,equal,stable]

end JointAttachment
open JointAttachment

/-- III.17. Opposite changes concerning one object at one instant.
The second comparison tests ordinary hurt even without the learned
connection. The two abilities must actually differ. The target can
be credited for both feelings on the contrast reading of III.16.
Restricting joy to immediate contributors defeats the conjunction. -/
theorem p17 {q : Reading X F K} {g : F}
    (h : Ground f) (reg : d.Registered r o.subject)
    (store : Memory d r archive marks t n) (left : archive.met t x)
    (right : archive.met t a.source) (link : coupled d o.subject archive marks n x)
    (react : Responsive d (atTime d base) r gain archive marks excludes t n a)
    (old : Felt d (atTime d base) r gain marks excludes t t a)
    (test : Controls d r gain base bare solo n y e)
    (first : contact d.event r d.date t o.subject x z)
    (read : calibrated i q marks x z) (fresh : calibrated i q marks x e)
    (only : ∀ j, used i q x z j → j = g) (noticed : q.notices (i.idea e) g)
    (clear : ¬ veto d o.subject excludes n x)
    (via : relay d r archive marks n e a.source)
    (away : ¬ f.holds (d.date n) a.source)
    (joy : a.helps = true) (hurt : TrialsOfLoss d r loss base bare solo n e b) :
    y ≠ a.source ∧ a.effect ≠ b ∧
    Incidental d r gain marks excludes base bare solo t n y e a ∧
    Hurt d r loss bare solo y b ∧ Hurt d r loss base n y b ∧
    (obstructionCredit d r loss bare solo b).hate y () ∧
    (obstructionCredit d r loss base n b).hate y () ∧
    Joint d r gain loss base n a.effect b y (fun _ => True) ∧
    ¬ Joint d r gain loss base n a.effect b y (fun v => input r (d.date n) v a.effect) := by
  obtain ⟨_,_,_,_,_,_,different,inc,love,strict⟩ :=
    III.p16 d h reg store left right link react old test first read fresh only noticed clear via away
  have ready : bodily (atTime d base) r loss b :=
    ⟨hurt.question,(),member hurt.need hurt.question hurt.ready⟩
  have prior := (unchanged d h hurt.need hurt.before hurt.prior hurt.same).1 ▸ ready
  have pain := direct d h hurt.need hurt.before hurt.after hurt.learned ready hurt.cost test.now
  have ordinary := direct d h hurt.need hurt.prior hurt.alone hurt.unlearned prior hurt.cost test.alone
  rw [joy] at love strict
  refine ⟨different,?_,inc,ordinary,pain,
    ordinaryHate d h reg test.absent test.alone hurt.cost ordinary,
    ordinaryHate d h reg test.off test.now hurt.cost pain,
    ⟨⟨pain.2.1,love.2⟩,love⟩,fun both => strict both.2⟩
  intro eq
  have up := inc.change.2.1
  rw [joy] at up
  obtain ⟨⟨_,s,act⟩,_⟩ := (show new _ _ _ from up)
  exact pain.1.2 ⟨hurt.question,s,eq ▸ act⟩

end Ethica.Proofs.III
