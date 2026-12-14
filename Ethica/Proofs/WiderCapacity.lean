import Ethica.Proofs.CertainValue
import Ethica.Proofs.Possibilities

namespace Ethica.Proofs.IV

open I II III II.BodilyDispositions II.ConsequentIdeas RationalSources

variable {X A W O S T U F P D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {r : CausalAccount f} {body : X}

namespace WiderCapacity

/-- Evaluate each possible bodily perception by the same test
across a fixed set of cases. Different perceptions need not
provide independent information. -/
def stock (d : Trials o S) (body : X) (test : X → P → F) (y : {y // d.bodily body y}) :=
  test y.val

/-- Count a strict benefit to understanding when every former
question is still answerable and at least one new one is. -/
def increase (d : Trials o S) (d' : Trials o T) (body : X) (test : X → P → F) :=
  (∀ {B : Type} (question : P → B),
    From (stock d body test) question → From (stock d' body test) question) ∧
  ∃ question : P → F,
    From (stock d' body test) question ∧ ¬ From (stock d body test) question

theorem retained (d : Trials o S) (d' : Trials o T) (body : X) (test : X → P → F)
    (keep : ∀ y, d.bodily body y → d'.bodily body y) (question : P → D)
    (known : From (stock d body test) question) : From (stock d' body test) question := by
  obtain ⟨decode,rule⟩ := factor.mp known
  exact factor.mpr ⟨fun packet => decode (fun y => packet ⟨y.val,keep y.val y.property⟩),rule⟩

theorem strict (d : Trials o S) (d' : Trials o T) (body : X) (test : X → P → F)
    (keep : ∀ y, d.bodily body y → d'.bodily body y) (u v : P)
    (same : ∀ y, d.bodily body y → test y u = test y v)
    {e : X} (on : d'.bodily body e) (diff : test e u ≠ test e v) :
    increase d d' body test := by
  refine ⟨fun question known => retained d d' body test keep question known,
    test e,From.read (stock := stock d' body test) ⟨e,on⟩,?_⟩
  intro old
  obtain ⟨decode,law⟩ := factor.mp old
  have eq : readings (stock d body test) u = readings (stock d body test) v :=
    funext fun y => same y.val y.property
  exact diff ((law u).symm.trans ((congrArg decode eq).trans (law v)))

/-- A larger range of perceptions is useful on this reading
exactly when some formerly indistinguishable cases come apart.
The other implication constructs a decoder for the new stock
from the old whenever no such distinction is made. -/
theorem strictIff (d : Trials o S) (d' : Trials o T) (body : X) (test : X → P → F)
    (keep : ∀ y, d.bodily body y → d'.bodily body y) (anchor : P) :
    increase d d' body test ↔ ∃ u v, (∀ y, d.bodily body y → test y u = test y v) ∧
      ∃ e, d'.bodily body e ∧ test e u ≠ test e v := by
  classical
  refine ⟨?_,fun ⟨u,v,same,_,on,diff⟩ => strict d d' body test keep u v same on diff⟩
  rintro ⟨_,question,after,before⟩
  obtain ⟨decode,law⟩ := factor.mp after
  let old := readings (stock d body test)
  let choose (a : _) := if hit : ∃ w, old w = a then Classical.choose hit else anchor
  apply Classical.byContradiction
  intro none
  apply before
  apply factor.mpr
  refine ⟨fun packet => question (choose packet),fun u => ?_⟩
  have yes : ∃ w, old w = old u := ⟨u,rfl⟩
  have eq : old (choose (old u)) = old u := by
    simpa only [choose,dite_eq_left yes] using Classical.choose_spec yes
  have same : readings (stock d' body test) (choose (old u)) = readings (stock d' body test) u :=
    funext fun e => Classical.byContradiction fun diff =>
      none ⟨_,u,fun y key => congrFun eq ⟨y,key⟩,_,e.property,diff⟩
  exact (law _).symm.trans ((congrArg decode same).trans (law _))

/-- More useful in a second comparison, and less useful on
reversing either comparison. No scale of value is postulated. -/
theorem ordered {d : Trials o S} {d' : Trials o T} {d'' : Trials o U} {test : X → P → F}
    (one : increase d d' body test) (two : increase d' d'' body test) :
    increase d d'' body test ∧ ¬ increase d' d body test ∧ ¬ increase d'' d' body test := by
  obtain ⟨a,newA,oldA⟩ := one.2
  obtain ⟨b,newB,oldB⟩ := two.2
  exact ⟨⟨fun w known => two.1 w (one.1 w known),a,two.1 a newA,oldA⟩,
    fun rev => oldA (rev.1 _ newA),fun rev => oldB (rev.1 _ newB)⟩

/-- II.14 transfers inclusion as well as numerical thresholds. -/
theorem keepIdeas (d : Trials o S) (d' : Trials o T) (h : Ground f)
    (reg : d.Registered r body) (reg' : d'.Registered r body)
    (keep : ∀ e, repertoire d.event body e → repertoire d'.event body e) :
    ∀ y, d.bodily body y → d'.bodily body y := by
  intro y old
  obtain ⟨e,on,eq⟩ := (d.imageIff h reg y).mp old
  exact (d'.imageIff h reg' y).mpr ⟨e,keep e on,eq⟩

/-- Use the dates of the idea and the affection, supplied by
registration. A fresh physical distinction then separates the
answers of the corresponding ideas. -/
theorem physical (d : Trials o S) (d' : Trials o T) (h : Ground f)
    (reg : d.Registered r body) (reg' : d'.Registered r body)
    (keep : ∀ e, repertoire d.event body e → repertoire d'.event body e) (u v : W)
    (same : ∀ e, repertoire d.event body e → (f.holds u e ↔ f.holds v e))
    {e : X} (new : repertoire d'.event body e) (diff : ¬ (f.holds u e ↔ f.holds v e)) :
    increase d d' body (fun y w => f.holds w y) := by
  obtain ⟨s,b,hit,seen⟩ := reg.felt
  have member := feltBody (event := d.event s) (d.during s)
    ⟨b,hit,seen⟩ (fun absent => reg.vary absent s)
  apply strict d d' body _ (keepIdeas d d' h reg reg' keep) u v _
    ((d'.imageIff h reg' _).mpr ⟨e,new,rfl⟩)
  · obtain ⟨t,arrives⟩ := new
    have dates := (reg'.laws t).dated body e member arrives
    exact fun eq => diff ((dates u).symm.trans (eq.to_iff.trans (dates v)))
  intro y old
  obtain ⟨a,⟨t,occurs⟩,rfl⟩ := (d.imageIff h reg _).mp old
  have dates := (reg.laws t).dated body a member occurs
  exact propext ((dates u).trans ((same a ⟨t,occurs⟩).trans (dates v).symm))

/-- Postulate III. At a new received affection, hold the old
inputs fixed while varying the cooperation on its rules.
It is enough that each previously successful rule for an old
exercise remains available in the other history. -/
def separates (d : Trials o S) (d' : Trials o T) (r : CausalAccount f) (body : X) :=
  ∀ e, repertoire (BodilyDispositions.received d'.event r d'.date) body e → ¬ repertoire d.event body e →
    ∃ u v, (∀ a, repertoire d.event body a → ∀ req, r.rule a req →
      ((∀ z, req z → r.exerts u z a) ↔ (∀ z, req z → r.exerts v z a))) ∧
      (∃ req, r.rule e req ∧ ∀ z, req z → r.exerts u z e) ∧
      ∀ req, r.rule e req → ¬ (∀ z, req z → r.exerts v z e)

/-- Postulate VI. More distinct replies to fixed external tests
imply an increase in received distinctions under the response law. -/
theorem outwardGain (d : Trials o S) (d' : Trials o T) (h : Ground f)
    (reg' : d'.Registered r body) {n : Nat} (trials : Fin n → T)
    (response : X → X → X → Prop)
    (law : ResponseLaw (BodilyDispositions.received d'.event r d'.date) body
      (outward d'.event body r d'.date) response)
    (distinct : Distinguishes (outward d'.event body r d'.date) trials)
    (few : ¬ Fits (repertoire d.event body) n) :
    d'.receives r body n ∧ moreWays (repertoire d.event body) (repertoire d'.event body) := by
  have many := (d'.byResponse h reg' trials response law distinct).1
  obtain ⟨family,hit,inj⟩ := many
  exact ⟨⟨_,hit,inj⟩,n,⟨family,fun j =>
    let ⟨t,_,contact⟩ := hit j
    ⟨t,contact.1⟩,inj⟩,few⟩

/-- A strict increase of stock is only a capacity. To use it
at a particular judgment retain the rational origin and the
evidence conditions of IV.27. -/
theorem recognized {K : Type} (d : Trials o S) (d' : Trials o T)
    (test : X → W → F) (benefit : increase d d' body test)
    (h : Ground f) (base : ∀ j, Reason o (stock d' body test j)) {target : W → Prop}
    (old : From (stock d body test) target) {b : EvidenceBook i W K}
    {can : (K → Prop) → Prop} {keys : K → Prop}
    (fit : FullAccount.Fit b can o.now) (use : can keys)
    (read : ∀ v, b.agrees o.now v keys → OriginOfAction.view o o.now = OriginOfAction.view o v)
    (report : O → Prop) (accepted : ¬ b.excluded can
      (fun v => target v = report (OriginOfAction.view o o.now)) o.now) :
    Certainty.right o report target o.now ∧ ∀ (a : Form.Display o) n,
      a.knowsAgain (Certainty.right o report target) n o.now :=
  CertainValue.assured h base (benefit.1 _ old) fit use read report accepted

end WiderCapacity
open WiderCapacity

/-- IV.38. II.14 gives a gain in possible bodily perceptions.
Control of old exercises and variation in the new ones yield a
strict gain in questions inferable from these perceptions. The
inverse comparison loses a question formerly answerable. -/
theorem p38 (d : Trials o S) (d' : Trials o T) (h : Ground f)
    (reg : d.Registered r body) (reg' : d'.Registered r body)
    (keep : ∀ e, repertoire d.event body e → repertoire d'.event body e)
    {n : Nat} (many : d'.receives r body n) (few : ¬ Fits (repertoire d.event body) n)
    (control : WiderCapacity.separates d d' r body) :
    Fits d'.able n ∧ moreWays (d.bodily body) (d'.bodily body) ∧
    increase d d' body (fun y w => f.holds w y) ∧
    ¬ increase d' d body (fun y w => f.holds w y) := by
  obtain ⟨able,_,threshold⟩ := II.byRegisteredTrials d' h reg' many
  obtain ⟨family,hit,inj⟩ := many
  have counted : Fits (repertoire d'.event body) n :=
    ⟨family,fun j => let ⟨s,_,contact⟩ := hit j; ⟨s,contact.1⟩,inj⟩
  have fresh : ∃ j, ¬ repertoire d.event body (family j) := by
    apply Classical.byContradiction
    intro none
    exact few ⟨family,fun j => Classical.byContradiction fun no => none ⟨j,no⟩,inj⟩
  obtain ⟨j,extra⟩ := fresh
  obtain ⟨u,v,same,⟨req,law,works⟩,blocked⟩ := control _ (hit j) extra
  have fixed (e) (old : repertoire d.event body e) : f.holds u e ↔ f.holds v e := by
    constructor
    · intro yes
      obtain ⟨rule,valid,support⟩ := r.covers u e yes
      exact r.sufficient _ _ valid _ ((same _ old _ valid).mp support)
    intro yes
    obtain ⟨rule,valid,support⟩ := r.covers v e yes
    exact r.sufficient _ _ valid _ ((same _ old _ valid).mpr support)
  have change : ¬ (f.holds u (family j) ↔ f.holds v (family j)) := by
    intro eq
    obtain ⟨other,valid,active⟩ := r.covers _ _ (eq.mp (r.sufficient _ _ law _ works))
    exact blocked _ valid active
  obtain ⟨s,_,contact⟩ := hit j
  have gain := physical d d' h reg reg' keep u v fixed ⟨s,contact.1⟩ change
  obtain ⟨_,new,old⟩ := gain.2
  exact ⟨able,⟨n,(threshold n).mp counted,mt (d.threshold h reg n).mpr few⟩,gain,
    fun reverse => old (reverse.1 _ new)⟩

end Ethica.Proofs.IV
