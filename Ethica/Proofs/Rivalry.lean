import Ethica.Proofs.SharedPreference

namespace Ethica.Proofs.III

open I II PartIII ApprovalEffort FavouredBelief PromotingAction SharedPreference
open ApprovalEffort.Audience (reacts)

variable {F X A W O S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X}

namespace Rivalry

/-- Possible distributions of the *one named thing* in the
observer's picture. These need not be physically possible.
Possession is indexed by person, not just by the name of a thing. -/
structure Allotment (S Y X : Type) where
  openTo : S → Y → X → Prop

namespace Allotment

variable {Y : Type} (m : Allotment S Y X)

def joint (me rival : Y) (x : X) := ∃ s, m.openTo s me x ∧ m.openTo s rival x

def single (x : X) := ∀ s j k, m.openTo s j x → m.openTo s k x → j = k

theorem blocks {me rival : Y} (diff : me ≠ rival) (one : m.single x) :
    ¬ m.joint me rival x := by
  rintro ⟨s,mine,theirs⟩
  exact diff (one s _ _ mine theirs)

/-- Physical scarcity is enough if every contemplated *joint*
option can be realised. No agreement on individual opportunities
or on the distribution of other goods is required. -/
theorem sound {T : Type} (actual : Allotment T Y X) {me rival : Y}
    (diff : me ≠ rival) (one : actual.single x)
    (possible : ∀ s, m.openTo s me x → m.openTo s rival x →
      ∃ t, actual.openTo t me x ∧ actual.openTo t rival x) :
    ¬ m.joint me rival x := by
  rintro ⟨s,mine,theirs⟩
  exact actual.blocks diff one (possible s mine theirs)

/-- The observer keeps only a mark of each distribution. The
presence of a mark for one person and the same mark for another
is taken as evidence of a common opportunity. -/
def read {K : Type} (code : S → K) : Allotment K Y X where
  openTo k y g := ∃ s, code s = k ∧ m.openTo s y g

theorem signs {K : Type} (code : S → K) (me rival : Y) :
    (m.read code).joint me rival x ↔
      ∃ s t, m.openTo s me x ∧ m.openTo t rival x ∧ code s = code t := by
  constructor
  · rintro ⟨_,⟨s,rfl,mine⟩,t,same,theirs⟩
    exact ⟨s,t,mine,theirs,same.symm⟩
  rintro ⟨s,t,mine,theirs,same⟩
  exact ⟨_,⟨s,rfl,mine⟩,t,same.symm,theirs⟩

theorem accurate {K : Type} (code : S → K) (me rival : Y)
    (safe : ∀ s t, code s = code t → m.openTo s me x → m.openTo t me x) :
    (m.read code).joint me rival x ↔ m.joint me rival x := by
  rw [m.signs]
  constructor
  · rintro ⟨s,t,mine,theirs,same⟩
    exact ⟨t,safe _ _ same mine,theirs⟩
  rintro ⟨s,mine,theirs⟩
  exact ⟨s,s,mine,theirs,rfl⟩

open Emulation

/-- III.27S concerns a pictured desire. It cannot be applied to
a pictured pleasure without further evidence. If the independent
object tests do identify matching desires, the two agents cannot
both have what they want under a single-use distribution. -/
def satisfies (s : Study F X) (wish : Nat → Prop) (who : Y) (t : S) :=
  ∀ g, Emulation.directed s wish g → m.openTo t who g

theorem conflict {me rival : Y} (diff : me ≠ rival) (one : m.single x)
    {s v : Study F X} {their mine : Nat → Prop}
    (left : Emulation.directed s their x) (right : Emulation.directed v mine x) :
    ¬ ∃ t, m.satisfies s their rival t ∧ m.satisfies v mine me t := by
  rintro ⟨t,ok,also⟩
  exact m.blocks diff one ⟨t,also x right,ok x left⟩

theorem imitated {me rival : Y} (diff : me ≠ rival) (one : m.single x)
    {s v : Study F X} {their mine : Nat → Prop}
    (forward : copies s v) (back : copies v s)
    (same : ∀ a, v.subject.tests a → (v.input a ↔ s.input a))
    (left : Emulation.tracks s their) (right : Emulation.tracks v mine)
    (aim : Emulation.directed s their x) (keys : v.key = s.key) :
    ¬ ∃ t, m.satisfies s their rival t ∧ m.satisfies v mine me t :=
  m.conflict diff one aim (III.emulation forward back same left right aim keys).1

end Allotment

variable (u : Audience F x)
  (p : Occasion d r panel x a true) (n : Occasion d r panel x a false)
  (m : Allotment S u.Y X)

/-- p tries access for oneself. n entertains access for the
spectator while keeping the same exercise under observation.
The supplier z can still participate if a joint option is seen.
Other inputs need only be available in one direction. An
alternative rule at the later date remains a possible bypass. -/
structure Comparison (z : X) : Prop where
  fromGain : n.base = p.date
  supplier : r.exerts (d.date n.date) z (i.idea a) ↔
    r.exerts (d.date p.date) z (i.idea a) ∧ m.joint u.observer.subject u.spectator x
  rest : PowerVariation.apart r (d.date p.date) (d.date n.date) z (i.idea a)

/-- One local readout for the supplier. Compare the two sets
of signs, without consulting any possession relation directly.
Accuracy of the code is a separate issue. -/
theorem reading {K : Type} (code : S → K) (fromGain : n.base = p.date)
    (responds : r.exerts (d.date n.date) z (i.idea a) ↔
      r.exerts (d.date p.date) z (i.idea a) ∧
      ∃ s t, m.openTo s u.observer.subject x ∧ m.openTo t u.spectator x ∧ code s = code t)
    (rest : PowerVariation.apart r (d.date p.date) (d.date n.date) z (i.idea a)) :
    Comparison u p n (m.read code) z :=
  ⟨fromGain,responds.trans (and_congr_right fun _ => (m.signs code _ _).symm),rest⟩

/-- Holding the gain fixed, the obstacle is felt precisely
when joint enjoyment is ruled out and the measured exercise
cannot be supplied independently. -/
theorem lossIff (gain : p.feels) (cmp : Comparison u p n m z) :
    n.feels ↔ ¬ m.joint u.observer.subject u.spectator x ∧
      ¬ ApprovalEffort.bypass d r a z n.date := by
  have earlier : PowerVariation.thinking (HelpfulImage.atTime d n.base) r panel (i.idea a) := by
    rw [cmp.fromGain]
    exact gain.1
  constructor
  · intro loss
    constructor
    · intro option
      obtain ⟨test,_,req,rule,own,acts⟩ := gain.1
      apply loss.2
      refine ⟨test,(),req,rule,own,?_⟩
      intro b key
      by_cases same : b = z
      · subst b
        exact cmp.supplier.mpr ⟨acts _ key,option⟩
      exact cmp.rest b same (acts _ key)
    rintro ⟨req,rule,own,_,acts⟩
    exact loss.2 ⟨earlier.1,(),req,rule,own,acts⟩
  rintro ⟨none,closed⟩
  refine ⟨earlier,?_⟩
  rintro ⟨_,_,req,rule,own,acts⟩
  exact closed ⟨req,rule,own,fun key => none (cmp.supplier.mp (acts _ key)).2,acts⟩

/-- A special case of the last premise. If other contributors
are controlled against the original baseline, a competing rule
would already have supplied the exercise before the gain. -/
theorem closed (gain : p.feels)
    (control : PowerVariation.apart r (d.date n.date) (d.date p.base) z (i.idea a)) :
    ¬ ApprovalEffort.bypass d r a z n.date := by
  rintro ⟨req,rule,own,miss,acts⟩
  exact gain.2 ⟨gain.1.1,(),req,rule,own,fun b key =>
    control b (fun same => miss (same ▸ key)) (acts b key)⟩

end Rivalry

open Rivalry

/-- III.32. The two attempts concern the very same object under
different claims of access. III.27 supplies the imitated pleasure
and, with attribution, love. The positive effort uses III.29's
application of III.28. The second application concerns an obstacle
to that pleasure. The two plans are forecasts for the respective
persons' access, not a claim that either effort succeeds. -/
theorem p32 (u : Audience F x) (p : Occasion d r panel x a true)
    (n : Occasion d r panel x a false) (m : Allotment S u.Y X)
    (plans : u.Y → PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (enjoys : reacts true u.depicted) (named : identifies u u.names x)
    {site : u.own.body.a.Entity}
    (only : ApprovalEffort.isolated u.own u.signs site)
    (link : ApprovalEffort.tracks u site p z) (check : panel a)
    (path : ApprovalEffort.ready d r a z p.date)
    (prior : ¬ ApprovalEffort.bypass d r a z p.base)
    (cmp : Comparison u p n m z) (scarce : ¬ m.joint u.observer.subject u.spectator x)
    (later : ¬ ApprovalEffort.bypass d r a z n.date)
    (mine : Ready p (plans u.observer.subject))
    (theirs : Ready n (plans u.spectator)) :
    (episode u u.names).love x () ∧
    p.feels ∧ p.aim ∧ Begins p (plans u.observer.subject) ∧
    n.feels ∧ n.aim ∧ Begins n (plans u.spectator) := by
  have love := (attached u u.names enjoys).mpr named
  obtain ⟨_,gain,aim,act⟩ := III.p29 u p _ h reg enjoys only link check path prior mine
  have loss := (lossIff u p n m gain cmp).mpr ⟨scarce,later⟩
  exact ⟨love,gain,aim,act,loss,III.p28 n _ h reg loss theirs⟩

end Ethica.Proofs.III
