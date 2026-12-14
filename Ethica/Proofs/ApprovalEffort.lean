import Ethica.Proofs.FellowFeeling
import Ethica.Proofs.PromotingAction

namespace Ethica.Proofs.III

open I II PartII PartIII Affect FellowFeeling FavouredBelief Imagery ImaginedAffection
open PowerVariation HelpfulImage RecalledAffect BodilyDispositions

namespace ApprovalEffort

variable {F X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X} {up : Bool}

/-- The subject pictures somebody's response to a performance.
A performance in the audience's scene is identified with a possible
act in the subject's circumstances. Neither body numbers nor dates
need agree between the two descriptions. -/
structure Audience (F : Type) (x : X) where
  Y : Type
  Attribute : Type
  State : Type
  Report : Type
  frame : Frame Y Attribute State
  ideas : Ideas frame
  observer : Observer ideas Report
  trials : Trials observer Nat
  account : CausalAccount frame
  ground : Ground frame
  registered : trials.Registered account observer.subject
  spectator : Y
  performance : Y
  names : Y → Option X
  refers : names performance = some x
  distinct : observer.subject ≠ spectator
  feeling : Y
  impact : Y
  start : Nat
  date : Nat
  excludes : Y → Y → Prop
  other : contact trials.event account trials.date start spectator performance feeling
  hit : contact trials.event account trials.date start observer.subject feeling impact
  partner : ∀ req, account.rule impact req → req observer.subject → req feeling →
    (∀ b, req b → account.exerts (trials.date start) b impact) → req spectator
  later : start ≤ date
  clear : ¬ veto trials observer.subject excludes date feeling
  unopposed : ¬ veto trials observer.subject excludes date spectator
  cover : start < date → covered trials observer.subject (signature ideas) impact date
  detect : start < date → DetectsEarlier trials observer.subject date
  bodies : Y → Constitution F
  pictured : Constitution F
  mark : F → Y
  inhibit : F → Prop
  like : (bodies observer.subject).alike pictured
  safe : separate trials date (bodies observer.subject) mark feeling
  neutral : ∀ k, (bodies observer.subject).tests k → shown frame mark feeling k → ¬ inhibit k

/-- Some exercised rule jointly uses three different inputs. -/
def threeInputs (r : CausalAccount f) :=
  ∃ w e req, r.rule e req ∧ (∀ z, req z → r.exerts w z e) ∧
    ∃ a b c, req a ∧ req b ∧ req c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem Audience.impactInputs {F : Type} {x : X} (u : Audience F x) : threeInputs u.account := by
  obtain ⟨_,apart,req,rule,own,sign,used⟩ := u.hit
  obtain ⟨_,_,row,law,other,_,_⟩ := u.other
  exact ⟨_,_,req,rule,used,_,_,_,own,u.partner req rule own sign used,sign,
    u.distinct,apart,u.account.external _ row law _ other⟩

namespace Audience

variable (u : Audience F x)

/-- The older audience scenes use one impact for both presentations.
Direct participation there suffices for the conceptual requirement. -/
theorem recognition : u.frame.needs u.impact u.spectator := by
  obtain ⟨_,_,req,rule,own,sign,used⟩ := u.hit
  exact u.ground.cognition _ _ (u.account.produces _ _ rule _
    (u.partner req rule own sign used))

abbrev own := u.bodies u.observer.subject
abbrev signs := received u.trials u.date u.mark u.inhibit
abbrev depicted := u.pictured.body.change (shown u.frame u.mark u.feeling)
abbrev response := u.own.body.change u.signs

def reacts (up : Bool) (a : Affect) := if up then seeks a else avoids a

/-- The common case in which one event supplies both images. -/
theorem imitation :
    presents u.trials u.observer.subject (signature u.ideas) u.excludes
      u.start u.impact u.date u.spectator ∧
    (∀ k, u.own.tests k → (u.signs k ↔ shown u.frame u.mark u.feeling k)) ∧
    echoes u.response u.depicted ∧
    ∃ z, Actual u.trials u.account u.observer.subject u.date z ∧
      IncludesNature u.frame z u.feeling := by
  obtain ⟨person,_,z,act,source,_,_,same,copy,_⟩ :=
    III.p27 u.ground u.registered u.other u.hit (.inl ⟨rfl,u.recognition⟩)
      u.later u.clear u.unopposed (fun lt => ⟨u.cover lt,u.cover lt⟩)
      u.detect u.bodies u.pictured u.like u.safe u.neutral
  exact ⟨person,same,copy,z,act,source⟩

/-- The imitation is of the pictured rejoicing or aversion. No
inference to the spectator's actual disposition is needed. -/
theorem copy (regard : reacts up u.depicted) : reacts up u.response := by
  obtain ⟨_,_,echo,_⟩ := u.imitation
  cases up
  · exact echo.2.1.mpr regard
  exact echo.1.mpr regard

end Audience

open Audience

variable {p : Constitution F} {input : F → Prop} {site : p.body.a.Entity}

/-- Other movements may have many rules. Only the designated
movement consults a mark found in this display. -/
def isolated (p : Constitution F) (input : F → Prop) (site : p.body.a.Entity) :=
  ∀ b, b ≠ site → ∀ pos neg, p.rule b pos neg →
    ∀ k, pos k ∨ neg k → ¬ input k

theorem unchanged (only : isolated p input site) (b) (ne : b ≠ site) :
    p.body.available input b ↔ p.body.available (fun _ => False) b := by
  rw [p.realizes,p.realizes]
  constructor
  · rintro ⟨pos,neg,law,yes,_⟩
    exact ⟨pos,neg,law,fun k key => only b ne _ _ law k (.inl key) (yes _ key),
      fun _ _ => id⟩
  rintro ⟨pos,neg,law,yes,_⟩
  exact ⟨pos,neg,law,fun k key => (yes _ key).elim,fun k key => only b ne _ _ law k (.inr key)⟩

private theorem witness {before after : F → Prop}
    (rise : p.body.number before < p.body.number after)
    (rest : ∀ b, b ≠ site → (p.body.available after b ↔ p.body.available before b)) :
    new (p.body.available before) (p.body.available after) site := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt rise
  refine compareEvents (p.body.a.countBody _) (p.body.a.countBody _)
    ⟨id,?_,fun _ _ _ _ eq => eq⟩
  intro b hit
  by_cases same : b = site
  · subst b
    exact Classical.byContradiction fun off => no ⟨hit,off⟩
  exact (rest b same).mp hit

theorem movement (only : isolated p input site) (feel : reacts up (p.body.change input)) :
    shift up (p.body.available (fun _ => False)) (p.body.available input) site := by
  cases up
  · exact witness ((p.body.direction _).2.1.mp feel) (fun b ne => (unchanged only b ne).symm)
  exact witness ((p.body.direction _).1.mp feel) (unchanged only)

/-- The movement tested in the audience scene is calibrated to
one contributor to the thought when considering the named act.
It need not be the only way of exercising the thought. -/
def tracks (u : Audience F x) (site : u.own.body.a.Entity)
    (c : Occasion d r panel x a up) (z : X) :=
  (r.exerts (d.date c.base) z (i.idea a) ↔ u.own.body.available (fun _ => False) site) ∧
  (r.exerts (d.date c.date) z (i.idea a) ↔ u.own.body.available u.signs site)

def ready (d : Trials o Nat) (r : CausalAccount f) (a z : X) (n : Nat) :=
  ∃ req, r.rule (i.idea a) req ∧ req (i.idea o.subject) ∧ req z ∧
    ∀ v, req v → v ≠ z → r.exerts (d.date n) v (i.idea a)

def bypass (d : Trials o Nat) (r : CausalAccount f) (a z : X) (n : Nat) :=
  ∃ req, r.rule (i.idea a) req ∧ req (i.idea o.subject) ∧ ¬ req z ∧
    ∀ v, req v → r.exerts (d.date n) v (i.idea a)

theorem criterion {l n : Nat} (check : panel a) (path : ready d r a z n)
    (yes : r.exerts (d.date n) z (i.idea a)) (no : ¬ r.exerts (d.date l) z (i.idea a)) :
    new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a) ↔
      ¬ bypass d r a z l := by
  constructor
  · rintro ⟨_,missing⟩ ⟨req,law,own,_,acts⟩
    exact missing ⟨⟨a,check,rfl⟩,(),req,law,own,acts⟩
  intro none
  obtain ⟨req,law,own,_,other⟩ := path
  refine ⟨⟨⟨a,check,rfl⟩,(),req,law,own,?_⟩,?_⟩
  · intro v key
    by_cases eq : v = z
    · exact eq.symm ▸ yes
    exact other v key eq
  rintro ⟨_,_,row,rule,mind,acts⟩
  exact none ⟨row,rule,mind,fun key => no (acts z key),acts⟩

theorem feelsIff (u : Audience F x) (c : Occasion d r panel x a up)
    (regard : reacts up u.depicted) {site : u.own.body.a.Entity}
    (only : isolated u.own u.signs site) (link : tracks u site c z)
    (check : panel a) (path : ready d r a z (if up then c.date else c.base)) :
    c.feels ↔ ¬ bypass d r a z (if up then c.base else c.date) := by
  have moved := movement only (u.copy regard)
  cases up
  · exact criterion check path (link.1.mpr moved.1) (mt link.2.mp moved.2)
  exact criterion check path (link.2.mpr moved.1) (mt link.1.mp moved.2)

end ApprovalEffort

open ApprovalEffort ApprovalEffort.Audience

/-- III.29. The contemplated act is identified with the performance
the spectator witnessed. The experiment registers an imitated
change at one input to the agent's exercise. Given means for that
same act, III.28 yields a bodily attempt to do or avoid it. -/
theorem p29 {F X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X} {up : Bool}
    (u : Audience F x) (c : Occasion d r panel x a up) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (regard : reacts up u.depicted) {site : u.own.body.a.Entity}
    (only : ApprovalEffort.isolated u.own u.signs site) (link : tracks u site c z)
    (check : panel a) (path : ready d r a z (PromotingAction.high c))
    (closed : ¬ bypass d r a z (PromotingAction.low c)) (support : PromotingAction.Ready c plan) :
    reacts up u.response ∧ c.feels ∧ c.aim ∧ PromotingAction.Begins c plan := by
  have felt := (feelsIff u c regard only link check path).mpr closed
  exact ⟨u.copy regard,felt,p28 c plan h reg felt support⟩

end Ethica.Proofs.III
