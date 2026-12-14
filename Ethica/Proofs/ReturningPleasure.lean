import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.IncidentalDesire

namespace Ethica.Proofs.III

open I II PartII Coactivation Imagery PowerVariation HelpfulImage RecalledAffect
open AccidentalAffect FavouredBelief PromotingAction

variable {X A W O K B S V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {g : Frame X B S} {j : Ideas g} {p : Observer j V}
  {run : Trials p Nat} {causes : CausalAccount g} {check : X → Prop}
  {archive : Archive X K} {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {t n base : Nat} {item effect x a : X} {plan : PromotingAction.Plan X}

namespace ReturningPleasure

/-- The first delight is dated by the original paired experience.
The archive's co-present objects range over the recorded contacts. -/
def first (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (marks : X → X → K → Prop) (excludes : X → X → Prop) (base t : Nat)
    (item effect : X) :=
  Felt d (atTime d base) r panel marks excludes t t ⟨item,effect,true⟩ ∧
  ∀ s, s < t → ¬ Felt d (atTime d base) r panel marks excludes s s ⟨item,effect,true⟩

/-- The contact used to test a circumstance as an incidental
cause of joy is distinct from the trial of remembering the item.
Both refer back to the same encounter. -/
structure Test (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (archive : Archive X K) (marks : X → X → K → Prop) (excludes : X → X → Prop)
    (base t : Nat) (item effect x : X) where
  bare : Nat
  solo : Nat
  date : Nat
  token : X
  memory : Memory d r archive marks t date
  link : coupled d o.subject archive marks date x
  response : Responsive d (atTime d base) r panel archive marks excludes t date
    ⟨item,effect,true⟩
  controls : Controls d r panel base bare solo date x token
  copy : ∀ k, archive.code x k → marks x token k
  clear : ¬ veto d o.subject excludes date x
  via : relay d r archive marks date token item
  absent : ¬ f.holds (d.date date) item

variable (s : Test d r panel archive marks excludes base t item effect x)
  (c : Occasion run causes check x a true)

/-- Compare one contribution in the test of the cue with one in
the contemplated act of securing that cue. The calibration of the
second setting is only needed while the circumstance is pictured
on the occasion of remembering the item. At baseline we transfer
absence forward by contraposition. At recall we transfer exercise
forward directly. Neither comparison requires its converse. -/
structure Registration (n : Nat) : Prop where
  switch : ∃ z v,
    apart r (d.date s.date) (d.date base) z (i.idea effect) ∧
    (causes.exerts (run.date c.base) v (j.idea a) →
      r.exerts (d.date base) z (i.idea effect)) ∧
    (RecalledAffect.Image d r marks excludes t n x → r.exerts (d.date s.date) z (i.idea effect) →
      causes.exerts (run.date c.date) v (j.idea a)) ∧
    ApprovalEffort.ready run causes a v c.date ∧
    ¬ ApprovalEffort.bypass run causes a v c.base
  tested : check a
  monitor : ∀ u k, AwareEffort.route c.q c.out (j.idea p.subject) (j.idea u) k →
    ∀ w act, c.q.present (j.idea p.subject) w 0 → c.t.acts w (j.idea p.subject) act →
      (c.m.test act k ↔ causes.exerts w u a)

theorem motive (h : Ground f) (reg : d.Registered r o.subject)
    (earliest : first d r panel marks excludes base t item effect)
    (met : archive.met t item) (seen : archive.met t x)
    (image : RecalledAffect.Image d r marks excludes t n x) (track : Registration s c n) :
    Incidental d r panel marks excludes base s.bare s.solo t s.date x s.token
      ⟨item,effect,true⟩ ∧ c.feels := by
  obtain ⟨_,_,inc⟩ := III.p15 d h reg s.memory seen met s.link s.response earliest.1
    s.controls s.copy s.clear s.via s.absent
  have gain : new (thinking (atTime d base) r panel)
      (thinking (atTime d s.date) r panel) (i.idea effect) := inc.change.2.2
  obtain ⟨z,v,keep,before,now,⟨row,rule,mind,key,rest⟩,closed⟩ := track.switch
  obtain ⟨test,_,req,law,own,acts⟩ := gain.1
  have absent : ¬ r.exerts (d.date base) z (i.idea effect) := by
    intro on
    refine gain.2 ⟨test,(),req,law,own,fun y part => ?_⟩
    by_cases same : y = z
    · exact same.symm ▸ on
    exact keep y same (acts _ part)
  have uses : req z := by
    apply Classical.byContradiction
    intro no
    exact gain.2 ⟨test,(),req,law,own,fun y part =>
      keep y (fun eq => no (eq ▸ part)) (acts _ part)⟩
  refine ⟨inc,⟨⟨a,track.tested,rfl⟩,(),row,rule,mind,?_⟩,?_⟩
  · intro y part
    by_cases same : y = v
    · exact same.symm ▸ now image (acts _ uses)
    exact rest y part same
  rintro ⟨_,_,other,law',firstInput,all⟩
  exact closed ⟨other,law',firstInput,fun mem => absent (before (all v mem)),all⟩

/-- The actual operation in the plan bears an affirmative,
conscious determination of appetite in the sense of III.9. -/
def wants (plan : PromotingAction.Plan X) :=
  ∃ u k, Starts c plan u ∧ plan.turns x true u ∧
    IncidentalDesire.Desire c.q c.nature c.t c.m c.out (j.idea p.subject)
      (j.idea u) k c.view (run.date c.date)

/-- Registration keeps the operation's bodily contribution
active in every alternative left by reflection. The conscious
answer is derived for this route, with no assumption of a
unique cause of the pleasure or of the thought. -/
theorem affirmative (h : Ground g) (reg : run.Registered causes p.subject)
    (track : Registration s c n) (felt : c.feels)
    (ready : PromotingAction.Ready c plan) (begun : Begins c plan) :
    wants c plan := by
  obtain ⟨u,start,turn⟩ := begun
  obtain ⟨k,via,_⟩ := start.2.1
  have active := start.2.2.2.2.2.2.2.1.mpr rfl
  have yes : thinking (atTime run c.date) causes check (j.idea a) := felt.1
  obtain ⟨b,live,same⟩ := (correspondence h ready.need ready.after _).mp yes
  have eq : b = a := by simpa only [j.faithful] using congrArg j.object same
  subst b
  obtain ⟨_,ev⟩ := ready.after.observed a live
  have aware := SupportForImages.awareness h c.op reg start.2.2.2.2.1
    c.view c.dates c.law c.within
  obtain ⟨_,_,_,all⟩ := aware
  refine ⟨u,k,start,turn,via,?_⟩
  intro v matchView
  have current := AwareEffort.onRoute h c.op c.law.returning via (all _ matchView).1.1
  obtain ⟨here,_,act,works,_,_,answer⟩ := current.1
  have exercise := (reg.laws c.date).stable _ a p.includes ev u active v
    ((c.view.same 1 _ _).mp matchView)
  have on := (track.monitor _ _ via _ act here works).mpr exercise
  exact ⟨current,(eq_true on) ▸ answer⟩

/-- The operations enter one forecast only if they are actually
begun on a common occasion. The controls add conditions. In this
reading a positive contribution cannot remove another condition. -/
def issuedAt (run : Trials p Nat) (causes : CausalAccount g) (check : X → Prop)
    (a : X) (day : Nat) (plan : PromotingAction.Plan X) (scene : X → Prop) (u : X) :=
  ∃ y, scene y ∧ ∃ c : Occasion run causes check y a true,
    c.date = day ∧ c.aim ∧ Starts c plan u ∧ plan.turns y true u ∧
      ∃ k, IncidentalDesire.Desire c.q c.nature c.t c.m c.out (j.idea p.subject)
        (j.idea u) k c.view (run.date day)

def supplied (plan : PromotingAction.Plan X) (stock issued : X → Prop) (k : X) :=
  stock k ∨ ∃ u, issued u ∧ plan.key u = k

def gets (plan : PromotingAction.Plan X) (stock : X → Prop) (y : X) :=
  ∃ req, plan.rule y req ∧ ∀ k, req k → stock k

def together (plan : PromotingAction.Plan X) (stock issued scene : X → Prop) :=
  (∀ y, scene y → gets plan (supplied plan stock issued) y) ∧
    ¬ ∀ y, scene y → gets plan stock y

variable {stock : X → Prop} {day : Nat}

/-- Hold the background fixed outside each controlled condition.
The joint forecast builds on the same stock for all operations. -/
def common (plan : PromotingAction.Plan X) (stock : X → Prop) :=
  ∀ u, plan.operations u → ¬ stock (plan.key u) ∧
    ∀ k, k ≠ plan.key u → (stock k ↔ plan.background u k)

theorem adds {scene : X → Prop} (within : scene x) (aim : c.aim)
    (timing : c.date = day) (shared : common plan stock)
    (wish : wants c plan) :
    gets plan (supplied plan stock (issuedAt run causes check a day plan scene)) x ∧ ¬ gets plan stock x := by
  obtain ⟨u,k,acted,turn,want⟩ := wish
  obtain ⟨⟨req,law,enough⟩,critical⟩ := (plan.turnsIff _ _ true).mp turn
  obtain ⟨missing,same⟩ := shared u acted.1
  have on : issuedAt run causes check a day plan scene u := by
    exact ⟨x,within,c,timing,aim,acted,turn,k,by rw [← timing]; exact want⟩
  refine ⟨⟨req,law,fun k mem => ?_⟩,?_⟩
  · by_cases eq : k = plan.key u
    · exact .inr ⟨u,on,eq.symm⟩
    exact .inl ((same k eq).mpr (enough k mem eq))
  rintro ⟨other,valid,all⟩
  exact missing (all _ (critical other valid (fun k mem ne => (same k ne).mp (all k mem))))

/-- A circumstance can require the item itself. Every sufficient
way of restoring this circumstance then contains the conditions
for some way of restoring the item. -/
def requires (plan : PromotingAction.Plan X) (x item : X) :=
  ∀ req, plan.rule x req → ∃ part, plan.rule item part ∧ ∀ k, part k → req k

theorem requiresIff :
    requires plan x item ↔ ∀ stock, gets plan stock x → gets plan stock item := by
  constructor
  · rintro sub _ ⟨req,law,all⟩
    obtain ⟨part,valid,less⟩ := sub req law
    exact ⟨part,valid,fun k mem => all k (less k mem)⟩
  exact fun yes req law => yes req ⟨req,law,fun _ => id⟩

/-- III.36C. Use the same ability as in the incidental pleasure.
An exclusion defeats the image. For a local loss as well, the
corresponding ability has to lose every sufficient route. The
competition hypothesis from III.19 is one way to ensure this. -/
theorem missing {l : Nat} {against : X → X → Prop}
    (h : Ground f) (reg : d.Registered r o.subject)
    (inc : Incidental d r panel marks excludes base s.bare s.solo t s.date x s.token
      ⟨item,effect,true⟩)
    (loss : veto d o.subject against l x)
    (need : requiresBody r o.subject panel)
    (test : TrialsOfPower (atTime d l) r panel) :
    let sad := new (thinking (atTime d l) r panel)
      (thinking (atTime d s.date) r panel) (i.idea effect)
    ¬ RecalledAffect.Image d r marks against t l x ∧
    (sad ↔ ¬ ∃ req, r.rule effect req ∧ ∀ z, req z → r.exerts (d.date l) z effect) ∧
    (PreservingLove.conflicts d r against l x effect → sad) := by
  intro sad
  have hit : panel effect := inc.change.2.1.1.1
  have had : thinking (atTime d s.date) r panel (i.idea effect) := inc.change.2.2.1
  have iff : sad ↔ ¬ ∃ req, r.rule effect req ∧ ∀ z, req z → r.exerts (d.date l) z effect := by
    constructor
    · rintro ⟨_,gone⟩ ⟨req,law,acts⟩
      exact gone ((correspondence h need test _).mpr
        ⟨effect,⟨hit,(),req,law,need _ hit _ law,acts⟩,rfl⟩)
    refine fun no => ⟨had,?_⟩
    intro yes
    obtain ⟨z,⟨_,_,row,rule,_,acts⟩,eq⟩ := (correspondence h need test _).mp yes
    have same : z = effect := by simpa only [i.faithful] using congrArg i.object eq
    subst z
    exact no ⟨row,rule,acts⟩
  refine ⟨fun ⟨_,_,shown⟩ => defeated d h reg loss shown,iff,?_⟩
  intro tight
  apply iff.mpr
  rintro ⟨req,law,acts⟩
  exact PreservingLove.blocked h reg loss tight (r.sufficient _ _ law _ acts)

end ReturningPleasure

open ReturningPleasure

/-- Combine already calibrated motives into a forecast. The physical
derivation of each motive is a separate obligation of III.36. -/
theorem ReturningPleasure.forecast
    (met : archive.met t item) (other : ∃ y, archive.met t y ∧ y ≠ item)
    (recallAll : ∀ y, archive.met t y → RecalledAffect.Image d r marks excludes t n y)
    (ground : Ground g) (registered : run.Registered causes p.subject)
    (a : X) (day : Nat) (plan : PromotingAction.Plan X) (stock : X → Prop)
    (shared : common plan stock)
    (tests : ∀ y, archive.met t y → y ≠ item →
      ∃ (s : ReturningPleasure.Test d r panel archive marks excludes base t item effect y)
        (c : Occasion run causes check y a true),
        c.date = day ∧ c.feels ∧ ReturningPleasure.Registration s c n ∧ PromotingAction.Ready c plan) :
    let issued := issuedAt run causes check a day plan (fun y => archive.met t y ∧ y ≠ item)
    let all := supplied plan stock issued
    (∀ y, archive.met t y → RecalledAffect.Image d r marks excludes t n y) ∧
    (∀ y, archive.met t y → y ≠ item →
      (∃ (c : Occasion run causes check y a true), c.date = day ∧ c.aim ∧ Begins c plan ∧ wants c plan) ∧
      gets plan all y ∧ ¬ gets plan stock y) ∧
    (together plan stock issued (archive.met t) ↔ gets plan all item) ∧
    (∀ y, archive.met t y → y ≠ item → requires plan y item →
      together plan stock issued (archive.met t)) := by
  intro issued all
  have each (y) (seen : archive.met t y) (ne : y ≠ item) :
      (∃ (c : Occasion run causes check y a true), c.date = day ∧ c.aim ∧ Begins c plan ∧ wants c plan) ∧
      gets plan all y ∧ ¬ gets plan stock y := by
    obtain ⟨test,c,time,joy,read,ready⟩ := tests y seen ne
    obtain ⟨aim,start⟩ := III.p28 c plan ground registered joy ready
    have desire := affirmative test c ground registered read joy ready start
    exact ⟨⟨c,time,aim,start,desire⟩,
      adds c (scene := fun z => archive.met t z ∧ z ≠ item) ⟨seen,ne⟩ aim time shared desire⟩
  have iff : together plan stock issued (archive.met t) ↔ gets plan all item := by
    refine ⟨fun pair => pair.1 item met,fun got => ⟨?_,?_⟩⟩
    · intro y seen
      by_cases eq : y = item
      · exact eq.symm ▸ got
      exact (each y seen eq).2.1
    obtain ⟨y,seen,ne⟩ := other
    exact fun before => (each y seen ne).2.2 (before y seen)
  exact ⟨recallAll,each,iff,fun y seen ne sub =>
    iff.mpr (requiresIff.mp sub all (each y seen ne).2.1)⟩

/-- III.36 for a nonempty collection of recorded circumstances.
A common date and purely additive controls let all the separate
attempts work in a single forecast. The item is still a separate
question. It suffices that one detail requires it. -/
theorem p36 (h : Ground f) (reg : d.Registered r o.subject)
    (earliest : ReturningPleasure.first d r panel marks excludes base t item effect)
    (met : archive.met t item) (store : Memory d r archive marks t n)
    (memory : RecalledAffect.Image d r marks excludes t n item)
    (link : coupled d o.subject archive marks n item)
    (clear : ∀ y, archive.met t y → ¬ veto d o.subject excludes n y)
    (other : ∃ y, archive.met t y ∧ y ≠ item)
    (a : X) (day : Nat) (plan : PromotingAction.Plan X) (stock : X → Prop)
    (shared : common plan stock)
    (tests : ∀ y, archive.met t y → y ≠ item →
      ∃ (s : ReturningPleasure.Test d r panel archive marks excludes base t item effect y)
        (c : Occasion d r check y a true),
        c.date = day ∧ ReturningPleasure.Registration s c n ∧ PromotingAction.Ready c plan) :
    let issued := issuedAt d r check a day plan (fun y => archive.met t y ∧ y ≠ item)
    let all := supplied plan stock issued
    (∀ y, archive.met t y → RecalledAffect.Image d r marks excludes t n y) ∧
    (∀ y, archive.met t y → y ≠ item →
      (∃ (c : Occasion d r check y a true), c.date = day ∧ c.aim ∧ Begins c plan ∧ wants c plan) ∧
      gets plan all y ∧ ¬ gets plan stock y) ∧
    (together plan stock issued (archive.met t) ↔ gets plan all item) ∧
    (∀ y, archive.met t y → y ≠ item → requires plan y item →
      together plan stock issued (archive.met t)) := by
  have recallAll (y) (seen : archive.met t y) := companion d h reg store met seen link (clear y seen) memory
  apply ReturningPleasure.forecast (panel := panel) (effect := effect) (base := base)
    met other recallAll h reg a day plan stock shared
  intro y seen ne
  obtain ⟨test,c,time,read,ready⟩ := tests y seen ne
  exact ⟨test,c,time,(motive test c h reg earliest met seen (recallAll y seen) read).2,read,ready⟩

end Ethica.Proofs.III
