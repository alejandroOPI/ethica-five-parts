import Ethica.Proofs.Rivalry
import Ethica.Proofs.ForecastRestraint
import Ethica.Proofs.ReciprocatedHatred
import Ethica.Proofs.Withdrawal

namespace Ethica.Proofs.IV

open I II III PartIII PartIII.Affect III.Rivalry III.FavouredBelief III.PromotingAction
open III.ApprovalEffort III.ApprovalEffort.Audience III.SharedPreference
open III.ReciprocatedHatred III.StrengthOfDesire III.ForecastRestraint III.PowerVariation
open III.HelpfulImage

variable {F G X Y S T A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X}

namespace OpposedRivals

/-- Exercise of a claim on x. The parts of any proposed common
exercise must both be realizable whenever it is exercised. -/
def claims (actual : Allotment T Y X) (x : X) : World Y where
  internalTo a b := (∃ s, actual.openTo s b x) ∧ ∀ s, actual.openTo s b x → actual.openTo s a x
  canDestroy a b := ∀ s, actual.openTo s a x → ¬ actual.openTo s b x
  expressesPower a := ∃ s, actual.openTo s a x
  resists a b := ∀ s, actual.openTo s b x → ¬ actual.openTo s a x

theorem contrary (actual : Allotment T Y X) (x : X) : E3P5 (claims actual x) := by
  apply e3p5_of_lifting
  · rintro a b no ⟨⟨s,live⟩,part⟩
    exact no s (part s live) live
  exact fun _ _ _ sub no s yes live => no s yes (sub.2 s live)

/-- An actual joint opportunity need only register as *some*
joint opportunity. No faithfulness about the other options is used. -/
theorem conflict {me rival : Y} {m : Allotment S Y X}
    (actual : Allotment T Y X) (loss : ¬ m.joint me rival x)
    (notice : actual.joint me rival x → m.joint me rival x) :
    ¬ Compatible (claims actual x) me rival ∧ ¬ Compatible (claims actual x) rival me := by
  exact ⟨contrary actual x me rival (fun s mine his => loss (notice ⟨s,mine,his⟩)),
    contrary actual x rival me (fun s his mine => loss (notice ⟨s,mine,his⟩))⟩

/-- The rival must be present to the imagination and have a
live claim which excludes every joint allocation in the picture.
This attribution concerns the possessor, not the object. -/
def grievance (u : Audience F x) (n : III.FavouredBelief.Occasion d r panel x a false)
    (m : Allotment S u.Y X) : V.Context Unit u.Y u.Y where
  joy _ := False
  sadness _ := n.feels
  withIdea _ y := Reading.image u y ∧ (∃ s, m.openTo s y x) ∧
    ∀ s, m.openTo s y x → ¬ m.openTo s u.observer.subject x
  presents := Eq

theorem blame (u : Audience F x) (p : III.FavouredBelief.Occasion d r panel x a true)
    (n : III.FavouredBelief.Occasion d r panel x a false) (m : Allotment S u.Y X)
    (gain : p.feels) (cmp : Comparison u p n m z)
    (held : ∃ s, m.openTo s u.spectator x) :
    (grievance u n m).hate u.spectator () ↔
      ¬ m.joint u.observer.subject u.spectator x ∧ ¬ bypass d r a z n.date := by
  have test := lossIff u p n m gain cmp
  refine ⟨fun yes => test.mp yes.1,fun blocked => ⟨test.mpr blocked,_,?_,rfl⟩⟩
  obtain ⟨picture,_⟩ := u.imitation
  exact ⟨picture,held,fun s rival mine => blocked.1 ⟨s,mine,rival⟩⟩

/-- Translate the speaker and listener between the two reports. -/
structure Address (u : Audience F x) (v : Audience G x) where
  names : u.Y → v.Y
  paul : names u.observer.subject = v.spectator
  peter : names u.spectator = v.observer.subject

/-- The earlier two-count report can fit silent episodes too. -/
structure Message (u : Audience F x) (n : III.FavouredBelief.Occasion d r panel x a false)
    (v : Audience G x) extends Address u v where
  before : thinking (atTime d n.base) r panel (i.idea a) →
    v.pictured.body.number (fun _ => False) = 1
  after : ¬ thinking (atTime d n.date) r panel (i.idea a) →
    v.pictured.body.number (FellowFeeling.shown v.frame v.mark v.feeling) = 0

theorem Message.loss {u : Audience F x} {n : III.FavouredBelief.Occasion d r panel x a false}
    {v : Audience G x} (msg : Message u n v) (decline : n.feels) : avoids v.depicted := by
  apply (v.pictured.body.direction _).2.1.mpr
  rw [msg.before decline.1,msg.after decline.2]
  decide

theorem sent {u : Audience F x} {n : III.FavouredBelief.Occasion d r panel x a false}
    {m : Allotment S u.Y X} {v : Audience G x}
    (msg : Message u n v) (resent : (grievance u n m).hate u.spectator ()) :
    (incoming v (fun y => ∃ b, (grievance u n m).cause b () ∧ msg.names b = y)).hate
      v.observer.subject () := by
  exact ⟨msg.loss resent.1,_,⟨_,resent.2,msg.peter⟩,rfl⟩

/-- A bodily test of passivity in III.59. Updating the subject's
own input does not reproduce the loss. The additional information
test is needed to rule out activity of the negative answer too. -/
theorem passive (n : III.FavouredBelief.Occasion d r panel x a false)
    (c : Circuit d r panel) (before : c.Trial n.base) (later : c.Trial n.date)
    (fall : n.feels) (own : r.exerts (d.date n.date) o.subject a) :
    Withdrawal.replay d r panel n.base n.date a ∧ Withdrawal.broken d r n.base n.date a ∧
    (ActiveLimit.alternatives c n.date a → ¬ ActiveJoy.active c n.date a) := by
  have thought : KindsOfAffect.thoughts d r panel n.base n.date false a := fall
  have shift := thought
  rw [KindsOfAffect.parallelChange c.ground c.need before.power later.power] at shift
  have kept := (Withdrawal.replayIff c.need shift.1).mpr own
  refine ⟨kept,Withdrawal.interruption c before later thought kept,fun ways active => ?_⟩
  rcases III.p59 c before later .pain thought ways active with bad|bad <;> cases bad

/-- III.59 can be applied to another observation of this very
loss. Agreement on physical dates and registration of the same
exercise suffice. The two information states can differ. -/
theorem observed {D : Type} {other : Observer i D} {d' : Trials other Nat}
    {r' : CausalAccount f} {panel' : X → Prop} {s t : Nat}
    (n : III.FavouredBelief.Occasion d r panel x a false)
    (c : Circuit d r panel) (before : c.Trial n.base) (later : c.Trial n.date)
    (fall : n.feels) (observer : Circuit d' r' panel')
    (first : observer.Trial s) (last : observer.Trial t)
    (early : d.date n.base = d'.date s) (late : d.date n.date = d'.date t)
    (check : panel' a) (ways : ActiveLimit.alternatives observer t a) :
    ActiveLimit.refers observer s t a .pain ∧ ¬ ActiveJoy.active observer t a := by
  have change : KindsOfAffect.thoughts d r panel n.base n.date false a := fall
  rw [KindsOfAffect.parallelChange c.ground c.need before.power later.power] at change
  have was : f.holds (d'.date s) a := by
    rw [← early]
    obtain ⟨_,_,hit⟩ := change.1
    exact occurs hit
  have gone : ¬ f.holds (d'.date t) a := by
    rw [← late]
    exact fun yes => change.2 ⟨change.1.1,(),member c.need change.1.1 yes⟩
  have shift : KindsOfAffect.thoughts d' r' panel' s t false a := by
    rw [KindsOfAffect.parallelChange observer.ground observer.need first.power last.power]
    exact ⟨⟨check,(),member observer.need check was⟩,fun ⟨_,_,hit⟩ => gone (occurs hit)⟩
  refine ⟨shift,fun active => ?_⟩
  rcases III.p59 observer first last .pain shift ways active with bad|bad <;> cases bad

/-- The same object is the positive end and the object of
withdrawal. The two proposed settings refer to distinct bookings. -/
def refuses (u : Audience F x) (n : III.FavouredBelief.Occasion d r panel x a false)
    (plan : III.PromotingAction.Plan X) :=
  ∃ op, Starts n plan op ∧ plan.turns x false op ∧ affects u plan op false

theorem injury (u : Audience F x) (joy : reacts true u.depicted)
    (n : III.FavouredBelief.Occasion d r panel x a false)
    (plan : III.PromotingAction.Plan X) (start : Begins n plan) : refuses u n plan := by
  obtain ⟨op,begins,turns⟩ := start
  exact ⟨op,begins,turns,(affectsIff u joy plan op false).mpr ((plan.turnsIff _ _ _).mp turns)⟩

/-- Paul's pleasure uses his own response to the signs, rather
than Peter's pictured disposition. His booking gates those signs. -/
def ownJoy (u : Audience F x) (plan : III.PromotingAction.Plan X) (op : X) (on : Bool) :=
  seeks (u.own.body.change (fun k => u.signs k ∧ plan.forecast x op on))

def revenge (u : Audience F x) (n : III.FavouredBelief.Occasion d r panel x a false)
    (plan : III.PromotingAction.Plan X) :=
  ∃ op, Starts n plan op ∧ plan.turns x false op ∧
    ¬ ownJoy u plan op false ∧ ownJoy u plan op true

theorem retaliates (u : Audience F x) (joy : reacts true u.depicted)
    (n : III.FavouredBelief.Occasion d r panel x a false)
    (plan : III.PromotingAction.Plan X) (start : Begins n plan) : revenge u n plan := by
  obtain ⟨op,begins,turns⟩ := start
  have no : ¬ plan.forecast x op false := turns.1
  have yes : plan.forecast x op true := turns.2
  refine ⟨op,begins,turns,?_,?_⟩
  · have eq : (fun k => u.signs k ∧ plan.forecast x op false) = (fun _ => False) :=
      funext fun _ => propext (iff_false_intro fun hit => no hit.2)
    unfold ownJoy
    rw [eq]
    exact fun hit => Nat.lt_irrefl _ ((u.own.body.direction _).1.mp hit)
  have eq : (fun k => u.signs k ∧ plan.forecast x op true) = u.signs :=
    funext fun _ => propext (and_iff_left yes)
  unfold ownJoy
  rw [eq]
  exact u.copy joy

end OpposedRivals

open OpposedRivals

/-- A local movement, its observed signal and the tested exercise. -/
structure Response {up : Bool} (u : Audience F x)
    (p : III.FavouredBelief.Occasion d r panel x a up)
    (z : X) (site : u.own.body.a.Entity) : Prop where
  only : ApprovalEffort.isolated u.own u.signs site
  link : ApprovalEffort.tracks u site p z
  check : panel a

/-- Test the incoming grievance against the listener's dated actions. -/
structure Hearing {v : Audience G x} (story : Reading v) (memory : Reading.Memory v)
    (acts : List v.Y) : Prop where
  free : story.unearned memory false
  dated : ∀ y ∈ acts, ∃ t, memory.earlier y t
  cover : story.covers acts
  meet : story.refines acts

namespace OpposedRivals

open III.SelfAppraisal III.FellowFeeling

/-- A factive reading of the listener's explanation. Each sign is
explained by a sufficient rule for the observed affection. Every
working rule is eligible, including alternatives to the contact. -/
def fromContact (v : Audience G x) : Reading v where
  story k req := shown v.frame v.mark v.feeling k ∧ v.account.rule v.feeling req
  scene z := v.account.exerts (v.trials.date v.start) z v.feeling
  fits := by
    obtain ⟨_,_,row,law,_,_,on⟩ := v.other
    exact fun _ _ => ⟨fun ⟨_,rule,_⟩ => rule.1, fun yes => ⟨row,⟨yes,law⟩,on⟩⟩

def working (v : Audience G x) (req : v.Y → Prop) :=
  v.account.rule v.feeling req ∧ ∀ z, req z →
    v.account.exerts (v.trials.date v.start) z v.feeling

/-- Take away the speaker. The other active causes of this feeling
still contribute but the feeling is absent. No use of the response,
of the listener's memory, or of a judgment about responsibility. -/
def omission (v : Audience G x) :=
  ∃ w, ¬ v.frame.holds w v.spectator ∧ ¬ v.frame.holds w v.feeling ∧
    ∀ z, v.frame.cause z v.feeling → z ≠ v.spectator →
      v.account.exerts (v.trials.date v.start) z v.feeling → v.account.exerts w z v.feeling

/-- A sufficient explanation independent of all the listener's
remembered deeds. Other explanations may use those deeds. -/
def independent {v : Audience G x} (memory : Reading.Memory v) :=
  ∃ req, working v req ∧ ∀ a t, memory.earlier a t → ¬ req a

variable {v : Audience G x}

theorem required (off : omission v) {req : v.Y → Prop} (on : working v req) :
    req v.spectator := by
  obtain ⟨w,_,absent,rest⟩ := off
  apply Classical.byContradiction
  intro miss
  apply absent
  exact v.account.sufficient _ _ on.1 w (fun z key =>
    rest z (v.account.produces _ _ on.1 z key) (fun eq => miss (eq ▸ key)) (on.2 z key))

theorem unchangedSigns {req : v.Y → Prop} (on : working v req) {a : v.Y} (miss : ¬ req a) :
    (fromContact v).without a = shown v.frame v.mark v.feeling := by
  funext k
  exact propext ⟨fun ⟨_,law,_⟩ => law.1,fun yes =>
    ⟨req,⟨yes,on.1⟩,fun z key => ⟨on.2 z key,fun eq => miss (eq ▸ key)⟩⟩⟩

/-- Exact cost of returning hatred on this reading. A single
working alternative without the speaker preserves every sign. -/
theorem returnIff {names : v.Y → Prop}
    (heard : (incoming v names).hate v.observer.subject ()) :
    (fromContact v).reply.hate v.spectator () ↔
      ∀ req, working v req → req v.spectator := by
  have test := (fromContact v).exactTest (b := false) heard
  refine test.trans ⟨?_,?_⟩
  · intro no req on
    apply Classical.byContradiction
    intro miss
    apply no
    unfold Reading.survives
    rw [unchangedSigns on miss]
    exact heard.1
  intro all live
  obtain ⟨req,⟨_,_,law,on⟩,miss⟩ := (fromContact v).absent live
  exact miss (all req ⟨law.2,on⟩)

theorem unearned {memory : Reading.Memory v} (past : independent memory) :
    (fromContact v).unearned memory false := by
  obtain ⟨req,on,spare⟩ := past
  intro a t was credit
  apply credit.2.2
  rw [unchangedSigns on (spare _ _ was)]
  exact (echo v.like (input := shown v.frame v.mark v.feeling)
    (source := shown v.frame v.mark v.feeling) (fun _ _ => Iff.rfl)).2.1.mpr
      (v.imitation.2.2.1.2.1.mp credit.2.1)

/-- III.40's cover and common refinement follow for every finite
list of remembered acts. The same rule can avoid all of them. -/
theorem hearing {memory : Reading.Memory v} (off : omission v) (past : independent memory)
    {acts : List v.Y} (dated : ∀ a ∈ acts, ∃ t, memory.earlier a t) :
    Hearing (fromContact v) memory acts := by
  have all : ∀ req, (fromContact v).active req → req v.spectator := by
    rintro req ⟨_,_,law,on⟩
    exact required off ⟨law.2,on⟩
  refine ⟨unearned past,dated,fun req active => .inl (all req active),?_⟩
  intro p q left right
  obtain ⟨req,on,spare⟩ := past
  obtain ⟨k,test,law,used⟩ := left
  refine ⟨req,⟨k,test,⟨law.1,on.1⟩,on.2⟩,?_⟩
  intro a mem key
  rcases List.mem_cons.mp mem with rfl|earlier
  · exact ⟨required off (req := p) ⟨law.2,used⟩,all q right⟩
  obtain ⟨t,was⟩ := dated a earlier
  exact (spare _ _ was key).elim

end OpposedRivals

namespace OpposedRivals

variable {D : Type} {listener : Observer i D} {d' : Trials listener Nat}
    {panel' : X → Prop} {a' e z' : X}
    {v : Audience G x}
    {n : III.FavouredBelief.Occasion d r panel x a false}
    {answer : III.FavouredBelief.Occasion d' r panel' x a' false}

/-- A bodily event in the listener requires the speaker's exercise.
One sufficient rule is otherwise ready throughout the sampled trials.
The exercise contributes whenever present and no rule bypasses it. -/
structure Pickup (d' : Trials listener Nat) (r : CausalAccount f) (a e : X) where
  row : X → Prop
  rule : r.rule e row
  required : ∀ req, r.rule e req → req a
  available : ∀ t z, row z → z ≠ a → r.exerts (d'.date t) z e
  active : ∀ t, f.holds (d'.date t) a → r.exerts (d'.date t) a e
  recorded : ∀ t, f.holds (d'.date t) e → d'.event t listener.subject e

namespace Pickup

variable (s : Pickup d' r a e)

include s in
theorem received (h : Ground f) (reg : d'.Registered r listener.subject) (t : Nat) :
    f.holds (d'.date t) a ↔ (d'.during t).sees (i.idea e) := by
  have hit (on : f.holds (d'.date t) a) : IdeaEvents.input r (d'.date t) a e := by
    refine ⟨_,s.rule,s.required _ s.rule,?_⟩
    intro z key
    by_cases eq : z = a
    · subst z; exact s.active t on
    exact s.available t z key eq
  refine ⟨fun on => d'.represented h reg t _ (s.recorded t (occurs (hit on))),?_⟩
  intro seen
  have here := d'.fidelity t e (II.ReflectiveOrder.firstSettlement _ seen _ rfl)
  obtain ⟨req,law,acts⟩ := r.covers _ _ here
  exact r.present _ _ _ (acts a (s.required req law))

include s in
theorem readIff (h : Ground f) (reg : d'.Registered r listener.subject)
    (need : requiresBody r o.subject panel) (check : panel a) {t : Nat}
    (power : TrialsOfPower (atTime d t) r panel) (same : d.date t = d'.date t) :
    thinking (atTime d t) r panel (i.idea a) ↔ (d'.during t).sees (i.idea e) := by
  rw [← s.received h reg t,← same,correspondence h need power]
  constructor
  · rintro ⟨b,⟨_,_,hit⟩,eq⟩
    have iden : b = a := by simpa only [i.faithful] using congrArg i.object eq
    subst b
    exact occurs hit
  exact fun on => ⟨a,⟨check,(),member need check on⟩,rfl⟩

end Pickup

/-- The listener samples the same two dates. The trials of the reply
reproduce the inputs of the observations. Trial order is separate.
One contribution to the listener's thought is sensitive to the
physical record throughout the trials, independently of affect. -/
structure Receipt (n : III.FavouredBelief.Occasion d r panel x a false)
    (answer : III.FavouredBelief.Occasion d' r panel' x a' false) (z' : X) where
  record : X
  pickup : Pickup d' r a record
  same : ∀ t, t = n.base ∨ t = n.date → d.date t = d'.date t
  first : matchesInputs r (d'.date n.base) (d'.date answer.base) record
  last : matchesInputs r (d'.date n.date) (d'.date answer.date) record
  sensor : ∀ t, r.exerts (d'.date t) z' (i.idea a') ↔ f.holds (d'.date t) record

namespace Receipt

variable (msg : Receipt n answer z')

theorem replay (h : Ground f) (reg : d'.Registered r listener.subject)
    {j t : Nat} (same : matchesInputs r (d'.date j) (d'.date t) msg.record) :
    (d'.during j).sees (i.idea msg.record) ↔ r.exerts (d'.date t) z' (i.idea a') := by
  rw [msg.sensor]
  constructor
  · intro seen
    have here := d'.fidelity j _ (II.ReflectiveOrder.firstSettlement _ seen _ rfl)
    obtain ⟨req,law,on⟩ := r.covers _ _ here
    exact r.sufficient _ req law _ (fun z key => (same req law z key).mp (on _ key))
  intro here
  obtain ⟨req,law,on⟩ := r.covers _ _ here
  exact d'.represented h reg _ _ (msg.pickup.recorded j
    (r.sufficient _ req law _ (fun z key => (same req law z key).mpr (on _ key))))

include msg in
/-- The two observations can be checked before any comparison of
dispositions. This also tests replays in which no response changes. -/
theorem supplierIff (h : Ground f) (reg : d'.Registered r listener.subject)
    (check : panel a) (need : requiresBody r o.subject panel)
    (early : TrialsOfPower (atTime d n.base) r panel)
    (late : TrialsOfPower (atTime d n.date) r panel) :
    (r.exerts (d'.date answer.base) z' (i.idea a') ∧
      ¬ r.exerts (d'.date answer.date) z' (i.idea a')) ↔ n.feels := by
  have base := (msg.pickup.readIff h reg need check early (msg.same n.base (.inl rfl))).trans
    (msg.replay h reg msg.first)
  have last := (msg.pickup.readIff h reg need check late (msg.same n.date (.inr rfl))).trans
    (msg.replay h reg msg.last)
  exact (and_congr base (not_congr last)).symm

include msg in
/-- The sign follows from one lost movement. Other movements
are allowed as long as their rules do not use these signs. -/
theorem responseIff (h : Ground f) (reg : d'.Registered r listener.subject)
    (check : panel a) {plan : III.PromotingAction.Plan X} (means : Ready n plan)
    {site : v.own.body.a.Entity} (response : Response v answer z' site) :
    avoids v.response ↔ n.feels := by
  rw [← msg.supplierIff h reg check means.need means.after means.before]
  constructor
  · intro pain
    have gone := ApprovalEffort.movement (up := false) response.only pain
    exact ⟨response.link.1.mpr gone.1,mt response.link.2.mp gone.2⟩
  intro fall
  have yes := response.link.1.mp fall.1
  have no := mt response.link.2.mpr fall.2
  apply (v.own.body.direction _).2.1.mpr
  apply (freshMovement (v.own.body.a.countBody _) (v.own.body.a.countBody _) _).mpr
  · exact ⟨site,yes,no⟩
  exact fun y on => (ApprovalEffort.unchanged response.only y (fun eq => no (eq ▸ on))).mp on

/-- A working rule actually used the speaker's movement and the
listener perceived the event. The second observation is negative. -/
def witnessed :=
  BodilyDispositions.contact d'.event r d'.date n.base listener.subject a msg.record ∧
  IncludesNature f msg.record listener.subject ∧ IncludesNature f msg.record a ∧
  (d'.during n.base).sees (i.idea msg.record) ∧
  ¬ (d'.during n.date).sees (i.idea msg.record)

theorem witnessIff (h : Ground f) (reg : d'.Registered r listener.subject)
    (check : panel a) {plan : III.PromotingAction.Plan X} (means : Ready n plan) :
    msg.witnessed ↔ n.feels := by
  have first := msg.pickup.readIff h reg means.need check means.after
    (msg.same n.base (.inl rfl))
  have last := msg.pickup.readIff h reg means.need check means.before
    (msg.same n.date (.inr rfl))
  constructor
  · rintro ⟨_,_,_,seen,gone⟩
    exact ⟨first.mpr seen,mt last.mp gone⟩
  intro fall
  have seen := first.mp fall.1
  have gone := mt last.mpr fall.2
  have ev := msg.pickup.recorded n.base
    (d'.fidelity _ _ (ReflectiveOrder.firstSettlement _ seen _ rfl))
  have ne : listener.subject ≠ a := by
    intro eq
    obtain ⟨_,_,_,_,here,_⟩ := focused h (d'.during n.date).toActivity
      listener.a3 listener.focus listener.absent
    exact gone ((msg.pickup.received h reg _).mp (eq ▸ here))
  obtain ⟨req,law,own,on⟩ := (reg.laws n.base).active _ _ listener.includes ev
  have hit : BodilyDispositions.contact d'.event r d'.date n.base listener.subject a msg.record :=
    ⟨ev,ne,req,law,own,msg.pickup.required req law,on⟩
  have both := II.p16 h.cognition (BodilyDispositions.physical d'.event r d'.date n.base) hit
  exact ⟨hit,both.1,both.2.1,seen,gone⟩

end Receipt
end OpposedRivals

/-- Remember the carrier types together with their frame. Equality of
these packages transports a dated rule application into the action
account, including both names in their respective roles. -/
structure Perspective where
  carrier : Type
  attributes : Type
  state : Type
  frame : Frame carrier attributes state
  ideas : Ideas frame
  account : CausalAccount frame
  recipient : carrier
  spectator : carrier

def perspective (i : Ideas f) (r : CausalAccount f) (a b : X) : Perspective :=
  ⟨X,A,W,f,i,r,a,b⟩

def localView (u : Audience F x) :=
  perspective u.ideas u.account u.observer.subject u.spectator

/-- A response from b reaches a. At one date, b contributes to
the feeling and the impact rule uses both bodies and the feeling
as three distinct contributors.
The two directions need not be simultaneous. -/
def encounter (r : CausalAccount f) (a b : X) :=
  a ≠ b ∧ ∃ w y e, a ≠ y ∧ IdeaEvents.input r w b y ∧
    ∃ req, r.rule e req ∧ req a ∧ req b ∧ req y ∧ ∀ z, req z → r.exerts w z e

/-- Necessary causal connections for the two contacts of III.27.
Person b contributes to a feeling u. Person a and that feeling
contribute to the impact e. This test drops the trigger, dates,
common rule and any direct contribution of b to e. -/
def indirect (f : Frame X A W) (a b : X) :=
  a ≠ b ∧ ∃ u e, a ≠ u ∧ f.cause b u ∧ f.cause a e ∧ f.cause u e

open BodilyDispositions in
theorem indirectOfContact {a b y u e : X} {ev : Nat → X → X → Prop} {date : Nat → W}
    {j : Nat} (apart : a ≠ b) (other : contact ev r date j b y u)
    (hit : contact ev r date j a u e) : indirect f a b := by
  have cause := physical ev r date j
  exact ⟨apart,u,e,hit.2.1,cause _ _ _ other _ (.inl rfl),
    cause _ _ _ hit _ (.inl rfl),cause _ _ _ hit _ (.inr rfl)⟩

theorem encounterRequirements {a b : X} (h : encounter r a b) :
    indirect f a b ∧ threeInputs r := by
  obtain ⟨apart,w,u,e,away,⟨row,rule,other,_⟩,req,law,own,direct,sign,used⟩ := h
  exact ⟨⟨apart,u,e,away,r.produces _ _ rule _ other,r.produces _ _ law _ own,
    r.produces _ _ law _ sign⟩,
    w,e,req,law,used,a,b,u,own,direct,sign,apart,away,r.external _ _ rule _ other⟩

theorem localEncounter (u : Audience F x) :
    encounter u.account u.observer.subject u.spectator := by
  obtain ⟨_,apart,req,rule,body,part,used⟩ := u.hit
  obtain ⟨_,_,row,law,other,_,acts⟩ := u.other
  exact ⟨u.distinct,_,u.feeling,u.impact,apart,⟨row,law,other,acts⟩,
    req,rule,body,u.partner req rule body part used,part,used⟩

/-- Each equality identifies the frame, interpretation of ideas,
causal account and ordered pair of subjects. The parties may have
different observation types, histories of trials and dates. -/
structure Participants {D : Type} (r : CausalAccount f) (o : Observer i O)
    (other : Observer i D) (u : Audience F x) (v : Audience G x) : Prop where
  left : localView u = perspective i r o.subject other.subject
  right : localView v = perspective i r other.subject o.subject

namespace Participants

variable {D : Type} {other : Observer i D}
    {u : Audience F x} {v : Audience G x}

private def transport {p q : Perspective} (same : p = q) : p.carrier → q.carrier :=
  cast (congrArg Perspective.carrier same)

private theorem move {p q : Perspective} (same : p = q) (role : (s : Perspective) → s.carrier) :
    transport same (role p) = role q := by
  cases same
  rfl

/-- Both perspectives already identify the two participants with
the same bodies. Transport their names through the common carrier. -/
def address (people : Participants r o other u v) : Address u v := by
  let first := transport people.left
  let second := transport people.right.symm
  refine ⟨second ∘ first,?_,?_⟩
  · have e := move people.left Perspective.recipient
    exact (congrArg second e).trans (move people.right.symm Perspective.spectator)
  have e := move people.left Perspective.spectator
  exact (congrArg second e).trans (move people.right.symm Perspective.recipient)

theorem faithful (people : Participants r o other u v) : Function.Injective people.address.names := by
  have inj {A B : Type} (e : A = B) : Function.Injective (cast e) := by
    cases e
    exact fun _ _ eq => eq
  exact (inj (congrArg Perspective.carrier people.right.symm)).comp
    (inj (congrArg Perspective.carrier people.left))

end Participants

private theorem transportEncounter {a b : X} {u : Audience F x}
    (same : localView u = perspective i r a b) : encounter r a b :=
  (congrArg (fun s => encounter s.account s.recipient s.spectator) same).mp (localEncounter u)

theorem Participants.mutual {D : Type} {other : Observer i D}
    {u : Audience F x} {v : Audience G x} (people : Participants r o other u v) :
    encounter r o.subject other.subject ∧ encounter r other.subject o.subject :=
  ⟨transportEncounter people.left,transportEncounter people.right⟩

theorem Participants.distinct {D : Type} {other : Observer i D}
    {u : Audience F x} {v : Audience G x} (people : Participants r o other u v) :
    o.subject ≠ other.subject := people.mutual.1.1

/-- A report-level calculation. Its two operations already use the
same ground and causal account. Local names may still be misassigned. -/
theorem exchangeOfReports
    (u : Audience F x) (p : III.FavouredBelief.Occasion d r panel x a true)
    (n : III.FavouredBelief.Occasion d r panel x a false) (m : Allotment S u.Y X)
    (plans : u.Y → III.PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (enjoys : reacts true u.depicted) (named : identifies u u.names x)
    {site : u.own.body.a.Entity}
    (initial : Response u p z site)
    (path : ApprovalEffort.ready d r a z p.date) (prior : ¬ bypass d r a z p.base)
    (cmp : Comparison u p n m z) (scarce : ¬ m.joint u.observer.subject u.spectator x)
    (held : ∃ s, m.openTo s u.spectator x) (later : ¬ bypass d r a z n.date)
    (mine : Ready p (plans u.observer.subject)) (theirs : Ready n (plans u.spectator))
    {v : Audience G x} (msg : Address u v) (transmit : n.feels → avoids v.depicted)
    (story : Reading v) (memory : Reading.Memory v)
    {acts : List v.Y} (hearing : Hearing story memory acts)
    {D : Type} {o' : Observer i D} {d' : Trials o' Nat} {panel' : X → Prop} {a' z' : X}
    (answer : III.FavouredBelief.Occasion d' r panel' x a' false)
    (reg' : d'.Registered r o'.subject)
    {other : v.own.body.a.Entity} (response : Response v answer z' other)
    (supply : ApprovalEffort.ready d' r a' z' answer.base)
    (single : ¬ bypass d' r a' z' answer.date)
    (access : ∀ y, story.reply.cause (msg.names y) () → Ready answer (plans y)) :
    (episode u u.names).love x () ∧ Begins p (plans u.observer.subject) ∧
    (grievance u n m).hate u.spectator () ∧ story.reply.hate (msg.names u.observer.subject) () ∧
    refuses u n (plans u.spectator) ∧ revenge u answer (plans u.observer.subject) ∧
    ∀ {T : Type} (actual : Allotment T u.Y X),
      (actual.joint u.observer.subject u.spectator x → m.joint u.observer.subject u.spectator x) →
      ¬ Compatible (claims actual x) u.observer.subject u.spectator ∧
      ¬ Compatible (claims actual x) u.spectator u.observer.subject := by
  obtain ⟨only,link,check⟩ := initial
  obtain ⟨free,dated,cover,meet⟩ := hearing
  obtain ⟨isolated,echo,tested⟩ := response
  obtain ⟨love,gain,_,act,fall,_,block⟩ := III.p32 u p n m plans h reg enjoys named
    only link check path prior cmp scarce later mine theirs
  have hated := (blame u p n m gain cmp held).mpr ⟨scarce,later⟩
  have heard : (incoming v (fun y => ∃ b, (grievance u n m).cause b () ∧ msg.names b = y)).hate
      v.observer.subject () := ⟨transmit fall,_,⟨_,hated.2,msg.peter⟩,rfl⟩
  obtain ⟨_,_,reply⟩ := III.p40 story memory heard free dated cover meet
  have namedReply : story.reply.hate (msg.names u.observer.subject) () := msg.paul.symm ▸ reply
  obtain ⟨_,_,_,retaliate⟩ := III.p29 v answer _ h reg' heard.1 isolated echo tested
    supply single (access _ namedReply.2)
  refine ⟨love,act,hated,namedReply,injury u enjoys n _ block,retaliates u enjoys answer _ retaliate,?_⟩
  intro T actual notice
  exact conflict actual ((lossIff u p n m gain cmp).mp fall).1 notice

/-- IV.34. The agents can have different observation types and different
chronologies. Two sampled dates coincide. A bodily observation and
its replay supply the sign of the loss. In this application of
III.40 the listener explains the signs by their actual working rules. -/
theorem p34
    (u : Audience F x) (p : III.FavouredBelief.Occasion d r panel x a true)
    (n : III.FavouredBelief.Occasion d r panel x a false) (m : Allotment S u.Y X)
    (plans : u.Y → III.PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (enjoys : reacts true u.depicted) (named : identifies u u.names x)
    {site : u.own.body.a.Entity}
    (initial : Response u p z site)
    (path : ApprovalEffort.ready d r a z p.date) (prior : ¬ bypass d r a z p.base)
    (cmp : Comparison u p n m z) (scarce : ¬ m.joint u.observer.subject u.spectator x)
    (held : ∃ s, m.openTo s u.spectator x) (later : ¬ bypass d r a z n.date)
    (mine : Ready p (plans u.observer.subject)) (theirs : Ready n (plans u.spectator))
    {v : Audience G x} (memory : Reading.Memory v)
    (off : omission v) (past : independent memory)
    {D : Type} {o' : Observer i D} {d' : Trials o' Nat} {panel' : X → Prop} {a' z' : X}
    (answer : III.FavouredBelief.Occasion d' r panel' x a' false)
    (reg' : d'.Registered r o'.subject)
    {other : v.own.body.a.Entity} (response : Response v answer z' other)
    (supply : ApprovalEffort.ready d' r a' z' answer.base)
    (single : ¬ bypass d' r a' z' answer.date)
    (people : Participants r o o' u v) (msg : Receipt n answer z')
    (access : ∀ y, (fromContact v).reply.cause (people.address.names y) () → Ready answer (plans y)) :
    o.subject ≠ o'.subject ∧ msg.witnessed ∧ (fromContact v).unearned memory false ∧
    (encounter r o.subject o'.subject ∧ encounter r o'.subject o.subject) ∧
    (episode u u.names).love x () ∧ Begins p (plans u.observer.subject) ∧
    (grievance u n m).hate u.spectator () ∧ (fromContact v).reply.hate (people.address.names u.observer.subject) () ∧
    refuses u n (plans u.spectator) ∧ revenge u answer (plans u.observer.subject) ∧
    ∀ {T : Type} (actual : Allotment T u.Y X),
      (actual.joint u.observer.subject u.spectator x → m.joint u.observer.subject u.spectator x) →
      ¬ Compatible (claims actual x) u.observer.subject u.spectator ∧
      ¬ Compatible (claims actual x) u.spectator u.observer.subject := by
  have measured := msg.responseIff h reg' initial.check theirs response
  have transmit (fall : n.feels) : avoids v.depicted :=
    v.imitation.2.2.1.2.1.mp (measured.mpr fall)
  -- The omission test already covers every route. No enumeration
  -- of deeds is needed. Unearnedness still tests every remembered act.
  have result := exchangeOfReports u p n m plans h reg enjoys named initial
    path prior cmp scarce held later mine theirs people.address transmit (fromContact v) memory
    (hearing off past (acts := []) (by simp))
    answer reg' response supply single access
  exact ⟨people.distinct,(msg.witnessIff h reg' initial.check theirs).mpr result.2.2.1.1,
    unearned past,people.mutual,result⟩

end Ethica.Proofs.IV
