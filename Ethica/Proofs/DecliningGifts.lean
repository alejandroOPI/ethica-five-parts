import Ethica.Proofs.SharingUnderstanding
import Ethica.Proofs.UngratefulResponse

namespace Ethica.Proofs.IV

open I II III PartIII Affect II.ConsequentIdeas III.PromotingAction III.PowerVariation
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open III.ApprovalEffort III.ReturnedJoy III.UngratefulResponse
open JudgingDesire ConsciousValue RationalSources SharingUnderstanding

variable {X A W O K P J F B D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {x a : X} {u v : Nat}

namespace DecliningGifts

variable (t : Lesson P J F Prop B D W) (who : P) (price : W → Nat)
  (w : W) (outcome : Bool → Prop)

/-- An offer conditional on the prospect of a sufficient return.
The price here is the joy the giver expects to derive from the
reception. A gift requiring no return has threshold zero. -/
def offers (ask : Nat) (on : Bool) :=
  ∃ s, t.offered who (outcome on) () w = t.offered who (outcome on) () s ∧ ask ≤ price s

def declines (ask : Nat) :=
  offers t who price w outcome ask false ∧ ¬ offers t who price w outcome ask true

/-- The same low appreciation can coexist with two quite
different policies on the giver's side. This is a local test
of the forecast, independent of whether a communication occurs. -/
theorem threshold {other : W} (teach : t.teaches who outcome)
    (same : t.prior who w = t.prior who other)
    (actual : t.question w)
    (meaning : ∀ s, t.question s → price s ≤ price w)
    {ask : Nat} (enough : ask ≤ price other) :
    declines t who price w outcome ask ↔ price w < ask := by
  have off := ((t.test w who outcome).mp teach).1.2
  have old : offers t who price w outcome ask false :=
    ⟨other,by simp [Lesson.offered,off,same],enough⟩
  obtain ⟨read,works⟩ := factor.mp teach.1
  refine ⟨fun no => Nat.lt_of_not_ge fun low => no.2 ⟨w,rfl,low⟩,fun high => ⟨old,?_⟩⟩
  rintro ⟨s,eq,pay⟩
  have yes : t.question w = t.question s := (works w).symm.trans
    ((congrArg read (funext fun _ => eq)).trans (works s))
  exact Nat.not_le_of_gt high (Nat.le_trans pay (meaning s (yes.mp actual)))

/-- No particular optimistic interpretation is required to
show ignorance. Every supported reading of the original signal
admits a contrary valuation. -/
theorem ignorant {other : W} (same : t.prior who w = t.prior who other)
    (higher : price w < price other) (j : Judgment W B Nat)
    (evidence : j.signal = t.prior who) (truePrice : j.reality = price) :
    III.Passive j ∧ CanDoubt j w := by
  have seen : j.signal w = j.signal other := by rw [evidence,same]
  have different : j.reality w ≠ j.reality other := by rw [truePrice]; exact Nat.ne_of_lt higher
  refine ⟨⟨w,other,seen,different⟩,?_⟩
  by_cases hit : j.reality w = j.interpret (j.signal w)
  · exact ⟨_,⟨other,seen.symm,rfl⟩,fun eq => different (hit.trans eq.symm)⟩
  exact ⟨_,⟨w,rfl,rfl⟩,hit⟩

/-- IV.70S. If the only way to retain the giver as a
supplier is to take this help, any viable choice requires
acceptance precisely when there is no replacement. -/
def viable (q : Scope f Nat) (team : X → Prop) (giver receiver : X) (take : Bool) :=
  ∃ group : X → Prop, (∀ z, group z → team z) ∧ group receiver ∧
    III.Sustaining.supplied q group ∧ (group giver → take = true)

theorem necessity {q : Scope f Nat} {team : X → Prop} {giver receiver : X}
    (active : III.Sustaining.supplied q team) (here : team receiver) :
    viable q team giver receiver true ∧
    ((∀ take, viable q team giver receiver take → take = true) ↔
      ¬ AgreeingPower.replacement q team giver receiver) := by
  refine ⟨⟨team,fun _ => id,here,active,fun _ => rfl⟩,?_⟩
  constructor
  · rintro must ⟨group,sub,mem,works⟩
    exact Bool.false_ne_true (must false ⟨group,fun z hit => (sub z hit).1,mem,works,
      fun hit => ((sub _ hit).2 rfl).elim⟩)
  rintro none take ⟨group,sub,mem,works,needs⟩
  apply needs
  exact Classical.byContradiction fun no => none
    ⟨group,fun z hit => ⟨sub z hit,fun eq => no (eq ▸ hit)⟩,mem,works⟩

end DecliningGifts
open DecliningGifts

/-- IV.70, a candid way of declining a conditional offer.
The giver contemplates two *warm* responses to the same deed.
The recipient starts a communication about their own exercise.
The interpretation of this exercise as limiting the return
and the giver's threshold policy are additional. No success
of the communication or necessary ensuing hatred is inferred. -/
theorem decliningGifts {Y M T V H G : Type} {g : Frame Y M T} {l : Ideas g}
    {observer : Observer l V} {trials : Trials observer Nat} {causes : CausalAccount g}
    {checks : Y → Prop} {gift source target op : Y} {aud : Audience H gift}
    {service : Plan Y} (turn : service.turns gift true op)
    (low high : Report G aud) (one : low.code low.deed = service.key op)
    (two : high.code high.deed = service.key op)
    (hopeful : FavouredBelief.Occasion trials causes checks source target true)
    (h : Ground g) (hope : Anticipation hopeful low high)
    (t : Lesson P J F Prop B D W) (who : P) (price : W → Nat)
    (rational : ∀ j, Reason (d.during v) (t.stock j))
    (proof : From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a))
    {occasion : FavouredBelief.Occasion d r panel x a true} {plan : Plan X}
    (j : JudgingDesire.Appraisal c occasion u v K) (known : certain c u v)
    (ready : Ready occasion plan) (law : reports c occasion plan)
    (prior : t.prior who (d.date v) = t.prior who (d.date u))
    (read : PartII.Determines (t.received who) (readings t.stock))
    (actual : price (d.date v) = low.glory service op)
    (expectedReturn : price (d.date u) = high.glory service op)
    (meaning : ∀ w, t.question w → price w ≤ low.glory service op) :
    let outcome := plan.forecast x (c.source a)
    price (d.date v) < price (d.date u) ∧
    moreWays (thinking (atTime trials hopeful.base) causes checks)
      (thinking (atTime trials hopeful.start) causes checks) ∧
    (∀ estimate, estimate.signal = t.prior who → estimate.reality = price →
      III.Passive (estimate : Judgment W B Nat) ∧ CanDoubt estimate (d.date v)) ∧
    Reason (d.during v) t.question ∧ occasion.aim ∧ Starts occasion plan (c.source a) ∧
    command occasion (c.source a) ∧ t.teaches who outcome ∧
    declines t who price (d.date v) outcome (price (d.date u)) ∧
    ∀ ask, ask ≤ price (d.date u) →
      (declines t who price (d.date v) outcome ask ↔ price (d.date v) < ask) := by
  intro outcome
  have rank : price (d.date v) < price (d.date u) := by
    rw [actual,expectedReturn]
    exact (UngratefulResponse.expected hopeful h hope turn one two).1
  have drop := (low.exercise high hope.matched hope.low h hope.need hope.base hope.first
    hope.up hope.down hope.initial hope.final).1.mp hope.wanted
  obtain ⟨sensible,yes,_,aim,start,act,each⟩ :=
    IV.p37 t rational proof topic j known ready law
  have teach := ((each who).2 prior).1 read
  have exactPrice := fun ask (le : ask ≤ price (d.date u)) =>
    threshold t who price (d.date v) outcome teach prior yes
      (fun w hit => by rw [actual]; exact meaning w hit) le
  exact ⟨rank,drop,ignorant t who price _ prior rank,sensible,aim,start,act,teach,
    (exactPrice _ (Nat.le_refl _)).mpr rank,exactPrice⟩

end Ethica.Proofs.IV
