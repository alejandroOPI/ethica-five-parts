import Ethica.Proofs.HarmfulHatred
import Ethica.Proofs.CertainValue
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.IV

open I II III PartIII PartIII.Affect II.ConsequentIdeas III.PowerVariation III.HelpfulImage
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PromotingAction III.ApprovalEffort
open III.ActualEssence JudgingDesire ConsciousValue SharingUnderstanding RationalSources

variable {X A W O F J T B D G P K Z : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {x a z y : X} {u v n : Nat}

namespace PityAndAid

/-- The forecast concerns either providing an opportunity or
removing the obstacle to the same opportunity. -/
def access (t : Lesson P J G Prop B D W) (who : P) (on : Prop) :=
  From (t.offered who on) t.question

/-- IV.37 alone, without a display of suffering. The comparison
is held fixed independently of what moved the spectator. -/
theorem unprompted {q : FavouredBelief.Occasion d r panel y a true} {plan : Plan X}
    (j : Appraisal c q u v K) (known : certain c u v)
    (ready : Ready q plan) (law : reports c q plan)
    (t : Lesson P J G Prop B D W) (who : P)
    (reason : ∀ k, Reason (d.during v) (t.stock k)) (derive : From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a)) :
    Reason (d.during v) t.question ∧ q.aim ∧ Starts q plan (c.source a) ∧
    command q (c.source a) ∧
    ∀ relief : Prop, access t who (plan.forecast y (c.source a) true ∨ relief) ↔
      access t who (plan.forecast y (c.source a) true) := by
  obtain ⟨clear,_,_,aim,go,act,_⟩ := IV.p37 t reason derive topic j known ready law
  have yes := ((plan.turnsIff y (c.source a) true).mpr (ready.forecast _ go.1)).1
  exact ⟨clear,aim,go,act,fun _ => by rw [or_iff_left_of_imp (fun _ => yes)]⟩

/-- IV.27. A selection using only the readings must supply
effective help in each case where some option would work. -/
def helps (info : W → G) (good : Z → W → Prop) :=
  ∃ choose : G → Z, ∀ w, (∃ z, good z w) → good (choose (info w)) w

theorem enough [Nonempty Z] (info : W → G) (good : Z → W → Prop) :
    helps info good ↔ ∀ w, ∃ z, ∀ v, info w = info v → (∃ a, good a v) → good z v := by
  classical
  constructor
  · rintro ⟨choose,law⟩ w
    exact ⟨choose (info w),fun v eq possible => eq.symm ▸ law v possible⟩
  intro sufficient
  have get (key : G) : ∃ z, ∀ v, key = info v → (∃ a, good a v) → good z v := by
    by_cases hit : ∃ w, key = info w
    · obtain ⟨w,rfl⟩ := hit
      exact sufficient w
    exact ⟨Classical.choice (inferInstance : Nonempty Z),fun v same => (hit ⟨v,same⟩).elim⟩
  exact ⟨fun key => Classical.choose (get key),fun w =>
    Classical.choose_spec (get (info w)) w rfl⟩

theorem noAddedHelp [Nonempty Z] (stock : J → W → G) (good : Z → W → Prop)
    (judged : ∀ z, From stock (good z)) (tears : W → T) :
    helps (readings stock) good ∧
      (helps (fun w => (readings stock w,tears w)) good ↔ helps (readings stock) good) := by
  have same (z : Z) (w v : W) (eq : readings stock w = readings stock v) :
      good z w = good z v := by
    obtain ⟨decode,law⟩ := factor.mp (judged z)
    exact (law w).symm.trans ((congrArg decode eq).trans (law v))
  have can : helps (readings stock) good := by
    apply (enough _ _).mpr
    intro w
    by_cases possible : ∃ z, good z w
    · obtain ⟨z,yes⟩ := possible
      exact ⟨z,fun v eq _ => (same z w v eq).mp yes⟩
    exact ⟨Classical.choice (inferInstance : Nonempty Z),fun v eq ⟨z,on⟩ =>
      (possible ⟨z,(same z w v eq).mpr on⟩).elim⟩
  exact ⟨can,fun _ => can,fun ⟨choose,law⟩ => ⟨fun pair => choose pair.1,law⟩⟩

/-- IV.27's test for a beneficial contributor to a fixed end
meets the requirement for a whole menu of candidates. -/
theorem assessed {Act L R : Type} {p : Production f} {t : History f W Act}
    {m : Mechanism f Act L Prop} {s : Scope f Nat} {out : Output X L Prop}
    {facts : W → F} {self : W → R} {keys : L → Prop}
    {verdict : Prop → (L → Prop) → Prop} {stock : J → W → G}
    (h : Ground f) (op : Operation p t m)
    (proof : From stock facts) (panelTest : ReasonEnd.Panel o s t m out self facts keys)
    (more : ReasonEnd.monotone keys verdict) (e : Prop) (tears : W → T) :
    let good (z : X) := CertainValue.appraisal t m (i.idea o.subject) z verdict e
      (fun _ _ => False) false
    helps (readings stock) good ∧
      (helps (fun w => (readings stock w,tears w)) good ↔ helps (readings stock) good) := by
  letI : Nonempty X := ⟨o.subject⟩
  exact noAddedHelp stock _ (fun z => CertainValue.derived (adverse := false) (danger := fun _ _ => False) h op proof panelTest more
    (fun bad => nomatch bad) z e) tears

/-- IV.50C on a judged occasion. Resisting the incident that
brings on the loss does not entail suppressing every sign of it. -/
theorem resist {q : FavouredBelief.Occasion d r panel x a false} {plan : Plan X}
    (j : Appraisal c q q.date q.base K)
    (sad : moreWays (mind d r panel q.date) (mind d r panel q.base))
    (ready : Ready q plan) (law : reports c q plan) :
    q.aim ∧ Starts q plan (c.source a) ∧ plan.turns x false (c.source a) ∧
    command q (c.source a) := by
  have known := (comparison c j.lower j.higher).mpr
    (DirectValue.restored c.ground c.need j.lower.power j.higher.power sad)
  exact (IV.p19 j known ready law).2.2

end PityAndAid
open PityAndAid

/-- IV.50. The image concerns an incident affecting the spectator.
The negative forecast removes that incident. The positive one
offers help by teaching. In the comparison either route opens
the same opportunity. This is an assumption about the end. -/
theorem pityAndAid {q : FavouredBelief.Occasion d r panel x a false}
    {help : FavouredBelief.Occasion d r panel y a true} {plan offer : Plan X}
    (aud : Audience F x) (distress : avoids aud.depicted) {site : aud.own.body.a.Entity}
    (only : ApprovalEffort.isolated aud.own aud.signs site) (link : tracks aud site q z)
    (key : panel a) (path : ApprovalEffort.ready d r a z q.base)
    (closed : ¬ bypass d r a z q.date) (withdraw : Ready q plan)
    (j : Appraisal c help q.date q.base K) (small : Capacity (mind d r panel q.date) n)
    (kept : ∀ k, mind d r panel q.date k → mind d r panel q.base k)
    (supply : Ready help offer) (law : reports c help offer)
    (t : Lesson P J G Prop B D W) (who : aud.Y → P)
    (reason : ∀ k, Reason (d.during q.base) (t.stock k)) (derive : From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a)) :
    let student := who aud.spectator
    let opens := offer.forecast y (c.source a) true
    avoids aud.response ∧ q.feels ∧
    DirectValue.improves (atTime d q.date) (atTime d q.base) panel ∧
    q.aim ∧ (∃ op, Starts q plan op ∧ plan.turns x false op ∧
      (PityAndAid.access t student (opens ∨ ¬ plan.forecast x op false) ↔ PityAndAid.access t student opens)) ∧
    Reason (d.during q.base) t.question ∧ help.aim ∧
    Starts help offer (c.source a) ∧ command help (c.source a) ∧
    (t.teaches student (offer.forecast y (c.source a)) ↔ t.reaches student) := by
  obtain ⟨echo,loss,aim,op,started,turn⟩ :=
    III.p29 aud q plan c.ground c.reg distress only link key path closed withdraw
  have shift : new (mind d r panel q.date) (mind d r panel q.base) (i.idea a) := loss
  have sad : moreWays (mind d r panel q.date) (mind d r panel q.base) :=
    ⟨n+1,adjoinMovement small.1 kept shift.1 shift.2,
      fun yes => Nat.not_succ_le_self n (small.2 _ yes)⟩
  obtain ⟨body,bad,_⟩ := IV.p41 c.ground c.need j.lower.power j.higher.power sad
  have known := (comparison c j.lower j.higher).mpr body
  obtain ⟨clear,want,movement,issued,extra⟩ :=
    unprompted j known supply law t (who aud.spectator) reason derive topic
  have offered := ((offer.turnsIff y _ true).mpr (supply.forecast _ movement.1))
  exact ⟨echo,loss,bad,aim,⟨op,started,turn,extra _⟩,clear,want,movement,issued,
    (t.test (d.date q.base) _ _).trans (and_iff_right offered)⟩

end Ethica.Proofs.IV
