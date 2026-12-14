import Ethica.Proofs.MutualReason
import Ethica.Proofs.CommonContent

namespace Ethica.Proofs.IV

open I II III II.ConsequentIdeas II.UniversalKnowledge II.EssentialKnowledge
open III.PromotingAction III.StrengthOfDesire III.StrengthOfDesire.Circuit
open JudgingDesire ConsciousValue RationalSources

variable {X A W O K P J F G B D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {x a : X} {u v n l base p q : Nat}

namespace SharingUnderstanding

/-- Questions and signals in the forecast may be coarser than
the circumstances of the action. The message is computed from
the instructor's evidence, without consulting the answer. -/
structure Lesson (P J F G B D S : Type) where
  stock : J → S → F
  question : S → G
  prior : P → S → B
  send : P → (J → F) → D

namespace Lesson

variable {S : Type} (t : Lesson P J F G B D S)

def received (who : P) (s : S) :=
  (t.prior who s,t.send who (readings t.stock s))

open Classical in
noncomputable def offered (who : P) (on : Prop) (_ : Unit) (s : S) :=
  (t.prior who s,if on then some (t.send who (readings t.stock s)) else none)

def teaches (who : P) (outcome : Bool → Prop) :=
  From (t.offered who (outcome true)) t.question ∧
    ¬ From (t.offered who (outcome false)) t.question

def reaches (who : P) :=
  PartII.Determines (t.received who) t.question ∧
    ¬ PartII.Determines (t.prior who) t.question

theorem access (sample : S) (who : P) (on : Prop) :
    From (t.offered who on) t.question ↔
      PartII.Determines (t.prior who) t.question ∨
        on ∧ PartII.Determines (t.received who) t.question := by
  rw [factor,naming _ _ sample]
  by_cases go : on
  · constructor
    · intro yes
      exact .inr ⟨go,fun s v eq => yes s v (funext fun _ => by
        simpa [readings,offered,go] using
          (show t.prior who s = t.prior who v ∧
            t.send who (readings t.stock s) = t.send who (readings t.stock v)
            from ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩))⟩
    intro yes s v eq
    have h := congrFun eq ()
    simp [readings,offered,go] at h
    exact yes.elim (fun old => old s v h.1) (fun new => new.2 s v (Prod.ext h.1 h.2))
  constructor
  · intro yes
    exact .inl fun s v eq => yes s v (funext fun _ => by simp [readings,offered,go,eq])
  rintro (old|⟨bad,_⟩) s v eq
  · exact old s v (congrArg Prod.fst (congrFun eq ()))
  exact (go bad).elim

/-- No improvement through a control already bypassed, an
uninformative message or a question already settled. -/
theorem test (sample : S) (who : P) (outcome : Bool → Prop) :
    t.teaches who outcome ↔ (outcome true ∧ ¬ outcome false) ∧ t.reaches who := by
  rw [teaches,t.access sample,t.access sample]
  constructor
  · rintro ⟨old|⟨on,yes⟩,no⟩
    · exact (no (.inl old)).elim
    exact ⟨⟨on,fun off => no (.inr ⟨off,yes⟩)⟩,yes,fun old => no (.inl old)⟩
  rintro ⟨⟨on,off⟩,yes,no⟩
  exact ⟨.inr ⟨on,yes⟩,fun h => h.elim no (fun bad => off bad.1)⟩

/-- Sufficient, even if prior evidence is needed to disambiguate
a message. The receiver need not recover it unaided. -/
theorem transmit (proof : From t.stock t.question) (who : P)
    (read : PartII.Determines (t.received who) (readings t.stock))
    {s z : S} (same : t.prior who s = t.prior who z)
    (changes : t.question s ≠ t.question z) : t.reaches who := by
  obtain ⟨decode,law⟩ := factor.mp proof
  exact ⟨fun a b eq => (law a).symm.trans ((congrArg decode (read a b eq)).trans (law b)),
    fun yes => changes (yes s z same)⟩

/-- II.40 distinguishes a rational use of the packet from the
mere availability of an inference in a projected lesson. -/
theorem learns {X' A' V : Type} {f' : Frame X' A' S} {i' : Ideas f'}
    {student : Observer i' V} {who : P} {outcome : Bool → Prop}
    (yes : t.teaches who outcome)
    (read : ∀ j, Reason student (t.offered who (outcome true) j)) :
    Reason student t.question := origin read yes.1

/-- IV.36 obstructs one reading of "greater". A question asking
only which divine content these minds have cannot distinguish
them, however much their access to other facts may vary. -/
theorem fixed (lesson : Lesson P J F (X → A → Prop) B D S)
    {people : S → Observer i O} {accounts : S → CausalAccount f} {bodies : S → X}
    (h : Ground f) (prod : Production f)
    (ev : ∀ s, BodyEvidence (people s) prod (accounts s) (bodies s) K)
    (topic : ∀ s, lesson.question s = understood (people s)) (who : P) :
    ¬ lesson.reaches who := by
  obtain ⟨_,_,_,_,⟨_,all⟩,_⟩ := IV.p36 h prod ev
  exact fun yes => yes.2 fun s z _ =>
    ((topic s).trans (all s).2.2.2).trans ((topic z).trans (all z).2.2.2).symm

end Lesson

/-- IV.35's comparison of the same two providers yields the
same question for both partners even with different repertoires. -/
theorem sameJudgment {e : W → (X → Prop) → Prop} {y b : X}
    {s : Scope f Nat}
    (good : ∀ w, MutualReason.organized s (e w))
    (share : ∀ w, MutualReason.common (e w) x y a b) :
    (fun w => MutualReason.better s (e w) x a b) =
      fun w => MutualReason.better s (e w) y a b := by
  funext w
  apply propext
  exact ⟨fun yes => (MutualReason.carry (good w) (share w) yes).1,
    fun yes => (MutualReason.carry (good w)
      (fun g ok diff => (share w g ok diff).symm) yes).1⟩

variable {S : Type} (t : Lesson P J F G B D S)

/-- Count only proposed means whose exercise is accompanied by
a conscious demand and whose forecast makes the very same
question newly answerable for every intended recipient. -/
def instructs (c : Circuit d r panel) (m : c.Means) (base n : Nat) (z : X) :=
  ∃ e, panel e ∧ m.move (c.wire e) = z ∧ c.calls base n true e ∧
    m.plan.operations z ∧ ∀ who, t.teaches who (m.plan.forecast e z)

theorem means [Nonempty P] (sample : S) (all : ∀ who, t.reaches who)
    (m : c.Means) (base n : Nat) :
    instructs t c m base n = c.wants m base n true := by
  funext z
  apply propext
  constructor
  · rintro ⟨e,check,eq,call,op,yes⟩
    obtain ⟨who⟩ := ‹Nonempty P›
    exact ⟨e,check,eq,call,op,((t.test sample who _).mp (yes who)).1⟩
  rintro ⟨e,check,eq,call,op,key⟩
  exact ⟨e,check,eq,call,op,fun who => (t.test sample who _).mpr ⟨key,all who⟩⟩

def manifestation (c : Circuit d r panel) (base n : Nat) (e : X) :=
  panel e ∧ c.calls base n true e ∧ (d.during n).sees (i.idea e) ∧
    recover (graph i (i.idea e)) = understood o

theorem shows (ev : BodyEvidence o c.p r o.subject K)
    (before : c.Trial base) (now : c.Trial n)
    (e : X) (check : panel e) (call : c.calls base n true e) :
    manifestation c base n e := by
  obtain ⟨_,event⟩ := now.power.observed _ ((c.callsIff before now check).mp call).1
  obtain ⟨_,_,_,_,_,all⟩ := II.p47 c.ground c.p i
  obtain ⟨_,_,_,_,read,_⟩ := all ev
  exact ⟨check,call,d.represented c.ground c.reg n e event,
    (recovered c.ground c.p i _).trans ((uniform c.ground c.p i _ _).trans read)⟩

/-- Degree in IV.37, via the alternative proof's appeal to III.37.
What can increase is the exercise of understanding. The profile
recovered by two distinct exercises remains identical. -/
theorem degree [Nonempty P] (sample : S) (all : ∀ who, t.reaches who)
    (m : c.Means) (ev : BodyEvidence o c.p r o.subject K)
    (before : c.Trial base) (first : c.Trial l) (last : c.Trial n)
    (initial : stronger d r panel true base l) (increase : stronger d r panel true l n)
    (direction : Circuit.extendsPower d r panel true base l) (nested : Circuit.extendsPower d r panel true l n)
    (small : Capacity (instructs t c m base l) p) (large : Capacity (instructs t c m base n) q) :
    (∃ e, manifestation c base l e) ∧
    (∃ e, manifestation c base n e ∧ ¬ manifestation c base l e) ∧
    p ≤ q ∧ (p < q ↔ c.fresh m base l n true) := by
  rw [means t sample all] at small large
  obtain ⟨⟨e,check,old⟩,⟨z,test,new,no⟩,le,iff,_⟩ :=
    III.p37 c m before first last initial increase direction nested small large
  exact ⟨⟨e,shows ev before first e check old⟩,
    ⟨z,shows ev before last z test new,fun prior => no prior.2.1⟩,le,iff⟩

end SharingUnderstanding
open SharingUnderstanding

/-- IV.37. The question concerns the very contribution to
thought in IV.19. The agent has a rational route to that answer.
IV.19 supplies an actual bodily attempt. Interpreting the
opportunity as one to send evidence remains a forecast. -/
theorem p37 (t : Lesson P J F Prop B D W)
    (rational : ∀ j, Reason (d.during v) (t.stock j))
    (proof : From t.stock t.question)
    (topic : ∀ w, t.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a))
    {occasion : FavouredBelief.Occasion d r panel x a true} {plan : Plan X}
    (j : JudgingDesire.Appraisal c occasion u v K) (known : certain c u v)
    (ready : Ready occasion plan) (law : reports c occasion plan) :
    Reason (d.during v) t.question ∧ t.question (d.date v) ∧ ¬ t.question (d.date u) ∧
    occasion.aim ∧ Starts occasion plan (c.source a) ∧ command occasion (c.source a) ∧
    ∀ who, (t.teaches who (plan.forecast x (c.source a)) ↔ t.reaches who) ∧
      (t.prior who (d.date v) = t.prior who (d.date u) →
        (PartII.Determines (t.received who) (readings t.stock) →
          t.teaches who (plan.forecast x (c.source a))) ∧
        (t.teaches who (plan.forecast x (c.source a)) →
          t.send who (readings t.stock (d.date v)) ≠ t.send who (readings t.stock (d.date u)))) := by
  obtain ⟨_,ref,aim,action,turn,issued⟩ := IV.p19 j known ready law
  obtain ⟨⟨req,_,member,active⟩,off,_⟩ := ref.2.2.2.2.2.1
  have on := (topic _).mpr (active _ member)
  have no := mt (topic _).mp off
  have change : t.question (d.date v) ≠ t.question (d.date u) := fun eq => no (eq.mp on)
  refine ⟨origin rational proof,on,no,aim,action,issued,fun who => ?_⟩
  have yes := (t.test (d.date v) who (plan.forecast x (c.source a))).trans (and_iff_right turn)
  exact ⟨yes,fun same => ⟨fun read => yes.mpr (t.transmit proof who read same change),
    fun taught eq => change ((yes.mp taught).1 _ _ (Prod.ext same eq))⟩⟩

end Ethica.Proofs.IV
