import Ethica.Proofs.HarmfulHatred
import Ethica.Proofs.RestoredLove

namespace Ethica.Proofs.IV

open I II III II.ConsequentIdeas III.PromotingAction III.PowerVariation III.HelpfulImage
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HatredExchange III.SelfAppraisal
open III.ApprovalEffort III.ReciprocatedHatred
open SharingUnderstanding JudgingDesire ConsciousValue RationalSources

variable {X A W O Y H S M K P J F B D Z : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {x a : X} {u v : Nat}
  {g : Frame Y H S} {ideas : Ideas g} {other : Observer ideas M}
  {trials : Trials other Nat} {account : CausalAccount g} {tests : Y → Prop}
  {receiver : Circuit trials account tests} {prior now : Nat}

namespace GenerousReply

/-- A menu of means for the exercises lost by the other person.
The rule that would work depends on a fact known to the sender. -/
structure Menu (Y Z : Type) where
  rules : Prop → Story Y Y
  means : Z → Y → Prop

variable (m : Menu Y Z) (old current : Y → Prop)

def works (p : Prop) (z : Z) := serves (m.rules p) old current (m.means z)

def common := ∃ z, works m old current True z ∧ works m old current False z

def canHelp (stock : J → W → F) (question : W → Prop) :=
  ∃ policy : (J → F) → Z, ∀ w, works m old current (question w) (policy (readings stock w))

/-- Choosing a useful response in each circumstance may take
less information than answering the sender's question. -/
theorem policyIff (possible : ∀ p, ∃ z, works m old current p z)
    (stock : J → W → F) (question : W → Prop) :
    canHelp m old current stock question ↔
      common m old current ∨ From stock question := by
  classical
  constructor
  · rintro ⟨policy,good⟩
    by_cases one : common m old current
    · exact .inl one
    right
    refine factor.mpr ⟨fun packet => works m old current True (policy packet),?_⟩
    intro w
    have ok := good w
    apply propext
    constructor
    · intro yes
      refine Classical.byContradiction fun off => ?_
      rw [eq_false off] at ok
      exact one ⟨_,yes,ok⟩
    intro hit
    rw [eq_true hit] at ok
    exact ok
  rintro (⟨z,yes,no⟩|known)
  · refine ⟨fun _ => z,fun w => ?_⟩
    by_cases hit : question w
    · rw [eq_true hit]; exact yes
    rw [eq_false hit]; exact no
  obtain ⟨decode,ok⟩ := factor.mp known
  exact ⟨fun packet => Classical.choose (possible (decode packet)),fun w => by
    rw [← ok w]
    exact Classical.choose_spec (possible (decode (readings stock w)))⟩

/-- The positive command matters to selecting a remedy exactly
when the recipient learns and there is no universal remedy. -/
def makesDifference (lesson : Lesson P J F Prop B D W) (who : P) (on : Bool → Prop) :=
  canHelp m old current (lesson.offered who (on true)) lesson.question ∧
  ¬ canHelp m old current (lesson.offered who (on false)) lesson.question

theorem difference (possible : ∀ p, ∃ z, works m old current p z)
    (lesson : Lesson P J F Prop B D W) (who : P) (on : Bool → Prop) :
    makesDifference m old current lesson who on ↔
      lesson.teaches who on ∧ ¬ common m old current := by
  rw [makesDifference,policyIff m old current possible,policyIff m old current possible]
  exact ⟨fun ⟨ok,no⟩ => ⟨⟨ok.resolve_left (fun yes => no (.inl yes)),
    fun off => no (.inr off)⟩,fun yes => no (.inl yes)⟩,
    fun ⟨⟨ok,no⟩,absent⟩ => ⟨.inr ok,fun bad => bad.elim absent no⟩⟩

/-- III.43 tests the independently chosen means against the
recipient's opposing effort. A usable policy alone cannot settle
this comparison or determine the response to the sender. -/
theorem outcome {L : Type} {y : Y} {aud : Audience L y} {s : Reading aud}
    {hostile terminal : Y → Prop} {p : Prop} {z : Z}
    (test : Restoration s (m.rules p) old current hostile (m.means z) terminal)
    (missing : ∃ e, old e ∧ ¬ current e)
    (bounded : ∃ k, Capacity terminal k) (kind : s.reply.love aud.spectator ())
    (right : works m old current p z) :
    ¬ moreWays terminal old ↔ moreWays hostile (m.means z) :=
  (restored test missing bounded kind).trans (and_iff_left right)

/-- Both parties measure a loss and its reverse with equal
endpoints. These are separate experiments with local names. -/
theorem calibrated {occasion : FavouredBelief.Occasion d r panel x a true}
    (j : Appraisal c occasion u v K)
    (analysis : FiniteAnalysis f (· = c.source a))
    (start : receiver.Trial prior) (finish : receiver.Trial now)
    {y : Y} (hate : (state trials account tests prior now).hate y ())
    {lo hi : Nat} (low : Capacity (mind d r panel u) lo)
    (high : Capacity (mind d r panel v) hi)
    (thenHigh : Capacity (mind trials account tests prior) hi)
    (nowLow : Capacity (mind trials account tests now) lo) :
    DirectValue.improves (atTime trials now) (atTime trials prior) tests ∧
      certain c u v ∧ (state d r panel occasion.base occasion.date).love x () := by
  have bad := HarmfulHatred.loss receiver.ground receiver.need start.power finish.power hate
  have gain := (PerceptualCounts.moreWaysIff low high).mpr
    ((PerceptualCounts.moreWaysIff nowLow thenHigh).mp hate.1)
  have certainGain := (comparison c j.lower j.higher).mpr
    (DirectValue.restored c.ground c.need j.lower.power j.higher.power gain)
  obtain ⟨hit,dep,path⟩ := j.traced analysis
  rw [j.matchLow,j.matchHigh] at gain
  exact ⟨bad.1,certainGain,gain,_,d.represented c.ground c.reg _ _ hit.event,
    c.source a,rfl,hit.event,dep,path⟩

end GenerousReply
open GenerousReply

/-- IV.46. The addressee hates the sender. The sender's action
aims at a good in IV.37 and offers the recipient evidence needed
to select means against the very losses of the hostile episode.
Whether the recipient understands or acts is left open. -/
theorem p46 (names : X → Y) (target : names x = other.subject)
    (distinct : names o.subject ≠ other.subject)
    (start : receiver.Trial prior) (finish : receiver.Trial now)
    (hate : (state trials account tests prior now).hate (names o.subject) ())
    {occasion : FavouredBelief.Occasion d r panel x a true} {plan : Plan X}
    (j : Appraisal c occasion u v K)
    (analysis : FiniteAnalysis f (· = c.source a)) {lo hi : Nat}
    (low : Capacity (mind d r panel u) lo) (high : Capacity (mind d r panel v) hi)
    (thenHigh : Capacity (mind trials account tests prior) hi)
    (nowLow : Capacity (mind trials account tests now) lo)
    (ready : Ready occasion plan) (law : reports c occasion plan)
    (lesson : Lesson P J F Prop B D W) (seat : Y → P)
    (rational : ∀ k, Reason (d.during v) (lesson.stock k))
    (proof : From lesson.stock lesson.question)
    (topic : ∀ w, lesson.question w ↔ r.exerts w (i.idea (c.source a)) (i.idea a))
    (menu : Menu Y Z)
    (possible : ∀ p, ∃ z, works menu (body trials account tests prior)
      (body trials account tests now) p z) :
    let old := body trials account tests prior
    let rest := body trials account tests now
    let who := seat other.subject
    o.subject ≠ x ∧ DirectValue.improves (atTime trials now) (atTime trials prior) tests ∧
    (∃ e, old e ∧ ¬ rest e) ∧
    (state d r panel occasion.base occasion.date).love x () ∧
    Reason (d.during v) lesson.question ∧ occasion.aim ∧
    Starts occasion plan (c.source a) ∧ command occasion (c.source a) ∧
    (makesDifference menu old rest lesson who (plan.forecast x (c.source a)) ↔
      lesson.reaches who ∧ ¬ common menu old rest) := by
  obtain ⟨bad,know,love⟩ := calibrated j analysis start finish hate low high thenHigh nowLow
  obtain ⟨reason,_,_,aim,act,issue,offer⟩ := IV.p37 lesson rational proof topic j know ready law
  refine ⟨fun eq => distinct ((congrArg names eq).trans target),bad,
    receiver.steps (b := false) start finish hate.1,love,reason,aim,act,issue,?_⟩
  exact (difference menu _ _ possible lesson _ _).trans (and_congr (offer _).1 Iff.rfl)

end Ethica.Proofs.IV
