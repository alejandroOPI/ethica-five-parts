import Ethica.Proofs.ReciprocalKindness
import Ethica.Proofs.SelfError

namespace Ethica.Proofs.IV

open I II III PartIII Affect III.FellowFeeling III.ApprovalEffort
open III.ReciprocatedHatred III.SelfAppraisal

namespace PraisedEstimate
open Classical

variable {S B F X : Type} {x : X} {u : Audience F x}

/-- One possible mechanism for *facile*. Each step towards the
heard assessment needs one unit of encouragement and must still
fit the recipient's evidence. Stop at any unsupported step. -/
noncomputable def advance (allowed : Nat → Prop) (praise : Nat) : Nat → Nat → Nat
  | 0, prior => prior
  | budget + 1, prior =>
    if prior < praise ∧ allowed (prior+1) then
      advance allowed praise budget (prior+1)
    else prior

theorem walk (allowed : Nat → Prop) (praise budget prior : Nat) :
    let result := advance allowed praise budget prior
    prior ≤ result ∧ result ≤ prior + budget ∧ result ≤ max prior praise ∧
      (allowed prior → allowed result) ∧
      (prior < result ↔ 0 < budget ∧ prior < praise ∧ allowed (prior+1)) := by
  induction budget generalizing prior with
  | zero => simp [advance,Nat.le_max_left]
  | succ budget ih =>
    intro result
    dsimp only [result]
    rw [advance]
    split
    · rename_i step
      obtain ⟨low,high,cap,ok,_⟩ := ih (prior+1)
      exact ⟨by omega,by omega,by omega,fun _ => ok step.2,
        fun _ => ⟨by omega,step⟩,fun _ => low⟩
    rename_i no
    exact ⟨Nat.le_refl _,by omega,by omega,id,fun bad => (Nat.lt_irrefl _ bad).elim,
      fun hit => (no hit.2).elim⟩

/-- Keep the prior evidence fixed while comparing the effects
of the report. The resulting judgment is supported everywhere,
including histories in which the old answer was mistaken. -/
noncomputable def revise (j : Judgment S B Nat) (praise budget : Nat) :
    Judgment S B Nat where
  signal := j.signal
  reality := j.reality
  interpret v := advance (Candidates j v) praise budget (j.interpret v)
  supported s := by
    obtain ⟨t,same,eq⟩ := (walk (Candidates j (j.signal s)) praise budget
      (SelfError.estimate j s)).2.2.2.1 (SelfError.facts j s).2
    exact ⟨t,same.symm,eq.symm⟩

theorem crosses (j : Judgment S B Nat) (s : S) (accurate : Accurate j s)
    (praise budget : Nat) (high : j.reality s < praise) :
    j.reality s < SelfError.estimate (revise j praise budget) s ↔
      0 < budget ∧ SelfError.possible j s (j.reality s + 1) := by
  change j.reality s <
    advance (Candidates j (j.signal s)) praise budget (j.interpret (j.signal s)) ↔ _
  rw [show j.interpret (j.signal s) = _ from accurate,(walk _ _ _ _).2.2.2.2,
    and_iff_right high]
  rfl

/-- The approving report is sensitive to the perceived affection.
Its value without love is tested separately. -/
def heard (u : Audience F x) (names : u.Y → Prop) (report : Prop → Nat) :=
  report ((incoming u names).love u.observer.subject ())

def glory (story : Reading u) (memory : Reading.Memory u) (act : u.Y) (past : Nat) :=
  credits seeks (owns u.account memory.view (memory.back past) (u.trials.date u.date) act)
    u.response u.own (story.without act)

theorem earned (story : Reading u) (memory : Reading.Memory u)
    {act : u.Y} {past : Nat} (earlier : memory.earlier act past)
    (needed : ∀ req, story.active req → req act)
    {names : u.Y → Prop} (seen : (incoming u names).love u.observer.subject ()) :
    glory story memory act past := by
  obtain ⟨_,_,credit,_⟩ := III.p30 u.ground u.registered earlier.1 earlier.2.1
    u.other u.hit (.inl ⟨rfl,u.recognition⟩) u.later u.clear u.unopposed
    (fun lt => ⟨u.cover lt,u.cover lt⟩) u.detect
    u.bodies u.pictured u.like u.safe u.neutral memory.view memory.dates (memory.back past)
    earlier.2.2.1 earlier.2.2.2 story.story story.scene story.fits
    (fun k test _ req law all => needed req ⟨k,test,law,all⟩)
  exact credit.mpr seen.1

def lift (u : Audience F x) :=
  u.own.body.number u.signs - u.own.body.number (fun _ => False)

/-- Count the increase in exercises only in the context of a
favorable response attributed to one's own deed and an effort
to sustain the image. Opposing demands may consume the gain. -/
noncomputable def allowance (u : Audience F x) (credit effort : Prop) (resistance : Nat) :=
  if credit ∧ effort then lift u - resistance else 0

theorem threshold (j : Judgment S B Nat) (s : S) (accurate : Accurate j s)
    (praise : Nat) (high : j.reality s < praise)
    (u : Audience F x) (credit effort : Prop) (resistance : Nat) :
    j.reality s < SelfError.estimate
      (revise j praise (allowance u credit effort resistance)) s ↔
      (credit ∧ effort) ∧ resistance < lift u ∧ SelfError.possible j s (j.reality s + 1) := by
  rw [crosses j s accurate _ _ high]
  unfold allowance
  split
  · rename_i yes
    rw [and_iff_right yes]
    exact and_congr (by omega) Iff.rfl
  rename_i no
  simp [no]

end PraisedEstimate
open PraisedEstimate

/-- IV.49. The other person's excess over a neutral report
identifies love in the pictured scene. Apply III.41S's appeal
to III.30, then the positive part of III.25. The final step is
a conditional policy of belief revision, not a law of assent. -/
theorem p49 {S B F X A W O : Type} {f : Frame X A W} {i : Ideas f}
    {o : Observer i O} {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
    {x a z : X} {u : Audience F x} {act : u.Y} {past : Nat}
    (story : Reading u) (memory : Reading.Memory u)
    (earlier : memory.earlier act past) (needed : ∀ req, story.active req → req act)
    (names : u.Y → Prop) (report : Prop → Nat) (j : Judgment S B Nat) (s : S)
    (accurate : Accurate j s) (neutral : report False ≤ j.reality s)
    (high : j.reality s < heard u names report)
    (c : FavouredBelief.Occasion d r panel x a true)
    (h : Ground f) (reg : d.Registered r o.subject)
    {site : u.own.body.a.Entity} (only : isolated u.own u.signs site)
    (link : tracks u site c z) (check : panel a)
    (path : ready d r a z c.date) (closed : ¬ bypass d r a z c.base)
    (resistance : Nat) :
    let credit := glory story memory act past
    let result := revise j (heard u names report) (allowance u credit c.aim resistance)
    (incoming u names).love u.observer.subject () ∧ credit ∧
    0 < lift u ∧ c.feels ∧ c.aim ∧
    (j.reality s < SelfError.estimate result s ↔
      resistance < lift u ∧ SelfError.possible j s (j.reality s + 1)) ∧
    (j.reality s < SelfError.estimate result s →
      ¬ ClearAt result s ∧ CanDoubt result s) := by
  intro credit result
  have seen : (incoming u names).love u.observer.subject () := by
    apply Classical.byContradiction
    intro no
    unfold heard at high
    rw [eq_false no] at high
    exact (Nat.not_lt_of_ge neutral) high
  have good := earned story memory earlier needed seen
  have rise : 0 < lift u :=
    Nat.sub_pos_of_lt ((u.own.body.direction _).1.mp (u.copy (up := true) seen.1))
  have feels := (feelsIff u c seen.1 only link check path).mpr closed
  have effort := c.personal h reg feels
  refine ⟨seen,good,rise,feels,effort,(threshold j s accurate _ high u credit c.aim resistance).trans
    (and_iff_right ⟨good,effort⟩),fun more => ?_⟩
  have wrong : SelfError.wrong result s (fun n => j.reality s < n) :=
    fun iff => Nat.lt_irrefl _ (iff.mp more)
  exact (SelfError.errorOpens result s wrong).2

end Ethica.Proofs.IV
