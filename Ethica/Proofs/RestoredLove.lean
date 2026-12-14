import Ethica.Proofs.HatredExchange
import Ethica.Proofs.LoveToHate

namespace Ethica.Proofs.III

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ReciprocatedHatred
open SelfAppraisal HatredExchange StrengthOfDesire StrengthOfDesire.Circuit PowerVariation

variable {X F A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {y : X} {u : Audience F y} {l n base prior j p q : Nat}
  {c : Circuit d r panel} {m : c.Means} {s : Reading u}
  {rules : Story X X} {code : u.Y → X}

namespace RestoredLove

/-- The positive experiment of III.43. Compare the smaller
friendly gain with the result of adding the repair. No more
than the original repertoire is available at the terminal trial.
The smaller gain is the proposed comparison without hatred. -/
structure Experiment (c : Circuit d r panel) (m : c.Means) (s : Reading u)
    (code : u.Y → X) (rules : Story X X) (base prior l n j p q : Nat) : Prop where
  incomingLove : ∃ names, (incoming u names).love u.observer.subject ()
  source : evidence s true
  original : (state d r panel prior l).hate (code u.spectator) ()
  old : c.Trial prior
  before : c.Trial base
  first : c.Trial l
  last : c.Trial n
  final : c.Trial j
  ordinary : stronger d r panel true base l
  low : Capacity (mind d r panel l) (u.pictured.body.number (fun _ => False))
  high : Capacity (mind d r panel n) (u.pictured.body.number (shown u.frame u.mark u.feeling))
  direction : extendsPower d r panel true base l
  nested : extendsPower d r panel true l n
  retained : extendsPower d r panel false prior l
  hostile : Capacity (c.wants m prior l false) p
  small : Capacity (c.wants m base l true) p
  large : Capacity (c.wants m base n true) q
  wins : p < q
  still : (state d r panel prior j).cause (code u.spectator) ()
  realization : Restoration s rules (body d r panel prior) (body d r panel l)
    (c.wants m prior l false) (c.wants m base n true) (body d r panel j)
  effective : serves rules (body d r panel prior) (body d r panel l) (c.wants m base n true)

abbrev lovingParts (c : Circuit d r panel) (start stop : Nat) (x : X) (give : X → Prop) :=
  (LoveToHate.parts c start stop give).love x

/-- Remove the person from the explanation of the signs.
Even allowing every proposed friendly response if joy persists,
would the same means still secure this exercise? -/
def credit (s : Reading u) (rules : Story X X) (friendly : X → Prop) (e : X) :=
  ¬ predicts rules (fun v => seeks (u.own.body.change (s.without u.spectator)) ∧ friendly v) e

/-- No double counting, including when the comparison is changed.
A restored exercise already counted in the direct love contributes
nothing new to a union of distinct exercises. -/
theorem adds (direct restored : X → Prop) :
    properPart direct (fun e => direct e ∨ restored e) ↔
      ∃ e, restored e ∧ ¬ direct e := by
  constructor
  · rintro ⟨_,e,hit,no⟩
    exact ⟨e,hit.resolve_left no,no⟩
  rintro ⟨e,hit,no⟩
  exact ⟨fun _ => Or.inl,e,.inr hit,no⟩

namespace Experiment

variable (h : Experiment c m s code rules base prior l n j p q)
include h

theorem recovery {k} (bounded : Capacity (mind d r panel j) k) :
    s.reply.love u.spectator () ∧
    ¬ (state d r panel prior j).hate (code u.spectator) () ∧
    body d r panel j = body d r panel prior := by
  obtain ⟨names,loved⟩ := h.incomingLove
  obtain ⟨back,_,fresh,_,test⟩ :=
    III.p43 (b := true) c m s loved h.source code h.original h.old h.before
      h.first h.last (fun _ => h.ordinary) (fun eq => nomatch eq) h.low h.high
      h.direction h.nested h.hostile h.small h.large
  have cap : Capacity (body d r panel j) k :=
    ⟨(thresholds c.ground c.need h.final.power _).mpr bounded.1,
      fun _ fit => bounded.2 _ ((thresholds c.ground c.need h.final.power _).mp fit)⟩
  have gone := (test rfl rules j h.final ⟨_,cap⟩ h.still h.realization).mpr
    ⟨fresh.mp h.wins,h.effective⟩
  refine ⟨back,gone,?_⟩
  funext e
  apply propext
  refine ⟨h.realization.limit e,fun yes => ?_⟩
  apply Classical.byContradiction
  intro off
  have extra := adjoinMovement cap.1 h.realization.limit yes off
  exact gone ⟨⟨_,(thresholds c.ground c.need h.old.power _).mp extra,
    fun fit => Nat.not_succ_le_self k (bounded.2 _ fit)⟩,h.still⟩

/-- Every route to a previously missing exercise requires work.
The credited person is indispensable to the reply's joy. -/
theorem credited (back : s.reply.love u.spectator ()) {e}
    (lost : HatredExchange.lost d r panel prior l e) :
    predicts rules (deployed s (c.wants m prior l false) (c.wants m base n true)) e ∧
    credit s rules (c.wants m base n true) e := by
  obtain ⟨req,law,all⟩ := h.effective e lost.1 lost.2
  have win := (PerceptualCounts.moreWaysIff h.hostile h.large).mpr h.wins
  refine ⟨⟨req,law,fun v used => ⟨back,win,all v used⟩⟩,?_⟩
  rintro ⟨row,ok,on⟩
  obtain ⟨v,key⟩ := h.realization.work _ lost.1 lost.2 _ ok
  obtain ⟨glad,z,⟨_,need,_⟩,eq⟩ := back
  change z = u.spectator at eq
  subst z
  exact need glad (on v key).1

/-- III.38's test on individual responses, now with the signs
reversed. A recovered exercise is exactly a former negative
request. The other affirmative requests already occurred in the
comparison trial. -/
theorem split (same : body d r panel j = body d r panel prior) (give : X → Prop) (e : X) :
    let x := code u.spectator
    let direct := lovingParts c base l x give
    let total := lovingParts c base j x give
    let relief := lovingParts c l j x give
    (total e ↔ direct e ∨ relief e) ∧ ¬ (direct e ∧ relief e) ∧
    (relief e ↔ lost d r panel prior l e ∧ give e) := by
  intro x direct total relief
  have test {a b} (first : c.Trial a) (last : c.Trial b)
      (cause : (state d r panel a b).cause x ()) :
      lovingParts c a b x give e ↔ body d r panel b e ∧ ¬ body d r panel a e ∧ give e := by
    obtain ⟨z,seen,idea⟩ := cause
    constructor
    · rintro ⟨⟨key,call⟩,_,⟨ok,_⟩,_⟩
      have change := (c.callsIff first last key).mp call
      exact ⟨change.1,change.2,ok⟩
    rintro ⟨yes,no,ok⟩
    exact ⟨⟨yes.1,(c.callsIff first last yes.1).mpr ⟨yes,no⟩⟩,z,⟨ok,seen⟩,idea⟩
  have before : body d r panel base e → body d r panel l e := h.direction _
  have after : body d r panel l e → body d r panel prior e := h.retained _
  unfold total direct relief lost
  rw [test h.before h.final h.still,test h.before h.first h.original.2,
    test h.first h.final h.still,same]
  grind

/-- Suppose instead that ordinary joy is read from the
increment at the report itself. A credited restoration adds
something exactly when the report did not already restore that
part of the old loss. -/
theorem report (same : body d r panel j = body d r panel prior)
    (pictured : (state d r panel l n).cause (code u.spectator) ()) (give : X → Prop) :
    let x := code u.spectator
    let direct := lovingParts c l n x give
    properPart direct (fun e => direct e ∨ lovingParts c l j x give e) ↔
      ∃ e, lost d r panel prior l e ∧ give e ∧ ¬ body d r panel n e := by
  intro x direct
  rw [adds]
  constructor
  · rintro ⟨e,hit,no⟩
    obtain ⟨missing,yes⟩ := (h.split same give e).2.2.mp hit
    obtain ⟨z,seen,link⟩ := pictured
    refine ⟨e,missing,yes,fun live => no ?_⟩
    exact ⟨⟨live.1,(c.callsIff h.first h.last live.1).mpr ⟨live,missing.2⟩⟩,z,⟨yes,seen⟩,link⟩
  rintro ⟨e,missing,yes,off⟩
  refine ⟨e,(h.split same give e).2.2.mpr ⟨missing,yes⟩,?_⟩
  rintro ⟨⟨key,hit⟩,_⟩
  exact off ((c.callsIff h.first h.last key).mp hit).1

end Experiment
end RestoredLove

open RestoredLove

/-- III.44. With a fixed scale and the designated unengaged
comparison, the gain strictly exceeds the direct gain by the full
old loss. Requiring further selective attribution changes the test. -/
theorem p44 (h : Experiment c m s code rules base prior l n j p q)
    {a b z : Nat} (initial : Capacity (mind d r panel base) a)
    (usual : Capacity (mind d r panel l) b) (final : Capacity (mind d r panel j) z) :
    let x := code u.spectator
    s.reply.love u.spectator () ∧ ¬ (state d r panel prior j).hate x () ∧
    (state d r panel base l).love x () ∧ (state d r panel l j).love x () ∧
    (state d r panel base j).love x () ∧
    c.wants m prior l false = c.wants m l j true ∧
    (∀ give, properPart (lovingParts c base l x give) (lovingParts c base j x give) ↔
      ∃ e, lost d r panel prior l e ∧ give e) ∧
    properPart (lovingParts c base l x (credit s rules (c.wants m base n true)))
      (lovingParts c base j x (credit s rules (c.wants m base n true))) ∧
    ∀ scale : Nat → Nat, (∀ i j, i < j → scale i < scale j) →
      scale b - scale a < scale z - scale a ∧
      scale z - scale a = (scale b - scale a) + (scale z - scale b) ∧
      scale z - scale a - (scale z - scale b) = scale b - scale a := by
  intro x
  obtain ⟨back,gone,same⟩ := h.recovery final
  have old : Capacity (mind d r panel prior) z := by
    have transfer (k) : Fits (mind d r panel j) k ↔ Fits (mind d r panel prior) k := by
      rw [mind,mind,← thresholds c.ground c.need h.final.power,
        ← thresholds c.ground c.need h.old.power]
      exact iff_of_eq (congrArg (fun test => Fits test k) same)
    exact ⟨(transfer _).mp final.1,fun k fit => final.2 k ((transfer k).mpr fit)⟩
  have up := (PerceptualCounts.moreWaysIff initial usual).mp h.ordinary
  have down := (PerceptualCounts.moreWaysIff usual old).mp h.original.1
  have strict (give) : properPart (lovingParts c base l x give) (lovingParts c base j x give) ↔
      ∃ e, lost d r panel prior l e ∧ give e := by
    constructor
    · rintro ⟨_,e,yes,no⟩
      have test := h.split same give e
      exact ⟨e,test.2.2.mp ((test.1.mp yes).resolve_left no)⟩
    rintro ⟨e,hit,ok⟩
    have test := h.split same give e
    have relief := test.2.2.mpr ⟨hit,ok⟩
    exact ⟨fun a prev => (h.split same give a).1.mpr (.inl prev),
      e,test.1.mpr (.inr relief),fun old => test.2.1 ⟨old,relief⟩⟩
  refine ⟨back,gone,⟨h.ordinary,h.original.2⟩,
    ⟨(PerceptualCounts.moreWaysIff usual final).mpr down,h.still⟩,
    ⟨(PerceptualCounts.moreWaysIff initial final).mpr (Nat.lt_trans up down),h.still⟩,
    ?_,strict,?_,?_⟩
  · rw [LoveToHate.reverse m h.old h.first]
    funext v
    apply propext
    rw [c.wantsIff m h.first h.old,c.wantsIff m h.first h.final,same]
  · obtain ⟨e,hit⟩ := c.steps (b := false) h.old h.first h.original.1
    exact (strict _).mpr ⟨e,hit,(h.credited back hit).2⟩
  intro scale grows
  have first := grows _ _ up
  have last := grows _ _ down
  omega

end Ethica.Proofs.III
