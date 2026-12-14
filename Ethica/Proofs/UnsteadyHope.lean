import Ethica.Proofs.ChanceSigns
import Ethica.Proofs.DirectValue

namespace Ethica.Proofs.IV
open I II III III.PowerVariation III.HelpfulImage III.RecalledAffect III.DatedAffect
open III.ChanceSigns II.TemporalRecall DirectValue RationalSources

variable {X A W O H R K J B : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
    {marks : X → X → K → Prop} {excludes : X → X → Prop}
    {c : Clock X O} {slot : Phase} {p : Prospects d c slot H}
    {news : H → R} {s : H} {base t n m : Nat} {a : Topic X} {e : X}

namespace UnsteadyHope

/-- A loss concerns the very exercise in question. Ask what
the old exercise added to the perceptions common to both trials. -/
def cost (d : Trials o Nat) (e : X) (n m : Nat) :=
  DirectValue.improves (atTime d m) (atTime d n) (· = e)

theorem costIff (h : Ground f) (need : requiresBody r o.subject panel)
    (first : TrialsOfPower (atTime d n) r panel) (last : TrialsOfPower (atTime d m) r panel)
    (key : panel e) :
    cost d e n m ↔ available d r n e ∧ ¬ available d r m e := by
  have req : requiresBody r o.subject (· = e) := by
    rintro _ rfl
    exact need _ key
  have narrow (j) (test : TrialsOfPower (atTime d j) r panel) :
      TrialsOfPower (atTime d j) r (· = e) := by
    refine ⟨test.reg,?_,?_⟩
    · rintro _ ⟨rfl,active⟩
      exact test.observed _ ⟨key,active⟩
    rintro u _ rfl
    exact test.remove u _ key
  have physical (j) : bodily (atTime d j) r (· = e) e ↔ available d r j e := by
    constructor
    · rintro ⟨_,_,rule,valid,_,on⟩
      exact ⟨rule,valid,on⟩
    rintro ⟨rule,valid,on⟩
    exact ⟨rfl,(),rule,valid,req _ rfl _ valid,on⟩
  rw [cost,directIff h req (narrow _ last) (narrow _ first),← physical,← physical]
  exact ⟨fun ⟨x,change⟩ => (show x = e from change.1.1) ▸ change,fun change => ⟨_,change⟩⟩

/-- A witness from the act of anticipation itself. -/
theorem present (h : Ground f) (need : requiresBody r o.subject panel)
    (initial : TrialsOfPower (atTime d base) r panel)
    (today : TrialsOfPower (atTime d n) r panel)
    (feel : Felt d (atTime d base) r panel marks excludes t n a) :
    panel a.effect ∧ (cost d a.effect base n ↔ a.helps = false) ∧
      (available d r n a.effect ↔ a.helps = true) := by
  have active (j) (key : panel a.effect) :
      bodily (atTime d j) r panel a.effect ↔ available d r j a.effect := by
    constructor
    · rintro ⟨_,_,rule,valid,_,on⟩
      exact ⟨rule,valid,on⟩
    rintro ⟨rule,valid,on⟩
    exact ⟨key,(),rule,valid,need _ key _ valid,on⟩
  have change := feel.2.1
  cases sign : a.helps <;> rw [sign] at change
  · have key := change.1.1
    have on := (active base key).mp change.1
    have off := mt (active n key).mpr change.2
    exact ⟨key,by simp [costIff h need initial today key,on,off],by simp [off]⟩
  have key := change.1.1
  have on := (active n key).mp change.1
  exact ⟨key,by simp [costIff h need initial today key,on],by simp [on]⟩

/-- The scholium. A stock that changes only with the news
cannot yield a decision by any number of II.40 inferences. -/
theorem undecidable (start : anticipation d r panel marks excludes p news s base t n a)
    (stock : J → H → B) (read : ∀ v, news s = news v → ∀ j, stock j s = stock j v) :
    ¬ From stock (p.occurs d a.source) := by
  intro yes
  obtain ⟨decode,rule⟩ := factor.mp yes
  apply (p.question d news s _).mp start.2.2.2
  intro v same
  exact (rule s).symm.trans ((congrArg decode (funext (read v same))).trans (rule v))

/-- A companion fear requires a second image with an unsettled
nonpresent date. A hypothetical absence at the date in question
need not itself be a second imaginative act. -/
def opposite (a : Topic X) : Topic X := {a with helps := false}

theorem companion (h : Ground f) (need : requiresBody r o.subject panel)
    (later : TrialsOfPower (atTime d m) r panel)
    (start : anticipation d r panel marks excludes p news s base t n a)
    (hope : a.helps = true) (distant : date d c m slot ≠ .eq)
    (pictured : Pictured d r marks excludes c t m slot (date d c m slot) a.source) :
    anticipation d r panel marks excludes p news s n t m (opposite a) ↔
      ¬ available d r m a.effect := by
  have rise := start.2.2.1.2
  rw [hope] at rise
  constructor
  · intro fear
    exact fun ⟨req,rule,acts⟩ => fear.2.2.1.2.1.2
      ⟨rise.1.1.1,(),req,rule,need _ rise.1.1.1 req rule,acts⟩
  intro off
  have missing : ¬ bodily (atTime d m) r panel a.effect :=
    fun ⟨_,_,req,rule,_,works⟩ => off ⟨req,rule,works⟩
  refine ⟨distant,pictured,⟨pictured.2.2,⟨rise.1.1,missing⟩,rise.2.1,?_⟩,start.2.2.2⟩
  intro yes
  obtain ⟨y,active,eq⟩ := (correspondence h need later _).mp yes
  have same : y = a.effect := by simpa only [i.faithful,opposite] using congrArg i.object eq
  exact missing (same ▸ active)

/-- Only the initial movement and the actually considered
contrary cases count. No weights or net utility are specified. -/
def withoutLoss (d : Trials o Nat) {c : Clock X O} {slot : Phase}
    (p : Prospects d c slot H) (news : H → R) (s : H) (base n : Nat)
    (a : Topic X) (consider : H → Prop) (act : H → Nat) :=
  ¬ cost d a.effect base n ∧ ∀ v, news s = news v → ¬ p.occurs d a.source v →
    consider v → ¬ cost d a.effect n (act v)

end UnsteadyHope

open UnsteadyHope

/-- IV.47. Compare each acted response with the exercise of
the causal rules on the imagined occasion. Agreement is only
needed for this exercise and these considered alternatives. -/
theorem p47 (h : Ground f) (need : requiresBody r o.subject panel)
    (initial : TrialsOfPower (atTime d base) r panel)
    (today : TrialsOfPower (atTime d n) r panel)
    (start : anticipation d r panel marks excludes p news s base t n a)
    (consider : H → Prop) (act : H → Nat)
    (replay : ∀ v, news s = news v → ¬ p.occurs d a.source v → consider v →
      TrialsOfPower (atTime d (act v)) r panel ∧
      (available d r (act v) a.effect ↔ available d r (p.trial v) a.effect)) :
    ¬ Profiles.Settled news (p.occurs d a.source) s ∧
    ((¬ withoutLoss d p news s base n a consider act) ↔
      a.helps = false ∨ ∃ v, news s = news v ∧ ¬ p.occurs d a.source v ∧
        consider v ∧ ¬ available d r (p.trial v) a.effect) := by
  obtain ⟨key,now,live⟩ := UnsteadyHope.present h need initial today start.2.2.1
  refine ⟨(p.question d news s _).mp start.2.2.2,?_,?_⟩
  · intro bad
    apply Classical.byContradiction
    intro none
    refine bad ⟨fun yes => none (.inl (now.mp yes)),?_⟩
    intro v same off seen yes
    obtain ⟨test,eq⟩ := replay v same off seen
    exact none (.inr ⟨v,same,off,seen,mt eq.mpr ((costIff h need today test key).mp yes).2⟩)
  rintro (fear|⟨v,same,off,seen,no⟩) free
  · exact free.1 (now.mpr fear)
  obtain ⟨test,eq⟩ := replay v same off seen
  apply free.2 v same off seen
  have yes : a.helps = true := by
    cases sign : a.helps
    · exact (free.1 (now.mpr sign)).elim
    rfl
  exact (costIff h need today test key).mpr ⟨live.mpr yes,mt eq.mp no⟩

/-- Full attention is unnecessary. One considered contrary
history suffices if every rule for the exercise needs an input
that is missing there. Even this is unnecessary for fear. -/
theorem UnsteadyHope.byFailure (h : Ground f) (need : requiresBody r o.subject panel)
    (initial : TrialsOfPower (atTime d base) r panel)
    (today : TrialsOfPower (atTime d n) r panel)
    (start : anticipation d r panel marks excludes p news s base t n a)
    (consider : H → Prop) (act : H → Nat)
    (tryOne : a.helps = true → ∃ v, news s = news v ∧ ¬ p.occurs d a.source v ∧
      consider v ∧ TrialsOfPower (atTime d (act v)) r panel ∧
      ∀ req, r.rule a.effect req →
        ∃ z, req z ∧ ¬ r.exerts (d.date (act v)) z a.effect) :
    ¬ withoutLoss d p news s base n a consider act := by
  obtain ⟨key,now,live⟩ := UnsteadyHope.present h need initial today start.2.2.1
  intro clear
  cases sign : a.helps with
  | false => exact clear.1 (now.mpr sign)
  | true =>
    obtain ⟨v,same,off,seen,test,blocked⟩ := tryOne sign
    apply clear.2 v same off seen
    refine (costIff h need today test key).mpr ⟨live.mpr sign,?_⟩
    rintro ⟨req,rule,works⟩
    obtain ⟨z,part,missing⟩ := blocked req rule
    exact missing (works _ part)

end Ethica.Proofs.IV
