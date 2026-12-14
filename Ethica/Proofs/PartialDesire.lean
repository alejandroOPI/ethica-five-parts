import Ethica.Proofs.LimitedPleasure
import Ethica.Proofs.LimitedPleasureTests
import Ethica.Proofs.PersistentPassionTests

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.HelpfulImage III.ActualEssence III.PursuingImages
open PersistentPassion PassionStrength CounteringAffect LimitedPleasure
open WiderCapacity RationalSources

section
variable {X A W O P E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {l n b h k : Nat} {e y : X}

namespace PartialDesire

/-- Either option supplements the same standing access b. Compare all
perceptions of this body by IV.38, including those outside the panel. -/
def prefers (d : Trials o Nat) (test : X → P → Prop) (b n l : Nat) :=
  increase (menu d b l True) (menu d b n True) o.subject test

theorem union (d : Trials o Nat) (b n : Nat) (z : X) :
    (menu d b n True).bodily o.subject z ↔
      (atTime d b).bodily o.subject z ∨ (atTime d n).bodily o.subject z := by
  constructor
  · rintro ⟨⟨s,rfl | ⟨rfl,_⟩⟩,a,ev,seen,eq⟩
    · exact .inl ⟨(),a,ev,seen,eq⟩
    exact .inr ⟨(),a,ev,seen,eq⟩
  rintro (⟨_,a,ev,seen,eq⟩ | ⟨_,a,ev,seen,eq⟩)
  · exact ⟨⟨b,.inl rfl⟩,a,ev,seen,eq⟩
  exact ⟨⟨n,.inr ⟨rfl,trivial⟩⟩,a,ev,seen,eq⟩

/-- A strict ranking is possible precisely when the added trial
distinguishes two cases the rival cannot. The rival itself then
serves as standing access. No independence of capacities is needed. -/
theorem possibleIff (d : Trials o Nat) (test : X → P → Prop) (sample : P) (n l : Nat) :
    (∃ b, prefers d test b n l) ↔
      ∃ u v, DirectValue.agree (atTime d l) test u v ∧
        ¬ DirectValue.agree (atTime d n) test u v := by
  constructor
  · rintro ⟨b,_,q,known,unknown⟩
    apply Classical.byContradiction
    intro none
    obtain ⟨read,law⟩ := factor.mp known
    apply unknown
    rw [factor,II.UniversalKnowledge.naming _ _ sample]
    intro u v eq
    have same (z) (hit : (menu d b l True).bodily o.subject z) :
        test z u = test z v := congrFun eq ⟨z,hit⟩
    have old : DirectValue.agree (atTime d l) test u v :=
      fun z hit => same z ((union _ _ _ _).mpr (.inr hit))
    have next : DirectValue.agree (atTime d n) test u v :=
      Classical.byContradiction fun no => none ⟨u,v,old,no⟩
    refine (law u).symm.trans ((congrArg read (funext fun j => ?_)).trans (law v))
    rcases (union _ _ _ _).mp j.property with common | fresh
    · exact same _ ((union _ _ _ _).mpr (.inl common))
    exact next _ fresh
  rintro ⟨u,v,old,diff⟩
  have keep (z) (hit : (menu d l l True).bodily o.subject z) :=
    (union d l n z).mpr (.inl (((union d l l z).mp hit).elim id id))
  refine ⟨l,(WiderCapacity.strictIff _ _ _ _ keep sample).mpr
    ⟨u,v,fun z hit => old z (((union _ _ _ _).mp hit).elim id id),?_⟩⟩
  apply Classical.byContradiction
  intro none
  exact diff fun z yes => Classical.byContradiction fun no =>
    none ⟨z,(union _ _ _ _).mpr (.inr yes),no⟩

/-- On the returning route the actual act has one answer to this
test. This rules out a concurrent contrary answer on that wire,
without attributing the same aim to every other effort. -/
theorem noSurrender (c : Circuit d r panel) (on : c.Trial n)
    (active : body d r panel n e) :
    toward c.q c.t c.m c.out (i.idea o.subject) (c.partner e) (d.date n) ∧
    ¬ striving c.q c.t c.m c.out (i.idea o.subject) (d.date n)
      (c.partner e) (c.wire e) False := by
  have yes := (c.response on active.1 true).mpr (iff_of_true active rfl)
  obtain ⟨⟨work,_⟩,answer⟩ := yes _ rfl
  have via := c.via e active.1
  refine ⟨⟨_,_,via,.inl rfl,via.1.2,work⟩,fun no => ?_⟩
  obtain ⟨_,_,_,_,_,measured,_⟩ := work
  rw [measured] at answer no
  exact (answer.2.2.symm.trans no.2.2).mp rfl

/-- Reverse the comparison for sadness. The two calls differ in
sign and recruit the very same operation. -/
theorem both (c : Circuit d r panel) (m : c.Means) (low : c.Trial l) (high : c.Trial n)
    (change : force c l n true e) (key : c.useful m e) :
    c.wants m l n true (m.move (c.wire e)) ∧
    c.wants m n l false (m.move (c.wire e)) := by
  rw [readings c low high] at change
  exact ⟨(c.wantsIff m low high _).mpr ⟨e,change,key,rfl⟩,
    (c.wantsIff m high low _).mpr ⟨e,change,key,rfl⟩⟩

end PartialDesire

open PartialDesire

namespace PartialDesire

/-- The test for this event can vary alone among the events ever
recorded on this body. There is no reference to a choice or ranking. -/
def isolated (d : Trials o Nat) (test : X → P → Prop) (e : X) :=
  ∃ u v, test (i.idea e) u ≠ test (i.idea e) v ∧
    ∀ j z, d.event j o.subject z → z ≠ e → test (i.idea z) u = test (i.idea z) v

theorem strictOption (c : Circuit d r panel) {test : X → P → Prop}
    (free : isolated d test e) (yes : d.event n o.subject e) (no : ¬ d.event l o.subject e) :
    ∃ b, prefers d test b n l := by
  obtain ⟨u,v,diff,fixed⟩ := free
  refine (possibleIff d test u n l).mpr ⟨u,v,?_,fun same => diff (same _
    ⟨(),e,yes,d.represented c.ground c.reg n e yes,rfl⟩)⟩
  rintro _ ⟨_,z,hit,_,rfl⟩
  exact fixed l z hit (fun eq => no (eq ▸ (show d.event l o.subject z from hit)))

/-- Neither the full set of desires nor any other report constant
across the two backgrounds can settle this strict comparison. -/
theorem undecided {test : X → P → Prop}
    (one : ∃ b, prefers d test b n l) (two : ∃ b, prefers d test b l n)
    {R : Type} (report : R) :
    ¬ PartII.Determines (fun _ : Nat => report) (fun b => prefers d test b n l) := by
  obtain ⟨a,win⟩ := one
  obtain ⟨b,lose⟩ := two
  intro decides
  have better := (decides a b rfl).mp win
  obtain ⟨q,yes,no⟩ := lose.2
  exact no (better.1 q yes)

/-- The desire favours the exercise both when gained and when
checked. The exclusion is a consequence of competition for a
resource. It is not stipulated in the plan of the subject. -/
structure Conflict (c : Circuit d r panel) (m : c.Means) (test : X → P → Prop)
    (l n : Nat) (e y : X) : Prop where
  joy : stronger d r panel true l n
  direct : DirectValue.improves (atTime d l) (atTime d n) panel
  part : panel e ∧ ¬ panel y
  blocked : ¬ d.event n o.subject y
  support : toward c.q c.t c.m c.out (i.idea o.subject) (c.partner e) (d.date n)
  refusal : ¬ striving c.q c.t c.m c.out (i.idea o.subject) (d.date n)
    (c.partner e) (c.wire e) False
  maintain : c.wants m l n true (m.move (c.wire e))
  restore : c.wants m n l false (m.move (c.wire e))
  forecast : ∀ setting : Bool, m.plan.forecast e (m.move (c.wire e)) setting ↔
    d.event (if setting then n else l) o.subject e
  helps : ∃ b, prefers d test b n l
  costs : ∃ b, prefers d test b l n
  insufficient : ¬ PartII.Determines
    (fun _ : Nat => (c.wants m l n true, c.wants m n l false))
    (fun b => prefers d test b n l)

end PartialDesire

/-- IV.60. Pool the independently possible responses as in IV.6.
The very same encounter outnumbers the remaining exercises and
sustains the conflict at every delay. Reverse the comparison of
states to obtain the desire arising from sadness. -/
theorem partialDesire60 (s : Series c l true E) (m : c.Means)
    (test : X → P → Prop) (family : Fin (k+1) → X) (distinct : Function.Injective family)
    (pool : s.pools h) (each : ∀ j, s.possible h (family j))
    (bound : ∀ a t, t ≤ h → ∀ j, Fits (body d r panel l) j →
      Fits (body d r (fun z => ¬ panel z) (s.date a t)) j)
    (rest : ∀ a t, t ≤ h → Capacity (body d r (fun z => ¬ panel z) (s.date a t)) k)
    (key : c.useful m (family 0)) (outside : ¬ panel y) (alt : d.event l o.subject y)
    (pressure : crowds r o.subject y (family 0))
    (free : isolated d test (family 0)) (other : isolated d test y) :
    s.dominates (fun z => ¬ panel z) h ∧
    ∃ a, Fits (s.lasting h a) (k+1) ∧ ∀ t, t ≤ h →
      moreWays (body d r (fun z => ¬ panel z) (s.date a t)) (s.lasting h a) ∧
      Conflict c m test l (s.date a t) (family 0) y := by
  obtain ⟨a,last⟩ := s.together pool family each
  have dominant := (IV.p6 s _ (fun _ yes no => no yes) rest pool).mpr ⟨family,each,distinct⟩
  have fit : Fits (s.lasting h a) (k+1) := ⟨family,last,distinct⟩
  refine ⟨dominant,a,fit,fun t le => ?_⟩
  have fewer : ¬ Fits (body d r (fun z => ¬ panel z) (s.date a t)) (k+1) :=
    fun many => Nat.not_succ_le_self _ ((rest a t le).2 _ many)
  have small := mt (bound a t le (k+1)) fewer
  refine ⟨⟨k+1,fit,fewer⟩,?_⟩
  have now := s.tested a t
  have shifts (j) := last j t le
  have wants := both c m s.initial now (shifts 0) key
  rw [readings c s.initial now] at shifts
  have on : body d r panel (s.date a t) (family 0) := (shifts 0).1
  have more : stronger d r panel true l (s.date a t) :=
    ⟨k+1,(thresholds c.ground c.need now.power _).mp
      ⟨family,fun j => (shifts j).1,distinct⟩,mt (thresholds c.ground c.need s.initial.power _).mpr small⟩
  have value := (IV.p41 c.ground c.need s.initial.power now.power more).2.1
  obtain ⟨via,no⟩ := noSurrender c now on
  obtain ⟨_,hit⟩ := now.power.observed _ on
  have incompatible := (excludes pressure).1
  have off : ¬ d.event l o.subject (family 0) := fun ev =>
    incompatible _ ((c.reg.laws l).active _ _ o.includes alt)
      ((c.reg.laws l).active _ _ o.includes ev)
  have stop : ¬ d.event (s.date a t) o.subject y := fun ev =>
    incompatible _ ((c.reg.laws _).active _ _ o.includes ev)
      ((c.reg.laws (s.date a t)).active _ _ o.includes hit)
  have win := strictOption c free (n := s.date a t) hit off
  have lose := strictOption c other alt stop
  refine ⟨more,value,⟨on.1,outside⟩,stop,via,no,wants.1,wants.2,?_,win,lose,undecided win lose _⟩
  have turns := (m.plan.turnsIff _ _ true).mpr key.2
  intro setting
  cases setting
  · exact iff_of_false turns.2 off
  exact iff_of_true turns.1 hit

end

namespace PartialDesireTests

open PartialDesire

open III.HelpfulImageTests
open III.StrengthOfDesireTests (circuit means useful cap4 at2)
open CounteringAffectTests (pressure)
open DirectValueTests (present alive)
open PersistentPassionTests.Rehearsal (series run compared)

theorem six : isolated d present 6 := by
  refine ⟨(true,.recall),(true,.idle),?_,?_⟩
  · simp [present,frame,ideas,live]
  rintro j _ ⟨_,rfl|rfl|rfl|rfl|rfl,_⟩ ne
  all_goals simp_all [present,frame,ideas,live,pattern]

theorem seven : isolated d present 7 := by
  refine ⟨(false,.idle),(false,.fatigue),?_,?_⟩
  · simp [present,frame,ideas,live]
  rintro j _ ⟨_,rfl|rfl|rfl|rfl|rfl,_⟩ ne
  all_goals simp_all [present,frame,ideas,live,pattern]

theorem remaining : Capacity (body d account (fun z => ¬ panel z) 2) 1 := by
  have only (z) (on : body d account (fun z => ¬ panel z) 2 z) : z = 4 := by
    obtain ⟨off,_,req,law,own,all⟩ := on
    change Rule z req at law
    cases law <;> simp [o,pair,panel] at own off
    case touch => exact (by decide : Scene.recall ≠ Scene.encounter) (all 1 (.inl rfl)).2 |>.elim
    case trace => rfl
    case loss => exact (by decide : Scene.recall ≠ Scene.fatigue) (all 1 rfl).2 |>.elim
    all_goals exact (by decide : Scene.recall ≠ Scene.fatigue) (all 1 rfl).2.2 |>.elim
  apply CapacityTests.single 4 _ only
  refine ⟨by unfold panel; decide,(),_,Rule.trace,rfl,?_⟩
  rintro _ rfl
  exact ⟨rfl,.inl rfl⟩

def pairOfActs (j : Fin 2) : Nat := 6 - j.val

theorem sustained (h : Nat) :
    ∃ a, Fits ((series (run h)).lasting h a) 2 ∧
      ∀ t, t ≤ h → Conflict circuit (means false) present 4 ((series (run h)).date a t) 6 7 := by
  have date (a t) (le : t ≤ h) : (series (run h)).date a t = 2 :=
    ite_eq_left (decide_eq_true le)
  have each (j) : (series (run h)).possible h (pairOfActs j) := by
    intro t le
    refine ⟨(),?_⟩
    rw [← Series.result,date _ t le,compared 2 (by decide),at2]
    unfold pairOfActs
    omega
  have inj : Function.Injective pairOfActs := by
    intro j k eq
    unfold pairOfActs at eq
    omega
  have bound (a t) (_ : t ≤ h) (j) (fit : Fits (body d account panel 4) j) :
      Fits (body d account (fun z => ¬ panel z) ((series (run h)).date a t)) j := by
    have eq := Nat.eq_zero_of_le_zero (cap4.2 j fit)
    subst j
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun {_ _} _ => Subsingleton.elim _ _⟩
  have rest (a t) (le : t ≤ h) :
      Capacity (body d account (fun z => ¬ panel z) ((series (run h)).date a t)) 1 :=
    by rw [date a t le]; exact remaining
  obtain ⟨_,a,fit,all⟩ := partialDesire60 (series (run h)) (means false) present
    pairOfActs inj (PersistentPassionTests.Rehearsal.pool h h) each bound rest (useful false _) (y := 7)
    (by unfold panel; decide) LimitedPleasureTests.option (pressure 6 (.inr rfl)) six seven
  exact ⟨a,fit,fun t le => (all t le).2⟩

/-- Keep the very same options, resource conflict, operation and
desires. On living cases only, 5 already settles the question
asked by 7. Even an actual exclusion need not reverse the ranking. -/
theorem redundant :
    crowds account 1 7 6 ∧ d.event 4 1 7 ∧ ¬ d.event 2 1 7 ∧
    circuit.wants (means false) 4 2 true 8 ∧ circuit.wants (means false) 2 4 false 8 ∧
    (∃ b, prefers d alive b 2 4) ∧ ¬ isolated d alive 7 ∧ ¬ ∃ b, prefers d alive b 4 2 := by
  obtain ⟨a,_,all⟩ := sustained 0
  cases a
  have result : Conflict circuit (means false) present 4 2 6 7 := all 0 (by decide)
  have five : (day 2).bodily o.subject 15 :=
    ((day 2).imageIff ground (power 2).reg 15).mpr
      ⟨5,⟨(),rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩,rfl⟩
  have four : (day 2).bodily o.subject 14 :=
    ((day 2).imageIff ground (power 2).reg 14).mpr
      ⟨4,⟨(),rfl,.inr (.inl rfl),.inl rfl⟩,rfl⟩
  have decode (u v : Scene) (same : alive 15 u = alive 15 v) : alive 17 u = alive 17 v := by
    change (true = true ∧ u ≠ Scene.fatigue) = (true = true ∧ v ≠ Scene.fatigue) at same
    change (u = Scene.fatigue) = (v = Scene.fatigue)
    simp at same
    exact propext (by simpa using not_congr same)
  refine ⟨pressure 6 (.inr rfl),LimitedPleasureTests.option,result.blocked,result.maintain,
    result.restore,?_,?_,?_⟩
  · apply strictOption circuit (e := 6)
    · refine ⟨.recall,.idle,?_,?_⟩
      · simp [alive,present,frame,ideas,live]
      rintro j _ ⟨_,rfl|rfl|rfl|rfl|rfl,_⟩ ne
      all_goals simp_all [alive,present,frame,ideas,live,pattern]
    · exact ⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩
    exact fun ev => (by decide : ¬ (Scene.fatigue = Scene.encounter ∨
      Scene.fatigue = Scene.recall)) ev.2.2.2
  · rintro ⟨u,v,diff,fixed⟩
    exact diff (decode u v (fixed 2 5 ⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩
      (by decide)))
  rw [possibleIff d alive .base]
  rintro ⟨u,v,same,diff⟩
  apply diff
  rintro _ ⟨_,z,ev,_,rfl⟩
  obtain ⟨_,rfl|rfl|rfl|rfl|rfl,on⟩ := ev
  · exact (by decide : Scene.fatigue ≠ .encounter) on |>.elim
  · exact same _ four
  · exact decode u v (same _ five)
  · exact (on.2 rfl).elim
  · exact (by decide : ¬ (Scene.fatigue = Scene.encounter ∨ Scene.fatigue = Scene.recall)) on.2 |>.elim

end PartialDesireTests
end Ethica.Proofs.IV
