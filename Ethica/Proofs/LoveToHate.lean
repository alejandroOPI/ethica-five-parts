import Ethica.Proofs.StrengthOfDesire
import Ethica.Proofs.SoughtRelief

namespace Ethica.Proofs.III

open I II PartII PowerVariation HelpfulImage HinderingImage ImaginedAffection
open StrengthOfDesire StrengthOfDesire.Circuit

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {base prior last : Nat} {x : X} (c : Circuit d r panel)

namespace LoveToHate

/-- The baseline is the unengaged history. After love we hold
the final confrontation fixed and vary the earlier repertoire.
The model excludes compensating additions at the confrontation.
It does not stipulate which losses or efforts occurred. -/
structure Phases (base prior last : Nat) (x : X) : Prop where
  neutral : c.Trial base
  former : c.Trial prior
  final : c.Trial last
  images : ∃ t e excludes, Imagery.presents d o.subject (signature i) excludes t e prior x ∧
    Imagery.presents d o.subject (signature i) excludes t e last x
  thenFinite : ImaginedAffection.DetectsOmissions d o.subject prior ∧
    FiniteAnalysis f (d.event prior o.subject)
  nowFinite : ImaginedAffection.DetectsOmissions d o.subject last ∧
    FiniteAnalysis f (d.event last o.subject)
  increase : stronger d r panel true base prior
  intact : extendsPower d r panel true base prior
  bounded : ∃ k, Capacity (body d r panel last) k
  remaining : ∀ a, body d r panel last a → body d r panel prior a
  ordinary : ∃ a, body d r panel base a ∧
    ∃ budget : Resource r o.subject a, competes d budget last x
  conflict : ∀ a, body d r panel prior a → ¬ body d r panel base a →
    ∃ budget : Resource r o.subject a, competes d budget last x

namespace Phases

variable {c} (s : Phases c base prior last x)

include s

theorem blocked {a : X} {budget : Resource r o.subject a}
    (tight : competes d budget last x) : ¬ body d r panel last a := by
  obtain ⟨_,_,_,_,pic⟩ := s.images
  obtain ⟨z,_,_,_,act,has,_⟩ :=
    imaginedAffection d c.ground c.reg pic s.nowFinite.1 s.nowFinite.2
  obtain ⟨_,_,own,uses⟩ := act.input
  rintro ⟨_,_,req,rule,_,acts⟩
  obtain ⟨y,key,over⟩ := tight z act.event has req rule
  exact Nat.not_le_of_gt over (budget.joint _ _ y (uses _ own) (acts _ key))

theorem depleted : extendsPower d r panel true last base := by
  intro a present
  apply Classical.byContradiction
  intro no
  obtain ⟨budget,cost⟩ := s.conflict a (s.remaining _ present) no
  exact s.blocked cost present

theorem injury : stronger d r panel true last base := by
  obtain ⟨a,live,budget,cost⟩ := s.ordinary
  obtain ⟨k,count⟩ := s.bounded
  have strict : moreWays (body d r panel last) (body d r panel base) :=
    ⟨k+1,adjoinMovement count.1 s.depleted live (s.blocked cost),
      fun fits => Nat.not_succ_le_self _ (count.2 _ fits)⟩
  change moreWays (mind d r panel last) (mind d r panel base)
  simpa only [body,mind,moreWays,thresholds c.ground c.need s.neutral.power,
    thresholds c.ground c.need s.final.power] using strict

/-- The absence of love here includes absence of any newly
affirmative response on the panel, even when the selected
response would have no effective means. -/
theorem ended :
    ¬ ∃ a, panel a ∧ c.calls base last true a := by
  rintro ⟨a,key,yes⟩
  obtain ⟨now,no⟩ := (c.callsIff s.neutral s.final key).mp yes
  exact no (s.depleted a now)

/-- Every former affirmative demand is reversed. Relative to the
unengaged history these negative responses are additional, and
every additional response is explained by such an earlier gain. -/
theorem split (a : X) (key : panel a) :
    (c.calls prior last false a ↔ c.calls base last false a ∨ c.calls base prior true a) ∧
    ¬ (c.calls base last false a ∧ c.calls base prior true a) := by
  rw [c.callsIff s.former s.final key,c.callsIff s.neutral s.final key,
    c.callsIff s.neutral s.former key]
  have up : body d r panel base a → body d r panel prior a := s.intact a
  have down : body d r panel last a → body d r panel base a := s.depleted a
  simp only [RecalledAffect.shift,Bool.false_eq_true,ite_false,ite_true,new]
  grind

theorem reversal (m : c.Means) (u : X) :
    c.wants m prior last false u ↔
      c.wants m base last false u ∨ c.wants m base prior true u := by
  rw [c.wantsIff m s.former s.final,c.wantsIff m s.neutral s.final,
    c.wantsIff m s.neutral s.former]
  constructor
  · rintro ⟨a,change,good,move⟩
    have key : panel a := change.1.1
    have eq := s.split a key
    rw [c.callsIff s.former s.final key,c.callsIff s.neutral s.final key,
      c.callsIff s.neutral s.former key] at eq
    exact (eq.1.mp change).imp (fun hit => ⟨a,hit,good,move⟩) (fun hit => ⟨a,hit,good,move⟩)
  rintro (⟨a,hit,good,eq⟩|⟨a,hit,good,eq⟩)
  · exact ⟨a,⟨s.intact a hit.1,hit.2⟩,good,eq⟩
  exact ⟨a,⟨hit.1,mt (s.depleted a) hit.2⟩,good,eq⟩

end Phases

/-- Attribute each lost exercise separately. In addition to
the causal image of III.20, the observer can impose a further
test on the lost response. -/
def parts (start stop : Nat) (give : X → Prop) : V.Context X X X where
  joy a := panel a ∧ c.calls start stop true a
  sadness a := panel a ∧ c.calls start stop false a
  withIdea a v := give a ∧ (d.during stop).sees v
  presents := (SoughtRelief.feeling d (atTime d start) r panel stop).presents

def attributed (start stop : Nat) (x : X) (give : X → Prop) :=
  (parts c start stop give).hate x

variable {c}

namespace Phases

variable (s : Phases c base prior last x)

include s

theorem causes :
    (SoughtRelief.feeling d (atTime d base) r panel prior).cause x () ∧
    ∀ start, (SoughtRelief.feeling d (atTime d start) r panel last).cause x () := by
  obtain ⟨_,_,_,before,after⟩ := s.images
  obtain ⟨z,_,_,_,act,has,path⟩ :=
    imaginedAffection d c.ground c.reg before s.thenFinite.1 s.thenFinite.2
  obtain ⟨w,_,_,_,later,contains,dep⟩ :=
    imaginedAffection d c.ground c.reg after s.nowFinite.1 s.nowFinite.2
  exact ⟨⟨_,act.seen,z,rfl,act.event,has,path⟩,
    fun _ => ⟨_,later.seen,w,rfl,later.event,contains,dep⟩⟩

theorem credits (start : Nat) (give : X → Prop) (a) :
    attributed c start last x give a ↔ panel a ∧ c.calls start last false a ∧ give a := by
  obtain ⟨v,seen,tag⟩ := s.causes.2 start
  exact ⟨fun ⟨⟨key,act⟩,_,⟨ok,_⟩,_⟩ => ⟨key,act,ok⟩,
    fun ⟨key,act,ok⟩ => ⟨⟨key,act⟩,v,⟨ok,seen⟩,tag⟩⟩

/-- Apply the same test of attribution to ordinary and
additional losses. Strictly more directed sadness requires
exactly one or more formerly gained exercises passing the test. -/
theorem hatredIff (give : X → Prop) {j k : Nat}
    (ordinary : Capacity (attributed c base last x give) j)
    (total : Capacity (attributed c prior last x give) k) :
    j < k ↔ ∃ a, panel a ∧ c.calls base prior true a ∧ give a := by
  have keep (a) (hit : attributed c base last x give a) : attributed c prior last x give a := by
    obtain ⟨key,old,ok⟩ := (s.credits _ _ _).mp hit
    exact (s.credits _ _ _).mpr ⟨key,(s.split a key).1.mpr (.inl old),ok⟩
  rw [freshMovement ordinary total keep]
  constructor
  · rintro ⟨a,yes,no⟩
    obtain ⟨key,both,ok⟩ := (s.credits _ _ _).mp yes
    exact ⟨a,key,((s.split a key).1.mp both).resolve_left
      (fun hit => no ((s.credits _ _ _).mpr ⟨key,hit,ok⟩)),ok⟩
  rintro ⟨a,key,hit,ok⟩
  exact ⟨a,(s.credits _ _ _).mpr ⟨key,(s.split a key).1.mpr (.inr hit),ok⟩,
    fun yes => (s.split a key).2 ⟨((s.credits _ _ _).mp yes).2.1,hit⟩⟩

end Phases

/-- Interchanging the two experimental conditions and reversing
the answer gives the same set of means. This is a comparison of
the actual tests. It asserts no later recovery. -/
theorem reverse (m : c.Means) (before : c.Trial base) (after : c.Trial last) :
    c.wants m base last false = c.wants m last base true := by
  funext u
  apply propext
  rw [c.wantsIff m before after,c.wantsIff m after before]
  exact Iff.rfl

/-- Any fixed strictly increasing scale. No linearity or
assumption of additive weights on the different ends is used. -/
theorem amount {low mid high : Nat} (scale : Nat → Nat)
    (grows : ∀ a b, a < b → scale a < scale b) (a : low < mid) (b : mid < high) :
    scale mid - scale low < scale high - scale low ∧
    scale high - scale low = scale mid - scale low + (scale high - scale mid) := by
  have := grows _ _ a
  have := grows _ _ b
  omega

theorem comparePower {P Q : X → Prop} {j k : Nat}
    (small : Capacity P j) (large : Capacity Q k) : moreWays P Q ↔ j < k := by
  constructor
  · rintro ⟨a,hit,miss⟩
    exact Nat.lt_of_not_ge fun le => miss ((fitsIffCount small _).mpr (Nat.le_trans (large.2 _ hit) le))
  exact fun up => ⟨_,large.1,fun yes => Nat.not_le_of_gt up (small.2 _ yes)⟩

/-- The last clause of III.38. Two former histories for
the same subject, cause, panel, neutral comparison and final
trial. Scales may differ if the ordinary fall has equal size. -/
theorem deeper {other lo mid hi top : Nat}
    (s : Phases c base prior last x) (t : Phases c base other last x)
    (bottom : Capacity (mind d r panel last) lo)
    (usual : Capacity (mind d r panel base) mid)
    (first : Capacity (mind d r panel prior) hi)
    (second : Capacity (mind d r panel other) top)
    (scale weight : Nat → Nat)
    (grows : ∀ a b, a < b → scale a < scale b)
    (rises : ∀ a b, a < b → weight a < weight b)
    (equal : scale mid - scale lo = weight mid - weight lo) :
    scale hi - scale lo < weight top - weight lo ↔ scale hi - scale mid < weight top - weight mid := by
  have low := (comparePower bottom usual).mp s.injury
  have a := (comparePower usual first).mp s.increase
  have b := (comparePower usual second).mp t.increase
  rw [(amount scale grows low a).2,(amount weight rises low b).2,equal]
  exact Nat.add_lt_add_iff_left

end LoveToHate

open LoveToHate

/-- III.38. The very exercise acquired through love is opposed.
A direct application of III.37 to the common endpoint counts
distinct restorative means. That count can fail to rise even
when the loss strictly increases. -/
theorem p38 (s : Phases c base prior last x) (m : c.Means)
    {low mid high j k : Nat}
    (small : Capacity (mind d r panel last) low)
    (usual : Capacity (mind d r panel base) mid)
    (large : Capacity (mind d r panel prior) high)
    (ordinary : Capacity (c.wants m base last false) j)
    (total : Capacity (c.wants m prior last false) k) :
    (SoughtRelief.feeling d (atTime d base) r panel prior).love x () ∧
    (SoughtRelief.feeling d (atTime d base) r panel last).hate x () ∧
    (SoughtRelief.feeling d (atTime d prior) r panel last).hate x () ∧
    ¬ (SoughtRelief.feeling d (atTime d base) r panel last).love x () ∧
    ¬ (∃ a, panel a ∧ c.calls base last true a) ∧
    (∃ a, panel a ∧ c.calls base prior true a ∧
      c.calls prior last false a ∧ ¬ c.calls base last false a) ∧
    j ≤ k ∧ (j < k ↔ ∃ u, c.wants m base prior true u ∧ ¬ c.wants m base last false u) ∧
    ∀ scale : Nat → Nat, (∀ a b, a < b → scale a < scale b) →
      scale mid - scale low < scale high - scale low ∧
      scale high - scale low = scale mid - scale low + (scale high - scale mid) := by
  have loss := (comparePower small usual).mp s.injury
  have gain := (comparePower usual large).mp s.increase
  have extra := (comparePower small large).mpr (Nat.lt_trans loss gain)
  have vanished : ¬ (SoughtRelief.feeling d (atTime d base) r panel last).love x () :=
    fun love => Nat.lt_asymm loss ((comparePower usual small).mp love.1)
  have former := ordinary
  have recent := total
  rw [reverse m s.neutral s.final] at former
  rw [reverse m s.former s.final] at recent
  obtain ⟨_,⟨a,key,want,off⟩,le,_⟩ :=
    III.p37 c m s.final s.neutral s.former s.injury s.increase
      s.depleted s.intact former recent
  have yes : c.calls prior last false a :=
    ((c.callsIff s.former s.final key).mpr ((c.callsIff s.final s.former key).mp want))
  have no : ¬ c.calls base last false a := fun hit =>
    off ((c.callsIff s.final s.neutral key).mpr ((c.callsIff s.neutral s.final key).mp hit))
  refine ⟨⟨s.increase,s.causes.1⟩,⟨s.injury,s.causes.2 base⟩,⟨extra,s.causes.2 prior⟩,
    vanished,s.ended,⟨a,key,((s.split a key).1.mp yes).resolve_left no,yes,no⟩,
    le,?_,fun scale grows => LoveToHate.amount scale grows loss gain⟩
  rw [freshMovement ordinary total (fun u hit => (s.reversal m u).mpr (.inl hit))]
  exact ⟨fun ⟨u,active,inactive⟩ =>
    ⟨u,((s.reversal m u).mp active).resolve_left inactive,inactive⟩,
    fun ⟨u,old,miss⟩ => ⟨u,(s.reversal m u).mpr (.inr old),miss⟩⟩

end Ethica.Proofs.III
