import Ethica.Proofs.EasierChecks
import Ethica.Proofs.PossibleReturn

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImage III.PowerVariation III.ChanceSigns III.DatedAffect
open III.KindsOfAffect II.TemporalRecall
open PassionStrength PresentCause PossibleReturn EasierChecks

variable {X A W O H E R K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {base n t : Nat} {x e y : X}
  {clock : Clock X O} {slot : Phase} {marks : X → X → K → Prop}
  {excludes : X → X → Prop} {p : Prospects d clock slot H}
  {essence : H → E} {news : H → R} {s : H} {q : Reports c t x e}

namespace ContingentDesire

/-- A rival concerns a cause imagined as present. Only operations
both demanded and deployed in that episode consume resources. -/
structure Rival (c : Circuit d r panel) where
  means : c.Means
  origin : Nat
  contactDate : Nat
  source : X
  mark : X
  report : Reports c contactDate source mark
  up : Bool
  start : c.Trial origin
  wish : ∃ z, c.wants means origin (report.date true) up z ∧
    d.event (report.date true) o.subject z

def demand (v : Rival c) (z : X) :=
  c.wants v.means v.origin (v.report.date true) v.up z ∧
    d.event (v.report.date true) o.subject z

theorem present (v : Rival c) :
    appears v.report true ∧ credited v.report v.origin true ∧ ∃ z, demand v z :=
  ⟨(PresentCause.contrast v.report).1,credit v.report _ _,v.wish⟩

/-- As in the argument for IV.12, a possible future is dated,
while the contingent description alone gives no date cue.
Compare a present image of the same object. The response in
the possible case must be available there too. -/
structure Cases (q : Reports c t x e) (p : Prospects d clock slot H)
    (essence : H → E) (news : H → R) (s : H) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (base n : Nat) (y : X) : Prop where
  initial : c.Trial base
  next : c.Trial n
  refines : ∀ v, news s = news v → essence s = essence v
  absent : gone d (q.date false) x
  noDate : unprompted d r marks excludes clock slot t (q.date false)
  future : date d clock n slot = .gt
  forecast : anticipation d r panel marks excludes p news s base t n ⟨x,y,true⟩
  distinct : ¬ available d r (q.date false) y
  rest : ∀ z, panel z → z ≠ y → (available d r (q.date false) z ↔ available d r n z)
  matchesNow : ∀ z, panel z → (available d r n z ↔ available d r (q.date true) z)
  retains : Circuit.extendsPower d r panel true base (q.date false)

variable (cases : Cases q p essence news s marks excludes base n y)
include cases

theorem addition :
    body d r panel (q.date true) y ∧ ¬ body d r panel (q.date false) y ∧
    (∀ z, z ≠ y → (body d r panel (q.date false) z ↔ body d r panel (q.date true) z)) ∧
    Circuit.extendsPower d r panel true (q.date false) (q.date true) := by
  have on : body d r panel n y := cases.forecast.2.2.1.2.1.1
  have now := (route (d := d) (n := q.date true) c.need on.1).mpr
    ((cases.matchesNow y on.1).mp ((route c.need on.1).mp on))
  have rest (z) (ne : z ≠ y) :
      body d r panel (q.date false) z ↔ body d r panel (q.date true) z := by
    by_cases test : panel z
    · exact (route c.need test).trans (((cases.rest z test ne).trans
        (cases.matchesNow z test)).trans (route c.need test).symm)
    exact iff_of_false (fun h => test h.1) (fun h => test h.1)
  refine ⟨now,mt (route c.need on.1).mp cases.distinct,rest,fun z earlier => ?_⟩
  by_cases eq : z = y
  · exact eq.symm ▸ now
  exact (rest z eq).mp earlier

/-- A limited IV.12 corollary. One more response in the dated
case, retained in the present one. No ratio is inferred. -/
theorem corollary {k : Nat} (small : Capacity (force c base (q.date false) true) k) :
    contingent p essence s x ∧ gone d (q.date false) x ∧
    unprompted d r marks excludes clock slot t (q.date false) ∧
    appears q true ∧ ¬ appears q false ∧
    moreWays (force c base (q.date false) true) (force c base n true) ∧
    moreWays (force c base (q.date false) true) (force c base (q.date true) true) := by
  have change := cases.forecast.2.2.1
  have cap := small
  rw [thinkingChange c cases.initial (q.trial false)] at cap
  have on : body d r panel n y := change.2.1.1
  have off : ¬ body d r panel base y := change.2.1.2
  have past := (extra c.ground c.need cases.initial.power (q.trial false).power
    cases.next.power change cases.rest cap).mpr
    (iff_of_false cases.distinct (mt (route c.need on.1).mpr off))
  have next : moreWays (force c base (q.date false) true) (force c base n true) := by
    rw [thinkingChange c cases.initial (q.trial false),thinkingChange c cases.initial cases.next]
    exact past
  have agree : body d r panel n = body d r panel (q.date true) := by
    funext z
    apply propext
    by_cases test : panel z
    · exact (route c.need test).trans ((cases.matchesNow z test).trans (route c.need test).symm)
    exact iff_of_false (fun h => test h.1) (fun h => test h.1)
  have con := coarser (r := r) p essence news s cases.refines
    ((alternatives p news s).mpr cases.forecast.2.2.2)
  refine ⟨con,cases.absent,cases.noDate,(PresentCause.contrast q).1,
    (PresentCause.contrast q).2.1,next,?_⟩
  rw [readings c cases.initial cases.next,agree] at next
  rw [readings c cases.initial (q.trial true)]
  exact next

/-- The exact extra operation must come from the single new
exercise. Every checking episode uses the same conflict law. -/
theorem easierIff (m : c.Means) (conflict : X → X → Prop) :
    easier (demand (c := c)) conflict (c.wants m base (q.date false) true)
        (c.wants m base (q.date true) true) ↔
    c.useful m y ∧ ∃ v : Rival c,
      blocks demand conflict (c.wants m base (q.date false) true) v ∧
      ∀ z, demand v z → ¬ conflict z (m.move (c.wire y)) := by
  obtain ⟨now,off,others,nested⟩ := addition cases
  rw [strictIff _ _ (wanted m cases.initial (q.trial false) (q.trial true) nested)]
  constructor
  · rintro ⟨v,all,u,yes,no,free⟩
    obtain ⟨z,change,key,rfl⟩ := (c.wantsIff m cases.initial (q.trial true) u).mp yes
    have eq : z = y := Classical.byContradiction fun ne =>
      no ((c.wantsIff m cases.initial (q.trial false) _).mpr
        ⟨z,⟨(others _ ne).mpr change.1,change.2⟩,key,rfl⟩)
    subst z
    exact ⟨key,v,all,free⟩
  rintro ⟨use,v,all,free⟩
  refine ⟨v,all,_,(c.wantsIff m cases.initial (q.trial true) _).mpr
    ⟨y,⟨now,mt (cases.retains y) off⟩,use,rfl⟩,?_,free⟩
  intro already
  obtain ⟨z,hit,conflict⟩ := all _ already
  exact free z hit conflict

end ContingentDesire

open ContingentDesire

/-- IV.17 for a gain judged useful. A real request in the weaker
case rules out an empty comparison. The extra response only helps
if it can recruit a means the rival leaves available. -/
theorem p17 (cases : Cases q p essence news s marks excludes base n y)
    (m : c.Means) (conflict : X → X → Prop) {j k : Nat}
    (finite : Capacity (body d r panel base) j)
    (small : Capacity (force c base (q.date false) true) k)
    (wants : ∃ u, c.wants m base (q.date false) true u) :
    contingent p essence s x ∧ ConsciousValue.certain c base (q.date false) ∧
    (∀ b, credited q base b) ∧ appears q true ∧ ¬ appears q false ∧
    moreWays (force c base (q.date false) true) (force c base (q.date true) true) ∧
    (easier (demand (c := c)) conflict (c.wants m base (q.date false) true)
        (c.wants m base (q.date true) true) ↔
      c.useful m y ∧ ∃ v : Rival c,
        blocks demand conflict (c.wants m base (q.date false) true) v ∧
        ∀ z, demand v z → ¬ conflict z (m.move (c.wire y))) := by
  obtain ⟨con,_,_,yes,no,_,more⟩ := corollary cases small
  obtain ⟨_,a,check,_,call,_⟩ := wants
  have certain := TruthAndForce.contraryValue c (b := false) cases.initial
    (q.trial false) cases.retains finite (e := a) ⟨check,call⟩
  exact ⟨con,certain,credit q base,yes,no,more,easierIff cases m conflict⟩

end Ethica.Proofs.IV
