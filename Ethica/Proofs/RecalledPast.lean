import Ethica.Proofs.PossibleReturn

namespace Ethica.Proofs.IV

open I II III PartII II.Imagery II.BodilyDispositions II.TemporalRecall II.Coactivation
open III.ImaginedAffection III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open III.ChanceSigns III.DatedAffect III.RecalledAffect
open PassionStrength PresentCause PossibleReturn

variable {X A W O H E K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {clock : Clock X O} {slot : Phase} {archive : Archive X K} {marks : X → X → K → Prop}
  {c : Circuit d r panel} {base t n m k l : Nat} {x e a : X} {up : Bool}

namespace RecalledPast

/-- A designated current event brings the observer's information at
the reference date to bear. This is an extra condition on imagination.
Knowledge alone supplies neither an event nor its interpretation. -/
def excludes (d : Trials o Nat) (tag : X → Prop) (ref : Nat) (z y : X) :=
  tag z ∧ gone d ref y

theorem vetoIff {tag : X → Prop} {ref : Nat} :
    veto d o.subject (excludes d tag ref) n x ↔
    (∃ z, d.event n o.subject z ∧ tag z) ∧ gone d ref x := by
  constructor
  · rintro ⟨z,ev,mark,no⟩
    exact ⟨⟨z,ev,mark⟩,no⟩
  rintro ⟨⟨z,ev,mark⟩,no⟩
  exact ⟨z,ev,mark,no⟩

/-- The two trials retain marks of the same encounter. Only the
memory trial needs to have a successful reminder of the date.
The requirement test connects the archive to the full signature
used in IV.9, without assuming its present coverage. -/
structure Study (c : Circuit d r panel) (clock : Clock X O) (slot : Phase)
    (archive : Archive X K) (marks : X → X → K → Prop)
    (t n m : Nat) (x e : X) where
  tag : X → Prop
  hit : contact d.event r d.date t o.subject x e
  store : Memory d r archive marks t n
  met : archive.met t x
  light : archive.met t (clock.sun slot)
  distinct : clock.sun slot ≠ x
  cue : lit d o.subject archive marks n (clock.sun slot)
  link : coupled d o.subject archive marks n (clock.sun slot)
  past : date d clock n slot = .lt
  older : t < m
  residual : lit d o.subject archive marks m x
  decodes : ∀ u, IdeaOrder f i (i.idea u) (i.idea e) →
    ∃ j, archive.code x j ∧ ∀ z, marks x z j → IdeaOrder f i (i.idea u) (i.idea z)
  absent : gone d m x
  signal : ∃ z, d.event m o.subject z ∧ tag z
  detect : ∀ j, j = n ∨ j = m → DetectsOmissions d o.subject j
  finite : ∀ j, j = n ∨ j = m → FiniteAnalysis f (d.event j o.subject)
  trial : ∀ j, j = n ∨ j = m → c.Trial j

namespace Study

variable (q : Study c clock slot archive marks t n m x e)
include q

theorem clear {y : X} (met : archive.met t y) :
    ¬ veto d o.subject (excludes d q.tag t) n y := by
  obtain ⟨_,contact⟩ := q.store.met y met
  exact fun stop => (vetoIff.mp stop).2 _ rfl (BodilyDispositions.actual _ _ _ contact).2.1

/-- II.18 brings back the companion through the time cue.
The positive date is the one of the original contact. -/
theorem revive :
    Pictured d r marks (excludes d q.tag t) clock t n slot .lt x := by
  rw [← q.past]
  exact picture d c.ground c.reg
    ⟨q.store,q.light,q.met,q.distinct,q.cue,q.link,q.clear q.light,q.clear q.met⟩

theorem recovery : lit d o.subject archive marks n x := by
  intro j key
  obtain ⟨z,actual,mark⟩ := RecalledAffect.carrier d c.ground c.reg q.store q.met q.revive.2.2 key
  exact ⟨z,actual.event,mark⟩

theorem coverage {j : Nat} (test : j = n ∨ j = m) :
    covered d o.subject (signature i) e j := by
  have back : lit d o.subject archive marks j x := by
    rcases test with rfl|rfl
    · exact q.recovery
    exact q.residual
  apply (coverageIff d (q.detect j test)).mpr
  intro u prior
  obtain ⟨key,good,use⟩ := q.decodes u prior
  obtain ⟨z,ev,mark⟩ := back key good
  exact ⟨z,ev,use z mark⟩

/-- Reconsider the very same memory under a sign of current
absence and its unqualified presentation is defeated. -/
theorem current (now : gone d n x) (shown : ∃ z, d.event n o.subject z ∧ q.tag z) :
    ¬ Image d r marks (excludes d q.tag n) t n x := by
  rintro ⟨_,_,yes⟩
  exact defeated d c.ground c.reg (vetoIff.mpr ⟨shown,now⟩) yes

def reports : Reports c t x e where
  date b := if b then n else m
  excludes b := excludes d q.tag (if b then t else m)
  hit := q.hit
  later := by rintro (_|_); exact Nat.le_of_lt q.older; exact Nat.le_of_lt q.store.past
  marks := by rintro (_|_); exact q.coverage (.inr rfl); exact q.coverage (.inl rfl)
  detect := by rintro (_|_); exact q.detect m (.inr rfl); exact q.detect n (.inl rfl)
  finite := by rintro (_|_); exact q.finite m (.inr rfl); exact q.finite n (.inl rfl)
  trial := by rintro (_|_); exact q.trial m (.inr rfl); exact q.trial n (.inl rfl)
  clear := q.clear q.met
  contrary := vetoIff.mpr ⟨q.signal,q.absent⟩

/-- IV.D3 at a common phase. The actual encounter and our
knowledge of absence now furnish the differing outcomes. -/
theorem openQuestion (p : Prospects d clock slot H) (description : H → E) (s : H)
    (now : p.trial s = m) (thenAt : ∃ v, description s = description v ∧ p.trial v = t) :
    contingent p description s x := by
  obtain ⟨v,like,past⟩ := thenAt
  apply (p.question d description s x).mp
  refine ⟨⟨v,like,?_⟩,s,rfl,?_⟩
  · rw [Prospects.occurs,past]
    exact (BodilyDispositions.actual _ _ _ q.hit).2.1
  rw [Prospects.occurs,now]
  exact q.absent _ rfl

/-- An exercise may be the unique bearer of a distinguishing
mark of the time cue. Its presence is then testable regardless of
whether a veto defeats the picture it would otherwise support. -/
theorem cueAct (check : panel a)
    (carries : ∀ j, archive.code (clock.sun slot) j → marks (clock.sun slot) a j)
    (only : ∃ j, archive.code (clock.sun slot) j ∧
      ∀ z, marks (clock.sun slot) z j → z = a)
    {u : Nat} (ok : u = n ∨ u = m) :
    body d r panel u a ↔ lit d o.subject archive marks u (clock.sun slot) := by
  constructor
  · intro works j key
    obtain ⟨_,ev⟩ := (q.trial u ok).power.observed _ works
    exact ⟨a,ev,carries j key⟩
  intro all
  obtain ⟨j,key,unique⟩ := only
  obtain ⟨z,ev,mark⟩ := all j key
  obtain rfl := unique z mark
  exact ⟨check,(),(ImaginedAffection.actual d c.ground c.reg ev).input⟩

end Study
end RecalledPast

/-- IV.13. The same description leaves occurrence open. Vary
whether the past date is recalled or the present absence displayed.
Strict strength requires an answer sensitive to that difference. -/
theorem p13 (q : RecalledPast.Study c clock slot archive marks t n m x e)
    (p : Prospects d clock slot H) (description : H → E) (s : H)
    (now : p.trial s = m) (thenAt : ∃ v, description s = description v ∧ p.trial v = t)
    (before : c.Trial base) (keep : retained q.reports base up)
    (weak : Capacity (force c base m up) k) (strong : Capacity (force c base n up) l) :
    contingent p description s x ∧ gone d m x ∧
    Pictured d r marks (RecalledPast.excludes d q.tag t) clock t n slot .lt x ∧
    ¬ Image d r marks (RecalledPast.excludes d q.tag m) t m x ∧
    appears q.reports true ∧ ¬ appears q.reports false ∧
    (k < l ↔ tracks q.reports base up) := by
  obtain ⟨_,yes,no,_,test⟩ := IV.p9 c q.reports before keep weak strong
  refine ⟨q.openQuestion p description s now thenAt,q.absent,q.revive,?_,yes,no,test⟩
  rintro ⟨_,_,pic⟩
  exact defeated d c.ground c.reg q.reports.contrary pic

namespace RecalledPast

/-- An independent sufficient condition for strictness. Compare the
presence of the date cue across the reports, with the other suppliers
held fixed. Only the new gain must have been unavailable at baseline. -/
theorem dateGain (q : Study c clock slot archive marks t n m x e)
    (before : c.Trial base) (check : panel a)
    (off : ¬ body d r panel base a)
    (carries : ∀ j, archive.code (clock.sun slot) j → marks (clock.sun slot) a j)
    (only : ∃ j, archive.code (clock.sun slot) j ∧
      ∀ z, marks (clock.sun slot) z j → z = a)
    (others : ∀ z, panel z → z ≠ a → (supplies c m z ↔ supplies c n z))
    (weak : Capacity (force c base m true) k) (strong : Capacity (force c base n true) l) :
    k < l ↔ ¬ lit d o.subject archive marks m (clock.sun slot) := by
  have key := (supplier (q.trial m (.inr rfl)) check).trans
    (q.cueAct check carries only (.inr rfl))
  have on := (supplier (q.trial n (.inl rfl)) check).mpr
    ((q.cueAct check carries only (.inl rfl)).mpr q.cue)
  have keep : retained q.reports base true := by
    intro z test _ was
    by_cases eq : z = a
    · subst z
      exact iff_of_true on rfl
    exact iff_of_true ((others z test eq).mp (was.mpr rfl)) rfl
  obtain ⟨_,yes,no,_,criterion⟩ := IV.p9 c q.reports before keep weak strong
  rw [criterion,← key]
  constructor
  · rintro ⟨z,test,_,follows⟩ active
    apply no
    apply (follows false).mp
    by_cases eq : z = a
    · subst z
      exact iff_of_true active rfl
    exact iff_of_true ((others z test eq).mpr (((follows true).mpr yes).mpr rfl)) rfl
  intro out
  refine ⟨a,check,iff_of_false (mt (supplier before check).mp off) Bool.false_ne_true,?_⟩
  rintro (_|_)
  · exact iff_of_false (fun hit => out (hit.mpr rfl)) no
  exact iff_of_true (iff_of_true on rfl) yes

end RecalledPast
end Ethica.Proofs.IV
