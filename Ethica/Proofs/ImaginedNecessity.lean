import Ethica.Proofs.PresentCause
import Ethica.Proofs.ChanceSigns

namespace Ethica.Proofs.IV

open I II III PartII II.Imagery II.BodilyDispositions III.ImaginedAffection
open III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open PassionStrength PresentCause

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {base t k l : Nat} {x e : X} {up : Bool}

namespace ImaginedNecessity

/-- I.33S1 concerns an order of causes that can be hidden from
us. Quantify over circumstances still admitted for the pictured
occasion, not all metaphysically possible worlds. -/
def necessary (f : Frame X A W) (live : W → Prop) (x : X) :=
  ∀ w, live w → f.holds w x

def openCase (f : Frame X A W) (live : W → Prop) (x : X) :=
  (∃ w, live w ∧ f.holds w x) ∧ ∃ w, live w ∧ ¬ f.holds w x

/-- This comparison cannot invoke absolute necessity of the
object throughout the model. Its lower case would be impossible. -/
theorem notAbsolute {live : W → Prop} (uncertain : openCase f live x) :
    ¬ I.Necessary f x := by
  obtain ⟨w,_,off⟩ := uncertain.2
  exact fun all => off (all w)

def supplied (r : CausalAccount f) (w : W) (x : X) :=
  ∃ req, r.rule x req ∧ ∀ z, req z → r.exerts w z x

theorem possibleIff {live : W → Prop} (r : CausalAccount f) :
    openCase f live x ↔
      (∃ w, live w ∧ supplied r w x) ∧ ∃ w, live w ∧ ¬ supplied r w x := by
  have law (w) : f.holds w x ↔ supplied r w x :=
    ⟨r.covers w x,fun ⟨_,rule,all⟩ => r.sufficient _ _ rule w all⟩
  simp only [openCase,law]

/-- A single exercised rule may be followed across the alternatives.
Only the inputs to that rule must be maintained. -/
def fixedRule (r : CausalAccount f) (live : W → Prop) (x : X) :=
  ∃ w, live w ∧ ∃ req, r.rule x req ∧ (∀ z, req z → r.exerts w z x) ∧
    ∀ v, live v → ∀ z, req z → r.exerts w z x → r.exerts v z x

theorem byRule {live : W → Prop} (known : fixedRule r live x) : necessary f live x := by
  obtain ⟨_,_,req,law,acts,kept⟩ := known
  exact fun v ok => r.sufficient _ req law v (fun z mem => kept v ok z mem (acts z mem))

/-- The same open question as in III.50, restricted to one
pictured phase and the news available at that point. -/
theorem prospects {H R : Type} {clock : DatedAffect.Clock X O} {slot : TemporalRecall.Phase}
    (p : ChanceSigns.Prospects d clock slot H) (news : H → R) (s : H) :
    openCase f (fun w => ∃ h, news s = news h ∧ d.date (p.trial h) = w) x ↔
      ¬ Profiles.Settled news (p.occurs d x) s := by
  rw [← p.question]
  constructor
  · rintro ⟨⟨_,⟨a,u,rfl⟩,on⟩,_,⟨b,v,rfl⟩,off⟩
    exact ⟨⟨a,u,on⟩,b,v,off⟩
  rintro ⟨⟨a,u,on⟩,b,v,off⟩
  exact ⟨⟨_,⟨a,u,rfl⟩,on⟩,_,⟨b,v,rfl⟩,off⟩

/-- An encounter with two subsequent readings of its retained
marks. The alternatives allowed for the imagined occasion may
differ. Each particular cue has the same meaning in both reports.
No veto or absence of veto is assumed. -/
structure Study (c : Circuit d r panel) (t : Nat) (x e : X) where
  date : Bool → Nat
  allows : Bool → W → Prop
  sign : X → W → Prop
  hit : contact d.event r d.date t o.subject x e
  later : ∀ b, t ≤ date b
  marks : ∀ b, covered d o.subject (signature i) e (date b)
  detect : ∀ b, DetectsOmissions d o.subject (date b)
  finite : ∀ b, FiniteAnalysis f (d.event (date b) o.subject)
  trial : ∀ b, c.Trial (date b)

namespace Study
variable (q : Study c t x e)

/-- An event counts against presence if its reading is live and
every compatible situation excludes the object. A merely possible
failure and a cue with no live reading are both insufficient. -/
def excludes (b : Bool) (z y : X) :=
  (∃ w, q.allows b w ∧ q.sign z w) ∧
    ∀ w, q.allows b w → q.sign z w → ¬ f.holds w y

def sees (b : Bool) :=
  presents d o.subject (signature i) (q.excludes b) t e (q.date b) x

theorem seenIff (b : Bool) :
    q.sees b ↔ ¬ veto d o.subject (q.excludes b) (q.date b) x := by
  constructor
  · exact fun seen stop => defeated d c.ground c.reg stop seen
  intro clear
  exact (marksIff d c.ground c.reg q.hit (q.later b) clear).mpr (q.marks b)

/-- Exact condition even with no globally settled verdict. Every
currently occurring cue that has a live reading must still admit
some reading on which a sufficient rule works. Different cues
may have different witnesses. -/
theorem survivesIff (b : Bool) :
    q.sees b ↔ ∀ z, d.event (q.date b) o.subject z →
      (∃ w, q.allows b w ∧ q.sign z w) →
      ∃ v, q.allows b v ∧ q.sign z v ∧ supplied r v x := by
  rw [q.seenIff]
  constructor
  · intro clear z hit read
    apply Classical.byContradiction
    intro none
    exact clear ⟨z,hit,read,fun v ok mark on => none ⟨v,ok,mark,r.covers _ _ on⟩⟩
  rintro all ⟨z,hit,read,off⟩
  obtain ⟨v,ok,mark,req,law,works⟩ := all z hit read
  exact off v ok mark (r.sufficient _ req law _ works)

theorem affirmation (cause : fixedRule r (q.allows true) x) : q.sees true := by
  apply (q.seenIff true).mpr
  rintro ⟨_,_,⟨w,ok,marked⟩,off⟩
  exact off w ok marked (byRule cause w ok)

/-- An additional image condition. For a live failure there is
a bodily cue whose other readings introduce no further acting
inputs to this object. It need not distinguish whole histories. -/
def separates :=
  ∀ w, q.allows false w → ¬ supplied r w x →
    ∃ z, d.event (q.date false) o.subject z ∧ q.sign z w ∧
      ∀ v, q.allows false v → q.sign z v → ∀ y, r.exerts v y x → r.exerts w y x

theorem exclusion (uncertain : openCase f (q.allows false) x) (dist : q.separates) :
    veto d o.subject (q.excludes false) (q.date false) x := by
  obtain ⟨w,ok,no⟩ := ((possibleIff r).mp uncertain).2
  obtain ⟨z,hit,mark,nothing⟩ := dist w ok no
  refine ⟨z,hit,⟨w,ok,mark⟩,fun v live sign existsHere => ?_⟩
  obtain ⟨req,law,work⟩ := r.covers v x existsHere
  exact no ⟨req,law,fun y key => nothing v live sign y (work y key)⟩

/-- Construct the differing presentations used by IV.9. -/
def reports (cause : fixedRule r (q.allows true) x)
    (uncertain : openCase f (q.allows false) x) (dist : q.separates) :
    Reports c t x e where
  date := q.date
  excludes := q.excludes
  hit := q.hit
  later := q.later
  marks := q.marks
  detect := q.detect
  finite := q.finite
  trial := q.trial
  clear := (q.seenIff true).mp (q.affirmation cause)
  contrary := q.exclusion uncertain dist

end Study
end ImaginedNecessity

open ImaginedNecessity

/-- IV.11. A pictured failure can qualify one image of the
object even though the other compatible history still affirms
it. Apply IV.9 under the same retention and response tests. -/
theorem p11 (q : Study c t x e)
    (cause : fixedRule r (q.allows true) x) (uncertain : openCase f (q.allows false) x)
    (dist : q.separates) (before : c.Trial base)
    (keep : retained (q.reports cause uncertain dist) base up)
    (weak : Capacity (force c base (q.date false) up) k)
    (strong : Capacity (force c base (q.date true) up) l) :
    necessary f (q.allows true) x ∧ ¬ necessary f (q.allows false) x ∧
    ¬ (∀ w, q.allows false w → ¬ f.holds w x) ∧ q.sees true ∧ ¬ q.sees false ∧
    (∀ b, credited (q.reports cause uncertain dist) base b) ∧
    (k < l ↔ tracks (q.reports cause uncertain dist) base up) := by
  obtain ⟨both,yes,no,_,test⟩ := IV.p9 c (q.reports cause uncertain dist)
    before keep weak strong
  obtain ⟨⟨w,ok,on⟩,v,live,off⟩ := uncertain
  exact ⟨byRule cause,fun all => off (all v live),fun none => none w ok on,
    yes,no,both,test⟩

end Ethica.Proofs.IV
