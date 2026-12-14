import Ethica.Proofs.ImaginedAffection
import Ethica.Proofs.PowerVariation

namespace Ethica.Proofs.III.HelpfulImage

open I II PartII Imagery BodilyDispositions PowerVariation ImaginedAffection

variable {X A W V S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {panel : X → Prop}
  {before : Trials o S} {t n : Nat} {x e z : X} {excludes : X → X → Prop}

/-- All the effects available at the specified date of this same
observer, with the original dating and record of occurrences. -/
def atTime (n : Nat) : Trials o Unit where
  date _ := d.date n
  actual _ := d.actual n
  fidelity _ := d.fidelity n
  event _ := d.event n

def Gain (before : Trials o S) (r : CausalAccount f) (panel : X → Prop)
    (n : Nat) (x : X) :=
  moreWays (thinking before r panel) (thinking (atTime d n) r panel) ∧
    ∃ z a, d.event n o.subject z ∧ (d.during n).sees (i.idea z) ∧ Path f.cause x z ∧
      new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      ∃ req, r.rule (i.idea a) req ∧ req (i.idea o.subject) ∧ req (i.idea z) ∧
        ∀ u, req u → r.exerts (d.date n) u (i.idea a)

/-- The occasion of the original benefit. A contact with x produced
e. Relative to the comparison, the body's repertoire grew when e
acted. The other contributions then at work can be retained on a
comparison trial. This attributes the change to e, not to another
alteration that happened to accompany the contact. -/
structure Benefit (before : Trials o S) (r : CausalAccount f) (panel : X → Prop)
    (t : Nat) (x e : X) : Prop where
  contact : BodilyDispositions.contact d.event r d.date t o.subject x e
  increase : moreWays (bodily before r panel) (bodily (atTime d t) r panel)
  other : ∀ a, panel a → f.holds (d.date t) a → ∃ s, apart r (d.date t) (before.date s) e a

/-- The original affection really contributes to each added effect.
The external thing and the particular affection play different roles. -/
theorem initially (need : requiresBody r o.subject panel)
    (good : Benefit d before r panel t x e) {a : X}
    (more : new (bodily before r panel) (bodily (atTime d t) r panel) a) :
    Path f.cause x a ∧ ∃ s, decisive r (d.date t) (before.date s) e a := by
  obtain ⟨check,_,hit⟩ := more.1
  have here : f.holds (d.date t) a := occurs hit
  obtain ⟨s,others⟩ := good.other a check here
  have no : ¬ f.holds (before.date s) a := fun yes =>
    more.2 ⟨check,s,member need check yes⟩
  have active := isolate here no others
  obtain ⟨req,rule,mem,_⟩ := active.1
  have source := physical d.event r d.date t _ _ _ good.contact x (.inr rfl)
  exact ⟨.step source (.edge (r.produces _ _ rule _ mem)),s,active⟩

/-- Substitution in the *rules*, independently of which inputs are
currently active. A substitute may need fewer partners. -/
def accepts (r : CausalAccount f) (panel : X → Prop) (e z : X) :=
  ∀ a, panel a → ∀ req, r.rule a req → req e →
    ∃ alt, r.rule a alt ∧ ∀ u, alt u → u = z ∨ (u ≠ e ∧ req u)

/-- A structural and an exercise condition on carriers of this
object. Neither preservation of conceptual requirements nor
III.Post.1 on the variety of affections asserts either condition. -/
structure Replay (r : CausalAccount f) (panel : X → Prop) (x e : X) (t n : Nat) : Prop where
  partners : ∀ a, panel a → apart r (d.date t) (d.date n) e a
  substitute : ∀ z, d.event n o.subject z → IncludesNature f z x → accepts r panel e z
  ready : ∀ z, d.event n o.subject z → IncludesNature f z x →
    ∀ a, panel a → r.exerts (d.date t) e a → r.exerts (d.date n) z a

/-- Lift any exercised rule. If e did no work in that rule, its
replacement need not be consulted. No strict gain has been assumed
for the current image. -/
theorem retained (need : requiresBody r o.subject panel)
    (play : Replay d r panel x e t n) (ev : d.event n o.subject z)
    (origin : IncludesNature f z x) (a : X)
    (old : bodily (atTime d t) r panel a) : bodily (atTime d n) r panel a := by
  obtain ⟨check,_,req,law,_,acts⟩ := old
  refine ⟨check,(),?_⟩
  have other := play.partners _ check
  by_cases uses : req e
  · obtain ⟨alt,allow,needed⟩ := play.substitute _ ev origin a check req law uses
    refine ⟨alt,allow,need a check _ allow,?_⟩
    intro u yes
    rcases needed u yes with rfl | ⟨diff,part⟩
    · exact play.ready _ ev origin a check (acts e uses)
    · exact other u diff (acts u part)
  exact ⟨req,law,need a check _ law,fun u part =>
    other _ (fun eq => uses (eq ▸ part)) (acts u part)⟩

theorem bodilyIncrease (need : requiresBody r o.subject panel)
    (good : Benefit d before r panel t x e)
    (play : Replay d r panel x e t n) (ev : d.event n o.subject z)
    (origin : IncludesNature f z x) :
    moreWays (bodily before r panel) (bodily (atTime d n) r panel) := by
  obtain ⟨k,⟨a,ok,distinct⟩,small⟩ := good.increase
  exact ⟨k,⟨a,fun j => retained d need play ev origin _ (ok j),distinct⟩,small⟩

/-- III.12 middle step, from a present image to a change in powers.
The operative cause in III.11 is the *current bodily affection*, not
a possibly absent external object. No effort to repeat it is assumed. -/
theorem increase (h : Ground f) (reg : d.Registered r o.subject)
    (image : presents d o.subject (signature i) excludes t e n x)
    (detect : DetectsOmissions d o.subject n) (analysis : FiniteAnalysis f (d.event n o.subject))
    (need : requiresBody r o.subject panel)
    (good : Benefit d before r panel t x e) (play : Replay d r panel x e t n)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      control before (atTime d n) r panel z) :
    Gain d before r panel n x := by
  obtain ⟨z,_,_,_,actual,origin,path⟩ := imaginedAffection d h reg image detect analysis
  have up := bodilyIncrease d need good play actual.event origin
  have ne := (IdeaEvents.exercised r i h actual.input).1
  obtain ⟨gain,a,_,_,fresh,_,_,_,_,_,rule⟩ :=
    PowerVariation.strict h need base now ne (controlled z actual.event origin) up
  exact ⟨gain,z,a,actual.event,actual.seen,path,fresh,rule⟩

/-- The "juvat" clause. One ability can be helped even if the
whole repertoire shrinks. It suffices to replay the partners and
the role of the affection for *this single effect*. The attribution
of the old gain and the new assistance are both checked. -/
theorem assistance (h : Ground f) (reg : d.Registered r o.subject)
    (image : presents d o.subject (signature i) excludes t e n x)
    (detect : DetectsOmissions d o.subject n) (analysis : FiniteAnalysis f (d.event n o.subject))
    (need : requiresBody r o.subject panel)
    (contact : BodilyDispositions.contact d.event r d.date t o.subject x e)
    {a : X} (old : new (bodily before r panel) (bodily (atTime d t) r panel) a)
    (partners : ∃ s, apart r (d.date t) (before.date s) e a)
    (play : Replay d r (· = a) x e t n)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      control before (atTime d n) r panel z) :
    Path f.cause x a ∧ new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      ∃ z, Actual d r o.subject n z ∧ IncludesNature f z x ∧ Path f.cause x z ∧
        ∃ s, decisive r (d.date n) (before.date s) z a ∧
          decisive r (d.date n) (before.date s) (i.idea z) (i.idea a) := by
  obtain ⟨s,others⟩ := partners
  obtain ⟨check,_,use⟩ := old.1
  have here : f.holds (d.date t) a := occurs use
  have absent : ¬ f.holds (before.date s) a := fun yes =>
    old.2 ⟨check,s,member need check yes⟩
  obtain ⟨req,rule,active,_⟩ := (isolate here absent others).1
  have fromX := physical d.event r d.date t _ _ _ contact x (.inr rfl)
  obtain ⟨z,_,_,_,actual,origin,path⟩ := imaginedAffection d h reg image detect analysis
  have selected : requiresBody r o.subject (· = a) := by
    rintro _ rfl
    exact need _ check
  have persists := retained d selected play actual.event origin a ⟨rfl,old.1.2⟩
  have added : new (bodily before r panel) (bodily (atTime d n) r panel) a :=
    ⟨⟨check,persists.2⟩,old.2⟩
  obtain ⟨fresh,_,v,_,_,changed⟩ :=
    helped h need base now (controlled z actual.event origin) added
  exact ⟨.step fromX (.edge (r.produces _ _ rule _ active)),fresh,
    z,actual,origin,path,v,changed⟩

end Ethica.Proofs.III.HelpfulImage
