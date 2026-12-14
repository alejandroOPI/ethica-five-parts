import Ethica.Proofs.PursuingImages

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages

variable {X A W O S N Act K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K V} {out : Output X K V}
  {d : Trials o Nat} {before : Trials o S} {n j : Nat} {a e x z : X}
  {excludes : X → X → Prop}

namespace SupportForImages

/-- Date zero concerns this episode of effort. On the alternatives
left open by the reflected view the mind is engaged in that episode
if present. Other trials can take place outside the episode. -/
theorem awareness (h : Ground f) (op : Operation p t m)
    (reg : d.Registered r o.subject) (hit : d.event n o.subject z)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0) :
    conscious q nature t m out (i.idea o.subject) (view.atLevel 1) (d.date n) := by
  have knows := (SelfAccess.transfer i o.subject _ _ _ dates (view.same 1 (d.date n))).mpr
    (BodilyKnowledge.byEvent d reg o.includes hit)
  obtain ⟨y,k,way⟩ := hasRoute law.returning
  exact ⟨y,k,way,fun v same => onRoute h op law.returning way (within v same (knows v same))⟩

/-- A permanent return path cannot account for a contribution
that is available only on certain occasions, if both calendars
are identified with the unqualified presence of their subjects. -/
theorem intermittent (dates : DatedLaws q) {v : W} {u : X}
    (on : q.present x v 0) (off : ¬ q.present u v 0) :
    ¬ toward q t m out x u (d.date n) := by
  rintro ⟨y,k,via,reach,_⟩
  have yes := dates.transmits _ _ via.1.1.2.2.1 _ _ on
  exact off (reach.elim (fun eq => eq ▸ yes) (fun path => transmits dates path _ _ yes))

/-- All the original immediate requirements other than the two
partners are common to the current events. Thus the particular
carrier involving the object retains every original mark. -/
def background (d : Trials o Nat) (e x : X) (n : Nat) :=
  ∀ u, f.needs e u → u ≠ x → u ≠ o.subject →
    ∀ z, d.event n o.subject z → f.needs z u

theorem carriesAll (shared : background d e x n) (now : Actual d r o.subject n z)
    (source : IncludesNature f z x) :
    ∀ key, signature i e key → signature i z key := by
  rintro key ⟨u,req,yes⟩
  refine ⟨u,?_,yes⟩
  simp only [IdeaOrder,i.faithful] at req ⊢
  by_cases obj : u = x
  · exact obj.symm ▸ source.1
  by_cases body : u = o.subject
  · exact body.symm ▸ now.nature.1
  exact shared u req obj body z now.event

/-- Which additional collaborators of the mind enter this
collection? Test only actually exercised rules for new thoughts.
The definition says nothing about a path of supply. -/
def partners (d : Trials o Nat) (before : Trials o S) (r : CausalAccount f)
    (panel members : X → Prop) (n : Nat) :=
  ∀ y, new (thinking before r panel) (thinking (atTime d n) r panel) y →
    ∀ req, r.rule y req → req (i.idea o.subject) →
      (∀ u, req u → r.exerts (d.date n) u y) → ∀ z, req z → members z

/-- In the strict case an extra bodily exercise can be picked out
without selecting it in advance. The other direction need not be
strict when one new ability replaces another. -/
theorem witness {P Q : X → Prop} (more : moreWays P Q) : ∃ a, new P Q a := by
  obtain ⟨k,⟨es,ok,inj⟩,small⟩ := more
  apply Classical.byContradiction
  intro none
  exact small ⟨es,fun j => Classical.byContradiction (fun no => none ⟨_,ok j,no⟩),inj⟩

/-- The step in III.12 shared with III.19. Work with a particular
present affection that involves the object. The exercise of its idea,
pursuit of every mark and the strict increase all use this same affection.
This inference never traces the object through the carrier's causes. -/
theorem supportAt (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (ev : d.event n o.subject z) (dep : f.needs z x)
    (shared : background d e x n) (need : requiresBody r o.subject panel)
    (hit : BodilyDispositions.contact d.event r d.date j o.subject x e)
    (old : new (bodily before r panel) (bodily (atTime d j) r panel) a)
    (others : ∀ b, panel b → f.holds (d.date j) b →
      ∃ s, apart r (d.date j) (before.date s) e b)
    (play : Replay d r panel x e j n)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (controlled : control before (atTime d n) r panel z)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (inside : partners d before r panel members n)
    (minimal : ∀ u, members u → indispensable q members u) :
    Path f.cause x a ∧
    new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
    conscious q nature t m out (i.idea o.subject) (view.atLevel 1) (d.date n) ∧
    pursuit d q t m out (signature i) e n ∧
    Actual d r o.subject n z ∧ IncludesNature f z x ∧
    toward q t m out (i.idea o.subject) (i.idea z) (d.date n) ∧
    (∃ req, r.rule (i.idea a) req ∧ req (i.idea o.subject) ∧ req (i.idea z) ∧
        ∀ u, req u → r.exerts (d.date n) u (i.idea a)) ∧
    (moreWays (bodily before r panel) (bodily (atTime d j) r panel) →
      moreWays (thinking before r panel) (thinking (atTime d n) r panel)) := by
  have actual := ImaginedAffection.actual d h reg ev
  have origin := natureOfNeed dep
  have again := retained d need play actual.event origin a old.1
  obtain ⟨fresh,_,_,_,⟨req,rule,own,acts⟩,_,change⟩ :=
    helped h need base now controlled (e := a) ⟨again,old.2⟩
  have uses := change.2.2 req rule acts
  have member := inside _ fresh req rule own acts _ uses
  have back := reaches law.supply (minimal _ member) _ law.own
  have aware := awareness h op reg actual.event view dates law within
  have contribution := (direct h op law aware member back).1
  have original : Path f.cause x a := by
    obtain ⟨check,_,act⟩ := old.1
    have live : f.holds (d.date j) a := occurs act
    obtain ⟨s,all⟩ := others _ check live
    have absent : ¬ f.holds (before.date s) a :=
      fun yes => old.2 ⟨check,s,PowerVariation.member need check yes⟩
    obtain ⟨stock,ok,used,_⟩ := (isolate live absent all).1
    exact .step (BodilyDispositions.physical d.event r d.date j _ _ _ hit _ (.inr rfl))
      (.edge (r.produces _ _ ok _ used))
  refine ⟨original,fresh,aware,fun key yes =>
    ⟨z,actual.event,carriesAll shared actual origin key yes,contribution⟩,
    actual,origin,contribution,⟨req,rule,own,uses,acts⟩,?_⟩
  intro up
  have body := bodilyIncrease d need ⟨hit,up,others⟩ play ev origin
  simpa only [moreWays,thresholds h need base,thresholds h need now] using body

/-- The additional causal attribution of a strict gain requires
analysis only at the particular carrier used for pursuit. -/
theorem tracedGain (h : Ground f) (carrier : Actual d r o.subject n z)
    (source : IncludesNature f z x) (analysis : FiniteAnalysis f (· = z))
    (fresh : new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a))
    (rule : ∃ req, r.rule (i.idea a) req ∧ req (i.idea o.subject) ∧ req (i.idea z) ∧
      ∀ u, req u → r.exerts (d.date n) u (i.idea a))
    (growth : moreWays (thinking before r panel) (thinking (atTime d n) r panel)) :
    Path f.cause x z ∧ Gain d before r panel n x := by
  have path := (recover (x := x) h i analysis
    (by simpa only [IdeaOrder,i.faithful] using source.1)).2
  exact ⟨path,growth,z,a,carrier.event,carrier.seen,path,fresh,rule⟩

end SupportForImages

open SupportForImages

/-- III.12. One assisted act is enough. Trace its current exercise to
an earlier encounter and apply the local assistance argument of III.11.
The thought needs the carrier's idea in the very rule involving the mind.
The organizational premises convert participation into directed support.
The final implication separately transfers strict increases in capacity. -/
theorem p12 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (image : presents d o.subject (signature i) excludes j e n x)
    (detect : DetectsEarlier d o.subject n)
    (shared : background d e x n) (need : requiresBody r o.subject panel)
    (hit : BodilyDispositions.contact d.event r d.date j o.subject x e)
    (old : new (bodily before r panel) (bodily (atTime d j) r panel) a)
    (others : ∀ b, panel b → f.holds (d.date j) b →
      ∃ s, apart r (d.date j) (before.date s) e b)
    (play : Replay d r panel x e j n)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      control before (atTime d n) r panel z)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (inside : partners d before r panel members n)
    (minimal : ∀ u, members u → indispensable q members u) :
    Path f.cause x a ∧
    new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
    conscious q nature t m out (i.idea o.subject) (view.atLevel 1) (d.date n) ∧
    pursuit d q t m out (signature i) e n ∧
    (∃ z, Actual d r o.subject n z ∧ IncludesNature f z x ∧
      toward q t m out (i.idea o.subject) (i.idea z) (d.date n) ∧
      ∃ req, r.rule (i.idea a) req ∧ req (i.idea o.subject) ∧ req (i.idea z) ∧
        ∀ u, req u → r.exerts (d.date n) u (i.idea a)) ∧
    (moreWays (bodily before r panel) (bodily (atTime d j) r panel) →
      moreWays (thinking before r panel) (thinking (atTime d n) r panel)) := by
  obtain ⟨z,actual,origin⟩ := involving d h reg image (fun _ => detect)
  obtain ⟨original,fresh,aware,work,carrier,source,route,rule,gain⟩ :=
    supportAt h op reg actual.event origin.1 shared need hit old others play base now
      (controlled z actual.event origin) view dates law within inside minimal
  exact ⟨original,fresh,aware,work,⟨z,carrier,source,route,rule⟩,gain⟩

end Ethica.Proofs.III
