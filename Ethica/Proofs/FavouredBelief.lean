import Ethica.Proofs.ThirdPartyCause
import Ethica.Proofs.RecalledAffect

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages SupportForImages Coactivation
open RecallRelief SharedTransition

variable {X A W O S N Act K J : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n j : Nat} {a e x y u : X}
  {excludes : X → X → Prop} {keys : K → Option X} {arch : Archive X J}

namespace FavouredBelief

variable {Y : Type} {mind : Nat → Y → Prop} {token : Y}
  {tests : List Nat} {past now : Nat → Nat}

/-- A strict increase in exercises needs a particular occasion
where the very thought in question has become available. -/
theorem select (gain : exercised mind token tests past < exercised mind token tests now) :
    ∃ k ∈ tests, new (mind (past k)) (mind (now k)) token := by
  unfold exercised at gain
  induction tests with
  | nil => exact (Nat.lt_irrefl _ gain).elim
  | cons k rest ih =>
    by_cases hit : new (mind (past k)) (mind (now k)) token
    · exact ⟨k,.head _,hit⟩
    have tail : amount (fun _ => 1) (fun j => mind (past j) token) rest <
        amount (fun _ => 1) (fun j => mind (now j) token) rest := by
      rw [amount,amount] at gain
      unfold new at hit
      split at gain <;> split at gain <;> first | omega | grind
    obtain ⟨z,mem,changed⟩ := ih tail
    exact ⟨z,.tail _ mem,changed⟩

/-- A comparison between two report series can be used in a
separate trial of a claim when that trial reproduces the marked
exercise on both sides of the relevant question. -/
theorem direct {L : Type} {old current : L → Prop} {thought : L}
    (gain : exercised mind token tests past < exercised mind token tests now)
    (registered : ∀ k ∈ tests, new (mind (past k)) (mind (now k)) token →
      new old current thought) : new old current thought := by
  obtain ⟨k,mem,added⟩ := select gain
  exact registered k mem added

/-- III.12 from the current change itself. Isolating the idea of a
carrier as the only possible changed contributor to a new thought
avoids any inference from a former benefit to its recurrence. -/
theorem sustain (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (report : presents d o.subject (signature i) excludes j e n x)
    (detect : DetectsEarlier d o.subject n)
    (shared : background d e x n)
    (gain : new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a))
    (controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      ∃ s, apart r (d.date n) (before.date s) (i.idea z) (i.idea a))
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (inside : partners d before r panel members n)
    (minimal : ∀ u, members u → indispensable q members u) :
    pursuit d q t m out (signature i) e n ∧
    ∃ z, d.event n o.subject z ∧ IncludesNature f z x ∧
      toward q t m out (i.idea o.subject) (i.idea z) (d.date n) ∧
      IdeaEvents.input r (d.date n) (i.idea z) (i.idea a) := by
  obtain ⟨z,actual,origin⟩ := involving d h reg report (fun _ => detect)
  obtain ⟨s,other⟩ := controlled z actual.event origin
  obtain ⟨_,req,rule,own,acts⟩ := gain.1.2
  have uses : req (i.idea z) := by
    apply Classical.byContradiction
    intro none
    exact gain.2 ⟨gain.1.1,s,req,rule,own,fun u yes =>
      other u (fun eq => none (eq ▸ yes)) (acts u yes)⟩
  have member := inside _ gain req rule own acts _ uses
  have aware := awareness h op reg actual.event view dates law within
  have effort := (PursuingImages.direct h op law aware member
    (reaches law.supply (minimal _ member) _ law.own)).1
  exact ⟨fun k key => ⟨z,actual.event,carriesAll shared actual origin k key,effort⟩,
    z,actual.event,origin,effort,req,rule,uses,acts⟩

/-- III.13 once the loss is known. The test need only monitor
one contribution. Keeping all others available makes its negative
answer follow from the failure of this very exercise. -/
theorem oppose (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    {start : Nat} (report : presents d o.subject (signature i) excludes start e n x)
    (loss : new (thinking (atTime d n) r panel) (thinking before r panel) (i.idea a))
    (same : ∀ s, apart r (before.date s) (d.date n) (i.idea u) (i.idea a))
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (edge : Link q (i.idea o.subject) (i.idea u))
    (needed : indispensable q members (i.idea u))
    (monitor : ∃ k, keys k = some u ∧ (∀ b, out (i.idea o.subject) k b = some (i.idea u)) ∧
      ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
        (m.test act k ↔ r.exerts w (i.idea u) (i.idea a)))
    (early : j < n) (met : arch.met j u) (other : arch.met j y)
    (cut : ∀ k, arch.pattern j k → arch.depth k ≤ arch.impacts j k)
    (keep : ∀ k, arch.pattern j k → ∀ l, j < l → l ≤ n → ¬ arch.erased j l k)
    (opposed : ∀ v, f.holds v y → ¬ f.holds v x) :
    Request q t m out keys (i.idea o.subject) (d.date n) u ∧
    Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x := by
  obtain ⟨s,req,rule,own,acts⟩ := loss.1.2
  have missing : ¬ r.exerts (d.date n) (i.idea u) (i.idea a) := by
    intro on
    refine loss.2 ⟨loss.1.1,(),req,rule,own,?_⟩
    intro p mem
    by_cases eq : p = i.idea u
    · exact eq.symm ▸ on
    exact same s p eq (acts _ mem)
  obtain ⟨k,key,dest,read⟩ := monitor
  have via : route q out (i.idea o.subject) (i.idea u) k :=
    ⟨⟨edge,reaches law.supply needed _ law.own⟩,dest⟩
  obtain ⟨mark,written⟩ := report.2.2.2.2.2.2.1
  obtain ⟨z,ev,_⟩ := report.2.2.2.2.2.2.2.1 mark written
  have aware := awareness h op reg ev view dates law within
  obtain ⟨_,_,_,every⟩ := id aware
  have act := (onRoute h op law.returning via (every _ rfl).1.1).1
  obtain ⟨on,_,b,actual,_,_,emitted⟩ := id act
  have ask : Request q t m out keys (i.idea o.subject) (d.date n) u :=
    ⟨_,k,_,via,act,emitted,mt (read _ b on actual).mp missing,key⟩
  exact ⟨ask,u,y,ask,replay arch early met cut keep y other,opposed⟩

/-- Exercise of an input, not the answer to the question or the
resulting attitude, is what is matched across trials. Only inputs
that actually occur in a possible rule need be compared. -/
def matchesInputs (r : CausalAccount f) (w v : W) (thought : X) :=
  ∀ req, r.rule thought req → ∀ z, req z →
    (r.exerts w z thought ↔ r.exerts v z thought)

theorem repeats {old current : Nat} {thought : X}
    (same : matchesInputs r (d.date old) (d.date current) thought) :
    thinking (atTime d old) r panel thought ↔ thinking (atTime d current) r panel thought := by
  constructor
  · rintro ⟨test,_,req,law,own,active⟩
    exact ⟨test,(),req,law,own,fun z mem => (same _ law z mem).mp (active _ mem)⟩
  rintro ⟨test,_,req,law,own,active⟩
  exact ⟨test,(),req,law,own,fun z mem => (same _ law z mem).mpr (active _ mem)⟩

/-- Read imagined predication through a pictured state of affairs x.
On the positive side, preserve the presentation of x by supporting
its marks. On the negative side, try to summon an incompatible
image. Both outcomes are attempts. -/
structure Occasion (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (x a : X) (up : Bool) where
  base : Nat
  date : Nat
  start : Nat
  e : X
  vetoes : X → X → Prop
  depicted : presents d o.subject (signature i) vetoes start e date x
  K : Type
  Act : Type
  N : Type
  q : Scope f Nat
  t : History f W Act
  m : Mechanism f Act K Prop
  out : Output X K Prop
  p : Production f
  op : Operation p t m
  members : X → Prop
  nature : X → W → N
  world : World X
  view : Form.Display o
  dates : IdeaEvents.agrees i o.subject
  law : Laws q nature world out (i.idea o.subject) members
  within : ∀ v, view.atLevel 1 (d.date date) = view.atLevel 1 v →
    f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0
  positive : up = true →
    DetectsEarlier d o.subject date ∧
    background d e x date ∧
    (∀ z, d.event date o.subject z → IncludesNature f z x →
      apart r (d.date date) (d.date base) (i.idea z) (i.idea a)) ∧
    partners d (atTime d base) r panel members date ∧
    ∀ v, members v → indispensable q members v
  J : Type
  archive : Archive X J
  keys : K → Option X
  negative : up = false → ∃ u y j,
    apart r (d.date base) (d.date date) (i.idea u) (i.idea a) ∧
    Link q (i.idea o.subject) (i.idea u) ∧ indispensable q members (i.idea u) ∧
    (∃ k, keys k = some u ∧ (∀ b, out (i.idea o.subject) k b = some (i.idea u)) ∧
      ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
        (m.test act k ↔ r.exerts w (i.idea u) (i.idea a))) ∧
    j < date ∧ archive.met j u ∧ archive.met j y ∧
    (∀ k, archive.pattern j k → archive.depth k ≤ archive.impacts j k) ∧
    (∀ k, archive.pattern j k → ∀ l, j < l → l ≤ date → ¬ archive.erased j l k) ∧
    ∀ v, f.holds v y → ¬ f.holds v x

namespace Occasion

variable {up : Bool} (c : Occasion d r panel x a up)

def aim :=
  if up then pursuit d c.q c.t c.m c.out (signature i) c.e c.date
  else Attempt c.q c.t c.m c.out c.keys (i.idea o.subject) (d.date c.date) c.archive c.date x

def feels := RecalledAffect.shift up (thinking (atTime d c.base) r panel)
  (thinking (atTime d c.date) r panel) (i.idea a)

/-- The self-directed half of III.25. A change in the thought at
the trial of entertaining this claim is already given. -/
theorem personal (h : Ground f) (reg : d.Registered r o.subject)
    (felt : c.feels) : c.aim := by
  cases up
  · obtain ⟨u,y,j,same,edge,needed,monitor,early,met,other,cut,keep,opposed⟩ := c.negative rfl
    exact (oppose (before := atTime d c.base) (a := a) (keys := c.keys) h c.op reg c.depicted felt (fun _ => same)
      c.view c.dates c.law c.within edge needed monitor early met other cut keep opposed).2
  obtain ⟨small,shared,ctrl,inside,minimal⟩ := c.positive rfl
  exact (sustain (a := a) (before := atTime d c.base) h c.op reg c.depicted small shared felt
    (fun z active source => ⟨(),ctrl z active source⟩)
    c.view c.dates c.law c.within inside minimal).1

/-- At each question whose answer changes, compare the inputs
for just this thought with those in the trial of considering x.
A question with the same answer cannot supply the new exercise. -/
def aligns (tests : List Nat) (past now : Nat → Nat) :=
  ∀ k ∈ tests, past k ≠ now k →
    matchesInputs r (d.date (past k)) (d.date c.base) (i.idea a) ∧
    matchesInputs r (d.date (now k)) (d.date c.date) (i.idea a)

theorem receives (matchup : c.aligns tests past now)
    (turn : ThirdPartyCause.turns up
      (exercised (fun s => thinking (atTime d s) r panel) (i.idea a) tests past)
      (exercised (fun s => thinking (atTime d s) r panel) (i.idea a) tests now)) :
    c.feels := by
  cases up
  · obtain ⟨k,mem,hit,miss⟩ := select (past := now) (now := past)
      (mind := fun s => thinking (atTime d s) r panel) (token := i.idea a) (tests := tests) turn
    obtain ⟨old,fresh⟩ := matchup k mem (fun eq => miss (eq ▸ hit))
    exact ⟨(repeats old).mp hit,mt (repeats fresh).mpr miss⟩
  obtain ⟨k,mem,hit,miss⟩ := select (past := past) (now := now)
    (mind := fun s => thinking (atTime d s) r panel) (token := i.idea a) (tests := tests) turn
  obtain ⟨old,fresh⟩ := matchup k mem (fun eq => miss (eq.symm ▸ hit))
  exact ⟨(repeats fresh).mp hit,mt (repeats old).mpr miss⟩

end Occasion
open ThirdPartyCause

/-- A state of affairs y is credited with a change in the
pictured person when it both accompanies the transition and
makes a difference on removal. Use only the latter comparison
to test what happens on entertaining y. -/
theorem fromReports {D Z : Type} {image : Nat → Prop} {l : Nat}
    (h : Ground f) (reg : d.Registered r o.subject)
    (yes : image n) (no : ¬ image l)
    (change : new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a))
    (scene : Picture D X) (count : D → Nat) (tests : List Nat)
    {options : D → Z → Prop} {trial : D → Nat → Nat}
    (capacity : ∀ s, Capacity (options s) (count s))
    (reports : ∀ s, Graded image n l tests (options s) (trial s))
    {s : D} {up : Bool} (pictured : scene.depicts count s y up)
    (clear : scene.legible count tests y s)
    (claim : Occasion d r panel y a up)
    (link : claim.aligns tests (trial (scene.without s y)) (trial s)) :
    claim.feels ∧ claim.aim := by
  let mind := fun k => thinking (atTime d k) r panel
  let power := fun v => exercised mind (i.idea a) tests (trial v)
  let c : Channel X := ⟨mind n,mind l,i.idea a,change⟩
  have eq : power = c.response tests ∘ count := by
    funext v
    exact (counted (mind := mind) yes no change (capacity v) (reports v)).trans
      (c.counts tests _).1.symm
  have acts : scene.depicts power s y up := by
    rw [eq]
    exact (scene.follows count (c.response tests) tests true (c.order tests)).mpr ⟨pictured,clear⟩
  have hit := claim.receives link acts.2.2
  exact ⟨hit,claim.personal h reg hit⟩

end FavouredBelief

open FavouredBelief ThirdPartyCause PreservingLove

variable {l : Nat}
/-- III.25. For oneself take the observed change in one's own
exercise. For the loved thing III.21 first supplies an exercise.
The two images need not coincide. A comparison on the inputs of
that thought links the report of the other person's condition
with the act of entertaining the claim about that person. -/
theorem p25 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (love : (encounter d before r panel j e).love x ())
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (first : TrialsOfPower (atTime d j) r panel)
    (later : j ≤ n) (shared : background d e x n)
    (affirm : ∃ u, d.event n o.subject u ∧ f.needs u x)
    (clear : ¬ veto d o.subject excludes n x)
    (play : Replay d r panel x e j n) (now : TrialsOfPower (atTime d n) r panel)
    (controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      control before (atTime d n) r panel z)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (inside : partners d before r panel members n)
    (minimal : ∀ u, members u → indispensable q members u)
    (against : veto d o.subject excludes l x)
    (tight : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      conflicts d r excludes l x a)
    (other : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      ∀ z, d.event n o.subject z → IncludesNature f z x →
        apart r (d.date n) (d.date l) (i.idea z) (i.idea a)) :
    (∀ {y b : X} {up : Bool} (own : Occasion d r panel y b up), own.feels → own.aim) ∧
    ∃ a, new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      ∀ {D Z : Type} (scene : Picture D X) (count : D → Nat) (tests : List Nat)
        {options : D → Z → Prop} {trial : D → Nat → Nat},
      (∀ s, Capacity (options s) (count s)) →
      (∀ s, Graded (fun k => presents d o.subject (signature i) excludes j e k x)
        n l tests (options s) (trial s)) →
      ∀ {s : D} {y : X} {up : Bool}, scene.depicts count s y up →
      scene.legible count tests y s → ∀ claim : Occasion d r panel y a up,
      claim.aligns tests (trial (scene.without s y)) (trial s) →
      claim.feels ∧ claim.aim := by
  obtain ⟨_,a,_,_,_,_,_,_,fresh,change,yes,no,_⟩ :=
    III.p21 h op reg love need base first later shared affirm clear play now controlled
      view dates law within inside minimal against tight other
  refine ⟨fun own => own.personal h reg,a,fresh,change,?_⟩
  intro D Z scene count tests options trial cap reports s y up depicted clear claim link
  exact fromReports h reg yes no change scene count tests cap reports depicted clear claim link

end Ethica.Proofs.III
