import Ethica.Proofs.SharedTransition
import Ethica.Proofs.LocalKnowledge

namespace Ethica.Proofs.III

open II SharedTransition

namespace ThirdPartyCause

/-- S ranges over imagined scenes involving the same recipient.
We can consider the scene before the change and also remove a
particular intervention while leaving the other actors in place.
Neither comparison reports what happened outside the image. -/
structure Picture (S Y : Type) where
  prior : S → S
  active : S → Y → Prop
  without : S → Y → S
  absent : ∀ s y, ¬ active (without s y) y
  others : ∀ s y z, y ≠ z → (active (without s y) z ↔ active s z)

def turns (up : Bool) (a b : Nat) := if up then a < b else b < a

/-- The observer can miss a change if no tested level separates
the two counts. Only the comparisons actually used need resolution. -/
def separates (tests : List Nat) (a b : Nat) :=
  (a < b → crosses tests a b) ∧ (b < a → crosses tests b a)

namespace Picture

variable {S Y M : Type} (p : Picture S Y)

/-- The pictured transition has the given sign, and taking away
the contribution of y makes a difference in that same direction.
This need not be the only contribution to the transition. -/
def depicts (count : S → Nat) (s : S) (y : Y) (up : Bool) :=
  p.active s y ∧ turns up (count (p.prior s)) (count s) ∧
    turns up (count (p.without s y)) (count s)

def role (count : S → Nat) (y : Y) (s : S) := ∃ up, p.depicts count s y up

/-- The idea accompanying the response may present only part
of the pictured event. Read a cause from that idea if the same
person makes a difference throughout its compatible readings.
This is an identification test, not veridicality of the image. -/
def context (count : S → Nat) (read : S → M) : V.Context S M Y where
  joy s := count (p.prior s) < count s
  sadness s := count s < count (p.prior s)
  withIdea s m := read s = m
  presents m y := ∀ v, m = read v → p.role count y v

def legible (count : S → Nat) (tests : List Nat) (y : Y) (v : S) :=
  separates tests (count (p.prior v)) (count v) ∧
    separates tests (count (p.without v y)) (count v)

theorem causeIff (count : S → Nat) (read : S → M) (s : S) (y : Y) :
    (p.context count read).cause y s ↔ ∀ v, read s = read v → p.role count y v := by
  constructor
  · rintro ⟨m,eq,yes⟩ v same
    exact yes v ((show read s = m from eq).symm.trans same)
  exact fun yes => ⟨_,rfl,yes⟩

variable (count : S → Nat) (feel : Nat → Nat) (tests : List Nat) (positive : Bool)
  (order : ∀ l h, (if positive then feel l < feel h else feel h < feel l) ↔ crosses tests l h)
  {s : S} {y : Y} {up : Bool}

include order in
theorem measured (a b : Nat) :
    turns (if positive then up else !up) (feel a) (feel b) ↔
      turns up a b ∧ separates tests a b := by
  have forward := order a b
  have backward := order b a
  have hi := crossed tests a b
  have lo := crossed tests b a
  cases positive <;> cases up <;> simp [turns,separates] at * <;> grind

include order in
theorem follows :
    p.depicts (feel ∘ count) s y (if positive then up else !up) ↔
      p.depicts count s y up ∧ p.legible count tests y s := by
  simp only [depicts,Function.comp_apply,measured feel tests positive order,legible]
  grind

include order in
theorem roleIff :
    p.role (feel ∘ count) y s ↔ p.role count y s ∧ p.legible count tests y s := by
  constructor
  · rintro ⟨b,act⟩
    let sign := if positive then b else !b
    have eq : (if positive then sign else !sign) = b := by
      cases positive <;> cases b <;> rfl
    rw [← eq] at act
    obtain ⟨yes,clear⟩ := (p.follows count feel tests positive order).mp act
    exact ⟨⟨_,yes⟩,clear⟩
  · rintro ⟨⟨b,yes⟩,clear⟩
    exact ⟨_,(p.follows count feel tests positive order).mpr ⟨yes,clear⟩⟩

include order in
/-- The two gaps can be separated. Does the retained description
still fix this person's role in the recipient's change? Do the
observer's tests distinguish the intervention on those readings?
The same question applies when the recipient is hated (III.24). -/
theorem transfer (read : S → M) (pictured : p.depicts count s y up) :
    (p.context (feel ∘ count) read).attachment y (if positive then up else !up) s ↔
    Profiles.Settled read (p.role count y) s ∧
      ∀ v, read s = read v → p.legible count tests y v := by
  rw [V.Context.attachmentIff,p.causeIff]
  constructor
  · rintro ⟨_,named⟩
    have both v same := (p.roleIff count feel tests positive order).mp (named v same)
    exact ⟨fun v same => propext (iff_of_true ⟨up,pictured⟩ (both v same).1),
      fun v same => (both v same).2⟩
  · rintro ⟨retained,clear⟩
    have now := (p.follows count feel tests positive order).mpr ⟨pictured,clear s rfl⟩
    refine ⟨?_,fun v same => (p.roleIff count feel tests positive order).mpr
      ⟨(retained v same).mp ⟨up,pictured⟩,clear v same⟩⟩
    have sign := now.2.1
    cases positive <;> cases up <;> exact sign

end Picture
end ThirdPartyCause
open ThirdPartyCause

/-- Use the response order of III.21. One identifying
description of the role suffices even if it leaves other parts of
the pictured scene unsettled. The result concerns this intervention
and this change in the loved person. -/
theorem thirdPartyCause {X S Y M : Type} (c : Channel X)
    (p : Picture S Y) (count : S → Nat) (tests : List Nat) (read : S → M)
    {s : S} {y : Y} {up : Bool} (pictured : p.depicts count s y up) :
    (p.context (c.response tests ∘ count) read).attachment y up s ↔
      Profiles.Settled read (p.role count y) s ∧
        ∀ v, read s = read v → p.legible count tests y v :=
  p.transfer count (c.response tests) tests true (c.order tests) read pictured

/-- III.22. The represented capacities and the descriptions of
the actors share one set of imagined scenes. For each scene use
III.21's actual presentation or exclusion of the loved person on
each test, and count the lover's exercises on those occasions.
No level outside the pictured family needs to be realizable. -/
theorem thirdPartyReports {X S Y M Z : Type} {mind : Nat → X → Prop}
    {image : Nat → Prop} {n l : Nat} {token : X}
    (yes : image n) (no : ¬ image l) (change : PowerVariation.new (mind l) (mind n) token)
    (p : Picture S Y) (count : S → Nat) (tests : List Nat) (read : S → M)
    {options : S → Z → Prop} {trial : S → Nat → Nat}
    (capacity : ∀ s, Capacity (options s) (count s))
    (reports : ∀ s, Graded image n l tests (options s) (trial s))
    {s : S} {y : Y} {up : Bool} (pictured : p.depicts count s y up) :
    let power := fun v => exercised mind token tests (trial v)
    (p.context power read).attachment y up s ↔
      Profiles.Settled read (p.role count y) s ∧
        ∀ v, read s = read v → p.legible count tests y v := by
  intro power
  let c : Channel X := ⟨mind n,mind l,token,change⟩
  have eq : power = c.response tests ∘ count := by
    funext v
    exact (counted (mind := mind) yes no change (capacity v) (reports v)).trans
      (c.counts tests _).1.symm
  rw [eq]
  exact thirdPartyCause c p count tests read pictured

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages SupportForImages HinderingImage
open PreservingLove

open SharedTransition

variable {X A W O S N Act K R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K R} {out : Output X K R}
  {d : Trials o Nat} {before : Trials o S} {n j l : Nat} {a e x z : X}
  {excludes : X → X → Prop}

open PreservingLove

/-- The same recipient, carrier and loved object across the initial trial and replay. -/
structure SharedTransition.ReplayEvidence : Prop where
  need : requiresBody r o.subject panel
  base : TrialsOfPower before r panel
  first : TrialsOfPower (atTime d j) r panel
  later : j ≤ n
  shared : background d e x n
  affirm : ∃ u, d.event n o.subject u ∧ f.needs u x
  clear : ¬ veto d o.subject excludes n x
  play : Replay d r panel x e j n
  now : TrialsOfPower (atTime d n) r panel
  controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      control before (atTime d n) r panel z

/-- The contrasting trial excludes that object and interrupts each newly acquired exercise. -/
structure SharedTransition.ExclusionEvidence : Prop where
  inside : partners d before r panel members n
  minimal : ∀ u, members u → indispensable q members u
  against : veto d o.subject excludes l x
  tight : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      conflicts d r excludes l x a
  other : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      ∀ z, d.event n o.subject z → IncludesNature f z x →
        apart r (d.date n) (d.date l) (i.idea z) (i.idea a)

/-- III.22. Obtain the thought used to register the pictured
change from the original love and the two trials of III.21.
The person being credited is an actor within the pictured scene.
No knowledge of the actual external occurrence is inferred. -/
theorem p22 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (love : (encounter d before r panel j e).love x ())
    (replayed : SharedTransition.ReplayEvidence (d := d) (r := r) (panel := panel) (before := before)
      (j := j) (n := n) (e := e) (x := x) (excludes := excludes))
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (contrast : SharedTransition.ExclusionEvidence (d := d) (r := r) (panel := panel) (before := before)
      (members := members) (q := q) (j := j) (n := n) (l := l) (x := x) (excludes := excludes))
    {D Y M Z : Type} (scene : Picture D Y) (count : D → Nat)
    (tests : List Nat) (read : D → M) {options : D → Z → Prop} {trial : D → Nat → Nat}
    (capacity : ∀ v, Capacity (options v) (count v))
    (reports : ∀ v, Graded (fun s => presents d o.subject (signature i) excludes j e s x)
      n l tests (options v) (trial v))
    {s : D} {y : Y} {up : Bool} (pictured : scene.depicts count s y up) :
    pursuit d q t m out (signature i) e n ∧
    ∃ a, new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      let power := fun v => exercised (fun k => thinking (atTime d k) r panel)
        (i.idea a) tests (trial v)
      ((scene.context power read).attachment y up s ↔
        Profiles.Settled read (scene.role count y) s ∧
          ∀ v, read s = read v → scene.legible count tests y v) := by
  obtain ⟨inside,minimal,against,tight,other⟩ := contrast
  obtain ⟨need,base,first,later,shared,affirm,clear,play,now,controlled⟩ := replayed
  obtain ⟨work,a,_,_,_,_,_,_,_,change,yes,no,_⟩ :=
    III.p21 h op reg love need base first later shared affirm clear play now controlled
      view dates law within inside minimal against tight other
  exact ⟨work,a,change,thirdPartyReports (mind := fun k => thinking (atTime d k) r panel)
    yes no change scene count tests read capacity reports pictured⟩

end Ethica.Proofs.III
