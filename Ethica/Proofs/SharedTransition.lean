import Ethica.Proofs.PreservingLove
import Ethica.Proofs.Outlook

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages SupportForImages HinderingImage
open PreservingLove

namespace SharedTransition

variable {X A W O S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {r : CausalAccount f} {d : Trials o S} {panel : X → Prop}

/-- A single exercise available on one report and lost on the
other. Below, III.19 supplies the two repertoires and the thought,
with a contribution from the idea of the carrier. -/
structure Channel (X : Type) where
  yes : X → Prop
  no : X → Prop
  token : X
  active : new no yes token

namespace Channel

variable (c : Channel X)

/-- A separate occasion of imaging for each question about the
pictured body. A level met selects the affirmative trial. In the
reversed reading it selects the trial inhibiting the exercise. -/
def exercise (k n : Nat) := (if k ≤ n then c.yes else c.no) c.token
def reverseExercise (k n : Nat) := (if k ≤ n then c.no else c.yes) c.token

theorem exerciseIff (k n : Nat) : c.exercise k n ↔ k ≤ n := by
  unfold exercise
  split <;> simp_all [c.active.1,c.active.2]

theorem reverseExerciseIff (k n : Nat) : c.reverseExercise k n ↔ n < k := by
  unfold reverseExercise
  split <;> simp_all [c.active.1,c.active.2] <;> omega

noncomputable def response (tests : List Nat) (n : Nat) :=
  amount (fun _ => 1) (fun k => c.exercise k n) tests

noncomputable def reverseResponse (tests : List Nat) (n : Nat) :=
  amount (fun _ => 1) (fun k => c.reverseExercise k n) tests

theorem counts (tests : List Nat) (n : Nat) :
    c.response tests n = slots 0 1 n tests ∧
    c.reverseResponse tests n = slots 1 0 n tests := by
  simp only [response,reverseResponse,c.exerciseIff,c.reverseExerciseIff]
  induction tests with
  | nil => exact ⟨rfl,rfl⟩
  | cons k rest ih =>
    by_cases up : k ≤ n
    · simp [amount,slots,up,Nat.not_lt.mpr up,ih.1,ih.2]
    simp [amount,slots,up,Nat.lt_of_not_ge up,ih.1,ih.2]

theorem order (tests : List Nat) (a b : Nat) :
    c.response tests a < c.response tests b ↔ crosses tests a b := by
  rw [(c.counts tests a).1,(c.counts tests b).1,slotOrder (by decide : 0 < 1)]

theorem reverseOrder (tests : List Nat) (a b : Nat) :
    c.reverseResponse tests b < c.reverseResponse tests a ↔ crosses tests a b := by
  rw [(c.counts tests a).2,(c.counts tests b).2,reverseSlots (by decide : 0 < 1)]

/-- A successful question can use the represented body's exercises
or those of its mind. Only a finite bound on this panel is needed. -/
theorem question (h : Ground f) (need : requiresBody r o.subject panel)
    (probe : TrialsOfPower d r panel) {n : Nat} (cap : Capacity (bodily d r panel) n)
    (k : Nat) :
    (c.exercise k n ↔ Fits (bodily d r panel) k) ∧
    (c.exercise k n ↔ Fits (thinking d r panel) k) := by
  rw [c.exerciseIff,← thresholds h need probe,fitsIffCount cap]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem monotone (tests : List Nat) {a b : Nat} (le : a ≤ b) :
    c.response tests a ≤ c.response tests b := by
  exact Nat.le_of_not_gt (fun rev => Nat.not_lt_of_ge le
    (crossed tests b a ((c.order _ _ _).mp rev)))

/-- Two joys starting at a, or two sorrows starting at b. Only
a question distinguishing the two ends of the compared changes is
needed to make the larger one felt more strongly. -/
theorem anchored (tests : List Nat) (a m b : Nat) (lo : a ≤ m) (hi : m ≤ b) :
    (c.response tests m - c.response tests a < c.response tests b - c.response tests a ↔
      crosses tests m b) ∧
    (c.response tests b - c.response tests m < c.response tests b - c.response tests a ↔
      crosses tests a m) := by
  rw [← c.order,← c.order]
  have := c.monotone tests lo
  have := c.monotone tests hi
  omega

/-- Equal questions on different occasions each count once. A
single step in capacity therefore reveals their exact frequency. -/
theorem step (tests : List Nat) (n : Nat) :
    c.response tests (n+1) = c.response tests n + tests.count (n+1) := by
  rw [(c.counts _ _).1,(c.counts _ _).1]
  induction tests with
  | nil => rfl
  | cons k rest ih =>
    rw [slots,slots,List.count_cons]
    by_cases same : k = n+1
    · subst k
      simp [ih,Nat.not_succ_le_self]
      omega
    by_cases le : k ≤ n
    · simp [le,Nat.le_succ_of_le le,same,ih]
      omega
    have gt : ¬ k ≤ n+1 := by omega
    simp [le,gt,same,ih]

end Channel

/-- Test *all* changes on the bounded scale, not just changes
from a common start. Truncated subtraction gives the joyful
component. Reversing endpoints gives the painful component. -/
def Tracks (power : Nat → Nat) (bound : Nat) :=
  ∀ a b u v, a ≤ bound → b ≤ bound → u ≤ bound → v ≤ bound →
    (power b - power a < power v - power u ↔ b - a < v - u)

def Uniform (tests : List Nat) (bound : Nat) :=
  ∃ w, 0 < w ∧ ∀ n, n < bound → tests.count (n+1) = w

namespace Channel

variable (c : Channel X)

/-- Each of the tests from 1 to bound has to occur equally often
and at least once. The number of trivial or unattainable questions
does not matter. -/
theorem uniformIff (tests : List Nat) (bound : Nat) :
    Tracks (c.response tests) bound ↔ Uniform tests bound := by
  constructor
  · intro all
    by_cases empty : bound = 0
    · exact ⟨1,by decide,fun n lt => by omega⟩
    refine ⟨tests.count 1,?_,?_⟩
    · have pos := (all 0 0 0 1 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (by omega)).mpr (by decide)
      rw [c.step tests 0,Nat.zero_add] at pos
      omega
    intro n lt
    have low := all n (n+1) 0 1 (by omega) lt (Nat.zero_le _) (by omega)
    have high := all 0 1 n (n+1) (Nat.zero_le _) (by omega) (by omega) lt
    rw [c.step tests n,c.step tests 0,Nat.zero_add] at low high
    omega
  rintro ⟨w,pos,freq⟩
  have linear (n) (le : n ≤ bound) :
      c.response tests n = c.response tests 0 + w * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [c.step,freq n le,ih (by omega),Nat.mul_succ,Nat.add_assoc]
  intro a b u v ha hb hu hv
  rw [linear a ha,linear b hb,linear u hu,linear v hv,Nat.add_sub_add_left,
    Nat.add_sub_add_left,← Nat.mul_sub,← Nat.mul_sub,Nat.mul_lt_mul_left pos]

end Channel

variable {Y : Type} {tests : List Nat} {object : Y → Prop} {N n l : Nat}
  {image : Nat → Prop} {trial : Nat → Nat}

/-- The observer is shown one of the two reports of III.19 at
each tested level. The image affirms the loved thing at this level
exactly when its represented body admits that many actions.
This is the interpretation of preservation by degrees. The test
requires no information about levels outside the list. -/
structure Graded (image : Nat → Prop) (n l : Nat) (tests : List Nat)
    (object : Y → Prop) (trial : Nat → Nat) : Prop where
  pair : ∀ k ∈ tests, trial k = n ∨ trial k = l
  reads : ∀ k ∈ tests, image (trial k) ↔ Fits object k

/-- Measure exercises of an actual thought at the trials used.
The same exercise counts separately on different occasions.
No assumption is made about the observer's remaining thoughts. -/
noncomputable def exercised (mind : Nat → X → Prop) (token : X) (tests : List Nat)
    (trial : Nat → Nat) :=
  amount (fun _ => 1) (fun k => mind (trial k) token) tests

theorem counted {mind : Nat → X → Prop} {token : X}
    (yes : image n) (no : ¬ image l) (change : new (mind l) (mind n) token)
    (count : Capacity object N) (report : Graded image n l tests object trial) :
    exercised mind token tests trial = slots 0 1 N tests := by
  unfold exercised
  induction tests with
  | nil => rfl
  | cons k rest ih =>
    have aft := ih ⟨fun j mem => report.pair j (.tail k mem),
      fun j mem => report.reads j (.tail k mem)⟩
    have read := (report.reads k (.head _)).trans (fitsIffCount count k)
    rw [amount,slots,aft]
    rcases report.pair k (.head _) with good|bad
    · rw [good] at read ⊢
      simp [change.1,read.mp yes]
    rw [bad] at read ⊢
    simp [change.2,mt read.mpr no]

/-- If the represented person is also modelled by registered trials,
the same questions measure that person's power of thought by III.11. -/
theorem Graded.mental (h : Ground f) (need : requiresBody r o.subject panel)
    (probe : TrialsOfPower d r panel)
    (report : Graded image n l tests (bodily d r panel) trial) :
    Graded image n l tests (thinking d r panel) trial :=
  ⟨report.pair,fun k mem => (report.reads k mem).trans (thresholds h need probe k)⟩

/-- A local result for two actual represented trials. The lover's
exercise increases exactly when some question detects a new level
of thought in the represented person. Swapping the trials tests loss.
No answers at intermediate levels need be available. -/
theorem detects {T : Type} {d' : Trials o T} {m : Nat} {next : Nat → Nat}
    {Z : Type} {mind : Nat → Z → Prop} {token : Z}
    (yes : image n) (no : ¬ image l) (change : new (mind l) (mind n) token)
    (h : Ground f) (need : requiresBody r o.subject panel)
    (first : TrialsOfPower d r panel) (last : TrialsOfPower d' r panel)
    (start : Capacity (bodily d r panel) N) (finish : Capacity (bodily d' r panel) m)
    (old : Graded image n l tests (bodily d r panel) trial)
    (fresh : Graded image n l tests (bodily d' r panel) next) :
    exercised mind token tests trial < exercised mind token tests next ↔
      ∃ k ∈ tests, ¬ Fits (thinking d r panel) k ∧ Fits (thinking d' r panel) k := by
  rw [counted yes no change start old,counted yes no change finish fresh,
    slotOrder (by decide : 0 < 1)]
  simp only [crosses,← thresholds h need first,← thresholds h need last,
    fitsIffCount start,fitsIffCount finish,Nat.not_le]

/-- The direction of both changes, the dependence of strength
on a common starting point, and the exact condition for unrestricted
comparisons on this scale. A low-to-high comparison reads joy.
Read the same inequality from high to low for sadness. -/
def Comparisons (power : Nat → Nat) (tests : List Nat) (bound : Nat) :=
  (∀ a b, a ≤ bound → b ≤ bound → (power a < power b ↔ crosses tests a b)) ∧
  (∀ a m b, a ≤ m → m ≤ b → b ≤ bound →
    (power m - power a < power b - power a ↔ crosses tests m b) ∧
    (power b - power m < power b - power a ↔ crosses tests a m)) ∧
  (Tracks power bound ↔ Uniform tests bound)

/-- No comparison depends on the exercises on other days. In
particular, the reports for different questions may use the same
day when the same answer recurs. -/
theorem compareReports {mind : Nat → X → Prop} {token : X}
    (yes : image n) (no : ¬ image l) (change : new (mind l) (mind n) token)
    {options : Nat → Y → Prop} {read : Nat → Nat → Nat}
    (capacities : ∀ k, k ≤ N → Capacity (options k) k)
    (reports : ∀ k, k ≤ N → Graded image n l tests (options k) (read k)) :
    Comparisons (fun k => exercised mind token tests (read k)) tests N := by
  let c : Channel X := ⟨mind n,mind l,token,change⟩
  have eq (k) (le : k ≤ N) : exercised mind token tests (read k) = c.response tests k :=
    (counted yes no change (capacities k le) (reports k le)).trans (c.counts tests k).1.symm
  refine ⟨?_,?_,?_⟩
  · intro a b ha hb
    dsimp only
    rw [eq a ha,eq b hb,c.order]
  · intro a m b lo hi hb
    dsimp only
    rw [eq a (by omega),eq m (by omega),eq b hb]
    exact c.anchored _ _ _ _ lo hi
  rw [← c.uniformIff]
  constructor
  · intro ok a b u v ha hb hu hv
    rw [← eq a ha,← eq b hb,← eq u hu,← eq v hv]
    exact ok a b u v ha hb hu hv
  intro ok a b u v ha hb hu hv
  dsimp only
  rw [eq a ha,eq b hb,eq u hu,eq v hv]
  exact ok a b u v ha hb hu hv

end SharedTransition

open SharedTransition

variable {X A W O S N Act K R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K R} {out : Output X K R}
  {d : Trials o Nat} {before : Trials o S} {n j l : Nat} {a e x z : X}
  {excludes : X → X → Prop}

/-- III.21. Use the two reports of III.19 as tests of degrees
of preservation in a pictured body. Count actual exercises of one
thought supported by the lover's effort. The premise on reports
only concerns the image, never the gain or loss of this thought.
Repeated questions count as distinct occasions. -/
theorem p21 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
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
    pursuit d q t m out (signature i) e n ∧
    ∃ a z, Path f.cause x a ∧ Actual d r o.subject n z ∧ IncludesNature f z x ∧
      toward q t m out (i.idea o.subject) (i.idea z) (d.date n) ∧
      decisive r (d.date n) (d.date l) (i.idea z) (i.idea a) ∧
      new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      presents d o.subject (signature i) excludes j e n x ∧
      ¬ presents d o.subject (signature i) excludes j e l x ∧
      ∀ (Y : Type) (tests : List Nat) (bound : Nat) (options : Nat → Y → Prop)
        (read : Nat → Nat → Nat),
      (∀ k, k ≤ bound → Capacity (options k) k) →
      (∀ k, k ≤ bound → Graded (fun s => presents d o.subject (signature i) excludes j e s x)
        n l tests (options k) (read k)) →
      Comparisons (fun k => exercised (fun s => thinking (atTime d s) r panel)
        (i.idea a) tests (read k)) tests bound := by
  obtain ⟨yes,effort,_,no,_,_,a,z,path,act,origin,direction,up,change,source⟩ :=
    III.p19 h op reg love need base first later shared affirm clear play now controlled
      view dates law within inside minimal against tight other
  refine ⟨effort,a,z,path,act,origin,direction,source,up,change,yes,no,?_⟩
  intro Y tests bound options read caps reports
  exact compareReports (mind := fun s => thinking (atTime d s) r panel)
    yes no change caps reports

end Ethica.Proofs.III
