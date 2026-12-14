import Ethica.Proofs.SoughtRelief
import Ethica.Proofs.SharedTransition

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HinderingImage Coactivation HelpfulImage ImaginedAffection RecallRelief SoughtRelief

variable {X A W O S Act K J T Y : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {q : Scope f Nat} {r : CausalAccount f} {panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n : Nat} {a x u : X}
  {keys : K → Option X} {arch : Archive X J}

namespace OpposedTransition

/-- Track the particular thought even when other responses change.
Its gain and a net gain of power are separate questions. -/
theorem returnsIff (h : Ground f) (need : requiresBody r o.subject panel)
    (loss : Constraint d before r panel n x a u)
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (ready : ∃ req, r.rule a req ∧ req u ∧
      ∀ v, req v → v ≠ u → r.exerts (d.date (n+1)) v a) :
    new (thinking (atTime d n) r panel) (thinking (atTime d (n+1)) r panel) (i.idea a) ↔
      r.exerts (d.date (n+1)) u a := by
  rw [← recovered h need loss now after fixed ready,← releases h need now after fixed]
  constructor
  · rintro ⟨yes,_⟩
    obtain ⟨b,hit,eq⟩ := (correspondence h need after _).mp yes
    have id : b = a := by simpa only [i.faithful] using congrArg i.object eq
    exact ⟨id ▸ hit,loss.2.1.2⟩
  exact fun hit => (helped h need now after fixed hit).1

/-- Every carrier of a diagnostic mark excludes the object and
identifies the previously blocked effect. No supply is stipulated. -/
def outlet (d : Trials o Nat) (n : Nat) (a x : X)
    (arch : Archive X J) (code : X → J → Prop) (news : X → X → Prop) :=
  ∀ cue y, arch.imaged n cue y → (∀ w, f.holds w y → ¬ f.holds w x) →
    ∃ k, arch.code y k ∧ ∀ z, d.event (n+1) o.subject z → code z k →
      news z x ∧ z = a

theorem release {code : X → J → Prop} {news : X → X → Prop}
    (tries : Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x)
    (couple : ∀ cue, Request q t m out keys (i.idea o.subject) (d.date n) cue →
      ∀ k, arch.active n cue k → carries d o.subject code (n+1) k)
    (back : outlet d n a x arch code news) :
    news a x ∧ d.event (n+1) o.subject a := by
  obtain ⟨cue,y,asked,imaged,against⟩ := tries
  obtain ⟨k,key,diagnostic⟩ := back cue y imaged against
  obtain ⟨z,event,mark⟩ := couple cue asked k (imaged k key)
  obtain ⟨sign,rfl⟩ := diagnostic z event mark
  exact ⟨sign,event⟩

/-- Strict comparison of affect sizes uses a fixed starting
state. The two differences in a pair concern the same direction.
One response can be flat even while the pictured powers differ. -/
def Inverts (depicted reaction : T → Nat) :=
  (∀ a b, reaction b < reaction a ↔ depicted a < depicted b) ∧
  ∀ start a b,
    (reaction start - reaction a < reaction start - reaction b ↔
      depicted a - depicted start < depicted b - depicted start) ∧
    (reaction a - reaction start < reaction b - reaction start ↔
      depicted start - depicted a < depicted start - depicted b)

theorem invertsIff (depicted reaction : T → Nat) :
    Inverts depicted reaction ↔ (∀ a b, reaction b < reaction a ↔ depicted a < depicted b) := by
  refine ⟨And.left,fun order => ⟨order,?_⟩⟩
  intro start a b
  have first := order a start
  have second := order start a
  have third := order b start
  have fourth := order start b
  have fifth := order a b
  have sixth := order b a
  constructor <;> omega

/-- These are the powers as pictured. Accuracy concerning the
other person's actual capacities is not required. -/
def detects (tests : List Nat) (pictured : T → Y → Prop) :=
  ∀ a b, moreWays (pictured a) (pictured b) →
    ∃ k ∈ tests, ¬ Fits (pictured a) k ∧ Fits (pictured b) k

open SharedTransition

theorem crossedTests (c : Channel X) (tests : List Nat)
    {pictured : T → Y → Prop} {size : T → Nat} (count : ∀ s, Capacity (pictured s) (size s))
    (a b : T) :
    c.reverseResponse tests (size b) < c.reverseResponse tests (size a) ↔
      ∃ k ∈ tests, ¬ Fits (pictured a) k ∧ Fits (pictured b) k := by
  rw [c.reverseOrder]
  simp only [crosses,fitsIffCount (count a),fitsIffCount (count b),Nat.not_le]

theorem fidelity (c : Channel X) (tests : List Nat)
    {pictured : T → Y → Prop} {size : T → Nat} (count : ∀ s, Capacity (pictured s) (size s)) :
    Inverts size (fun s => c.reverseResponse tests (size s)) ↔ detects tests pictured := by
  rw [invertsIff]
  have growth (a b : T) : moreWays (pictured a) (pictured b) ↔ size a < size b := by
    simp only [moreWays,fitsIffCount (count a),fitsIffCount (count b)]
    exact ⟨fun ⟨_,yes,no⟩ => by omega,fun up => ⟨_,Nat.le_refl _,Nat.not_le.mpr up⟩⟩
  exact ⟨fun ok a b rise => (crossedTests c tests count a b).mp
    ((ok a b).mpr ((growth a b).mp rise)),fun all a b =>
      ⟨fun lt => crossed _ _ _ ((c.reverseOrder tests _ _).mp lt),
      fun rise => (crossedTests c tests count a b).mpr (all a b ((growth a b).mpr rise))⟩⟩

/-- A level is affirmed precisely on the trial suppressing the
thought. Count exercises at the reported trials themselves. -/
theorem sampled {mind : Nat → X → Prop} {token : X} {image : Nat → Prop}
    {l N : Nat} {tests : List Nat} {trial : Nat → Nat} {object : Y → Prop}
    (yes : image n) (no : ¬ image l) (change : new (mind n) (mind l) token)
    (count : Capacity object N) (report : Graded image n l tests object trial) :
    exercised mind token tests trial = slots 1 0 N tests := by
  unfold exercised
  induction tests with
  | nil => rfl
  | cons k rest ih =>
    have tail := ih ⟨fun j mem => report.pair j (.tail k mem),
      fun j mem => report.reads j (.tail k mem)⟩
    have read := (report.reads k (.head _)).trans (fitsIffCount count k)
    rw [amount,slots,tail]
    rcases report.pair k (.head _) with alert|safe
    · rw [alert] at read ⊢
      simp [change.2,read.mp yes]
    rw [safe] at read ⊢
    simp [change.1,mt read.mpr no]

/-- Compare also changes with *different* starting points. For
the full scale to work, each effective question has to be asked
equally often and at least once. The direction is reversed. -/
theorem allStarts (c : Channel X) (tests : List Nat) (bound : Nat) :
    (∀ a b u v, a ≤ bound → b ≤ bound → u ≤ bound → v ≤ bound →
      (c.reverseResponse tests a - c.reverseResponse tests b <
       c.reverseResponse tests u - c.reverseResponse tests v ↔ b - a < v - u)) ↔
      Uniform tests bound := by
  have complement (a b) : c.reverseResponse tests a - c.reverseResponse tests b =
      c.response tests b - c.response tests a := by
    rw [(c.counts _ _).2,(c.counts _ _).2,(c.counts _ _).1,(c.counts _ _).1]
    have := pairedSlots 0 1 a tests
    have := pairedSlots 0 1 b tests
    omega
  simp only [complement]
  exact c.uniformIff _ _

/-- III.23S. Apply both tests to the very same pictured change.
Open, faithfully copied marks despite hatred are an extra
condition of III.27. No net pleasure follows. -/
theorem conflict (c : Channel X) (tests : List Nat) (d : Rehearsal) :
    let first := d.depicted.number (fun _ => False)
    let last := d.depicted.number d.shown
    (c.reverseResponse tests first < c.reverseResponse tests last →
      0 < d.response.pain) ∧
    (c.reverseResponse tests last < c.reverseResponse tests first →
      0 < d.response.joy) := by
  intro first last
  have copy := (III.imitationDisplay d.toDisplay d.alike d.accurate d.openMarks).2.2
  obtain ⟨gain,loss,joy,sadness⟩ := d.depicted.direction d.shown
  exact ⟨fun up => copy.2.mpr (sadness.mpr (loss.mpr
    (crossed tests last first ((c.reverseOrder tests _ _).mp up)))),
    fun down => copy.1.mpr (joy.mpr (gain.mpr
    (crossed tests first last ((c.reverseOrder tests _ _).mp down))))⟩

private theorem asymmetric {P Q : X → Prop} (up : moreWays P Q) : ¬ moreWays Q P := by
  have shrink {R : X → Prop} {j k : Nat} (le : j ≤ k) (fit : Fits R k) : Fits R j := by
    obtain ⟨f,ok,inj⟩ := fit
    exact ⟨fun i => f (i.castLE le),fun i => ok _,fun i j eq =>
      Fin.ext (congrArg (fun t : Fin k => t.val) (inj eq))⟩
  obtain ⟨k,on,off⟩ := up
  rintro ⟨l,yes,no⟩
  exact (Nat.le_total k l).elim (fun le => off (shrink le yes)) (fun le => no (shrink le on))

/-- A report can have arbitrarily many options. Only the tested
occasions enter the sum. If the left exercises include all right
exercises, one strict addition is necessary and sufficient. -/
private theorem tally {P Q : Nat → Prop} {tests : List Nat}
    (inc : ∀ k ∈ tests, P k → Q k) :
    amount (fun _ => 1) P tests ≤ amount (fun _ => 1) Q tests ∧
    (amount (fun _ => 1) P tests < amount (fun _ => 1) Q tests ↔
      ∃ k ∈ tests, ¬ P k ∧ Q k) := by
  induction tests with
  | nil => simp [amount]
  | cons k rest ih =>
    obtain ⟨le,lt⟩ := ih (fun j mem => inc j (.tail _ mem))
    have head := inc k (.head _)
    simp only [amount,List.mem_cons,or_and_right,exists_or,exists_eq_left,← lt]
    by_cases p : P k
    · simp [p,head p,le]
    by_cases q : Q k
    · simp [p,q] <;> omega
    simp [p,q,le]

/-- A test distinguishing the two reports fixes the direction of
every other difference, since smaller finite families always fit.
No assigned size of either repertoire is needed. -/
theorem gradedOrder {mind : Nat → X → Prop} {token : X} {image : Nat → Prop}
    {l : Nat} {tests : List Nat} {fewer more : Y → Prop} {left right : Nat → Nat}
    (yes : image n) (no : ¬ image l) (change : new (mind n) (mind l) token)
    (lo : Graded image n l tests fewer left) (hi : Graded image n l tests more right) :
    exercised mind token tests right < exercised mind token tests left ↔
      ∃ k ∈ tests, ¬ Fits fewer k ∧ Fits more k := by
  have read {p : Y → Prop} {trial} (g : Graded image n l tests p trial)
      (k) (mem : k ∈ tests) : mind (trial k) token ↔ ¬ Fits p k := by
    rw [← g.reads k mem]
    rcases g.pair k mem with eq|eq <;> simp [eq,yes,no,change.1,change.2]
  unfold exercised
  constructor
  · intro gain
    apply Classical.byContradiction
    intro none
    apply Nat.not_lt_of_le _ gain
    apply (tally (P := fun k => mind (left k) token) (Q := fun k => mind (right k) token) _).1
    intro k mem hit
    exact (read hi k mem).mpr fun fits => none ⟨k,mem,(read lo k mem).mp hit,fits⟩
  · rintro ⟨k,mem,off,on⟩
    have up : moreWays fewer more := ⟨k,on,off⟩
    have inc (j) (test : j ∈ tests) (hit : mind (right j) token) : mind (left j) token :=
      (read lo j test).mpr fun fits => asymmetric up ⟨j,fits,(read hi j test).mp hit⟩
    exact (tally inc).2.mpr ⟨k,mem,fun yes => (read hi k mem).mp yes on,(read lo k mem).mpr off⟩

/-- On each tested occasion, compare the observer's entire repertoire.
Read the observations in reverse to test the other direction of III.23.
A repeated observation at the same date cannot give a strict passage. -/
theorem passage {image : Nat → Prop} {tests : List Nat} {fewer more : Y → Prop}
    {left right : Nat → Nat} (yes : image n) (no : ¬ image (n+1))
    (gain : (feeling d (atTime d n) r panel (n+1)).joy ())
    (lo : Graded image n (n+1) tests fewer left)
    (hi : Graded image n (n+1) tests more right) (k) (tested : k ∈ tests) :
    (¬ Fits fewer k ∧ Fits more k) ↔
      (feeling d (atTime d (right k)) r panel (left k)).joy () ∧
      (feeling d (atTime d (left k)) r panel (right k)).sadness () := by
  have up : moreWays (thinking (atTime d n) r panel)
      (thinking (atTime d (n+1)) r panel) := gain
  have flat (l) : ¬ moreWays (thinking (atTime d l) r panel) (thinking (atTime d l) r panel) :=
    fun ⟨_,on,off⟩ => off on
  rw [← lo.reads k tested,← hi.reads k tested]
  rcases lo.pair k tested with a|a <;> rcases hi.pair k tested with b|b <;>
    simp only [a,b,feeling] <;> simp [yes,no,up,asymmetric up,flat]

end OpposedTransition

open SharedTransition OpposedTransition

/-- III.23. The two responses are drawn from the constraint in
III.13 and the attempted exclusion with relief in III.20. Each
tested level of the pictured person's powers is a separate occasion.
Meeting it presents the hated object in the constraining condition.
Failing it presents an exclusion. This interpretation of partial
destruction is additional to the account of relief. The order
on reports uses no finite capacity. The final calibration by
numerical size is conditional on a capacity for each picture. -/
theorem p23 (h : Ground f) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel)
    (loss : Constraint d before r panel n x a u)
    {j : Nat} {e : X} {news : X → X → Prop}
    (appears : presents d o.subject (signature i) news j e n x)
    (hate : (feeling d before r panel n).hate x ())
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (retain : retainedRules d r panel n)
    {code : X → J → Prop}
    (tries : Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x)
    (couple : ∀ cue, Request q t m out keys (i.idea o.subject) (d.date n) cue →
      ∀ k, arch.active n cue k → carries d o.subject code (n+1) k)
    (back : outlet d n a x arch code news)
    (tests : List Nat) :
    r.exerts (d.date (n+1)) u a ∧
    news a x ∧
    veto d o.subject news (n+1) x ∧ ¬ presents d o.subject (signature i) news j e (n+1) x ∧
    (feeling d (atTime d n) r panel (n+1)).joy () ∧
    (∀ {Y : Type} {fewer more : Y → Prop} {left right : Nat → Nat},
      Graded (fun l => presents d o.subject (signature i) news j e l x)
        n (n+1) tests fewer left →
      Graded (fun l => presents d o.subject (signature i) news j e l x)
        n (n+1) tests more right →
      (exercised (fun l => thinking (atTime d l) r panel) (i.idea a) tests right <
        exercised (fun l => thinking (atTime d l) r panel) (i.idea a) tests left ↔
        ∃ k ∈ tests, ¬ Fits fewer k ∧ Fits more k) ∧
      ∀ k ∈ tests, (¬ Fits fewer k ∧ Fits more k) ↔
        (feeling d (atTime d (right k)) r panel (left k)).joy () ∧
        (feeling d (atTime d (left k)) r panel (right k)).sadness ()) ∧
    ∃ c : Channel X, c.yes = thinking (atTime d (n+1)) r panel ∧
      c.no = thinking (atTime d n) r panel ∧ c.token = i.idea a ∧
      ∀ {T Y : Type} {pictured : T → Y → Prop} {size : T → Nat},
      (∀ s, Capacity (pictured s) (size s)) →
      (∀ s k, c.reverseExercise k (size s) ↔ ¬ Fits (pictured s) k) ∧
      (∀ s v, c.reverseResponse tests (size v) < c.reverseResponse tests (size s) ↔
        ∃ k ∈ tests, ¬ Fits (pictured s) k ∧ Fits (pictured v) k) ∧
      (Inverts size (fun s => c.reverseResponse tests (size s)) ↔ detects tests pictured) ∧
      ∀ s read, Graded (fun l => presents d o.subject (signature i) news j e l x)
        n (n+1) tests (pictured s) read →
        exercised (fun l => thinking (atTime d l) r panel) (i.idea a) tests read =
          c.reverseResponse tests (size s) := by
  obtain ⟨sign,event⟩ := release tries couple back
  have stop : veto d o.subject news (n+1) x := ⟨a,event,sign⟩
  have gain : new (bodily (atTime d n) r panel) (bodily (atTime d (n+1)) r panel) a :=
    ⟨⟨loss.2.1.1.1,(),(ImaginedAffection.actual d h reg event).input⟩,loss.2.1.2⟩
  have joy := (joyOfRelease h hate need now after fixed retain).mpr
    ⟨a,by rw [← releases h need now after fixed]; exact gain⟩
  obtain ⟨act,_,_,_,_,⟨⟨_,_,mem,work⟩,_⟩,_⟩ := helped h need now after fixed gain
  let c : Channel X := ⟨_,_,_,act⟩
  have no : ¬ presents d o.subject (signature i) news j e (n+1) x := defeated d h reg stop
  refine ⟨work _ mem,sign,stop,no,joy,
    fun lo hi => ⟨gradedOrder (mind := fun l => thinking (atTime d l) r panel)
      appears no act lo hi,passage appears no joy lo hi⟩,c,rfl,rfl,rfl,?_⟩
  intro T Y pictured size count
  refine ⟨?_,crossedTests c tests count,fidelity c tests count,?_⟩
  · intro s k
    rw [c.reverseExerciseIff,fitsIffCount (count s),Nat.not_le]
  intro s read report
  exact (sampled (mind := fun l => thinking (atTime d l) r panel)
    appears no act (count s) report).trans (c.counts tests _).2.symm

end Ethica.Proofs.III
