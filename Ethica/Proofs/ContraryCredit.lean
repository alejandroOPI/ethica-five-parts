import Ethica.Proofs.OpposedTransition
import Ethica.Proofs.ThirdPartyCause

namespace Ethica.Proofs.III

open II SharedTransition ThirdPartyCause

variable {X S Y M : Type} (c : Channel X) (p : Picture S Y)
    (count : S → Nat) (read : S → M) {s : S} {y : Y} {up : Bool}

namespace ContraryCredit

/-- The same identifying information is needed in III.22 and
III.24. Tests can register the change in the recipient while
missing the difference made by this particular person. -/
theorem exactTest (tests : List Nat) (pictured : p.depicts count s y up) :
    (p.context (c.reverseResponse tests ∘ count) read).attachment y (!up) s ↔
      Profiles.Settled read (p.role count y) s ∧
        ∀ v, read s = read v → p.legible count tests y v :=
  p.transfer count (c.reverseResponse tests) tests false (c.reverseOrder tests) read pictured

/-- Holding the questions fixed, changing which exercise
accompanies a positive reading reverses the attitude, including
the case where neither observer can assign a cause. -/
theorem switch {Z : Type} (other : Channel Z)
    (tests : List Nat) (pictured : p.depicts count s y up) :
    (p.context (c.reverseResponse tests ∘ count) read).attachment y (!up) s ↔
      (p.context (other.response tests ∘ count) read).attachment y up s :=
  (exactTest c p count read tests pictured).trans
    (p.transfer count (other.response tests) tests true (other.order tests) read pictured).symm

/-- Two adjacent levels at the reported endpoint separate it from
every alternative. No bound on the other counts is needed. -/
theorem adjacent (k l : Nat) : separates [k,k+1] l k :=
  ⟨fun less => ⟨k,by simp,less,Nat.le_refl _⟩,
   fun more => ⟨k+1,by simp,Nat.lt_succ_self _,more⟩⟩

/-- When changes in either direction by one are possible,
these are precisely the two indispensable tests. -/
theorem minimal {k : Nat} (pos : 0 < k) (tests : List Nat) :
    (∀ l, separates tests l k) ↔ k ∈ tests ∧ k+1 ∈ tests := by
  constructor
  · intro every
    obtain ⟨i,hi,gt,le⟩ := (every (k-1)).1 (by omega)
    obtain ⟨j,hj,gt',le'⟩ := (every (k+1)).2 (by omega)
    exact ⟨(show i = k by omega) ▸ hi,(show j = k+1 by omega) ▸ hj⟩
  · rintro ⟨a,b⟩ l
    exact ⟨fun less => ⟨k,a,less,Nat.le_refl _⟩,fun more => ⟨k+1,b,Nat.lt_succ_self _,more⟩⟩

end ContraryCredit

/-- III.24. Follow the demonstration of III.22 using the opposite
exercise. Retain the reported final power but leave both its earlier
value and its value without this actor open. At two local levels the
attachment turns entirely on identifying the actor's role. -/
theorem contraryCredit (pictured : p.depicts count s y up)
    (endpoint : ∀ v, read s = read v → count s = count v) :
    let response := c.reverseResponse [count s,count s+1] ∘ count
    (p.context response read).feeling (!up) s ∧
    ((p.context response read).attachment y (!up) s ↔
      Profiles.Settled read (p.role count y) s) := by
  have clear (v) (same : read s = read v) :
      p.legible count [count s,count s+1] y v := by
    rw [endpoint v same]
    exact ⟨ContraryCredit.adjacent _ _,ContraryCredit.adjacent _ _⟩
  have changed := (p.follows count (c.reverseResponse [count s,count s+1]) [count s,count s+1]
    false (c.reverseOrder _) (up := up)).mpr ⟨pictured,clear _ rfl⟩
  refine ⟨?_,(ContraryCredit.exactTest c p count read _ pictured).trans (and_iff_left clear)⟩
  cases up <;> exact changed.2.1

/-- Use the two reports of III.23 and the same intervention as
in III.22. Count the actual exercises on the observer's trials.
The first equivalence works for an arbitrary list. The adjacent
levels guarantee resolution even when the prior and counterfactual
capacities are unknown. -/
theorem reportedCredit {Z : Type} {mind : Nat → X → Prop} {image : Nat → Prop}
    {n l : Nat} {token : X} (yes : image n) (no : ¬ image l)
    (change : PowerVariation.new (mind n) (mind l) token)
    {options : S → Z → Prop} {trial : S → Nat → Nat}
    (capacity : ∀ v, Capacity (options v) (count v))
    (tests : List Nat) (reports : ∀ v, Graded image n l tests (options v) (trial v))
    (pictured : p.depicts count s y up) :
    let power := fun v => exercised mind token tests (trial v)
    ((p.context power read).attachment y (!up) s ↔
      Profiles.Settled read (p.role count y) s ∧
        ∀ v, read s = read v → p.legible count tests y v) ∧
    (tests = [count s,count s+1] → (∀ v, read s = read v → count s = count v) →
      (p.context power read).feeling (!up) s ∧
      ((p.context power read).attachment y (!up) s ↔
        Profiles.Settled read (p.role count y) s)) := by
  intro power
  let channel : Channel X := ⟨mind l,mind n,token,change⟩
  have eq : power = channel.reverseResponse tests ∘ count := by
    funext v
    exact (OpposedTransition.sampled (mind := mind) yes no change (capacity v) (reports v)).trans
      (channel.counts tests _).2.symm
  rw [eq]
  refine ⟨ContraryCredit.exactTest channel p count read tests pictured,?_⟩
  intro levels endpoint
  rw [levels]
  exact contraryCredit channel p count read pictured endpoint

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HinderingImage Coactivation HelpfulImage ImaginedAffection RecallRelief SoughtRelief

variable {X A W O S Act K J T Y : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {q : Scope f Nat} {r : CausalAccount f} {panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n : Nat} {a x u : X}
  {keys : K → Option X} {arch : Archive X J}

open OpposedTransition

/-- III.24. Use the actual release in III.23 and the intervention
argument of III.22. For a known final count the two adjacent tests
reduce attribution to identification of the actor's role. -/
theorem p24 (h : Ground f) (reg : d.Registered r o.subject)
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
    {M B : Type} (scene : Picture T B) (count : T → Nat) (tests : List Nat)
    (read : T → M) {options : T → Y → Prop} {trial : T → Nat → Nat}
    (capacity : ∀ v, Capacity (options v) (count v))
    (reports : ∀ v, Graded (fun k => presents d o.subject (signature i) news j e k x)
      n (n+1) tests (options v) (trial v))
    {s : T} {actor : B} {up : Bool} (pictured : scene.depicts count s actor up) :
    (feeling d (atTime d n) r panel (n+1)).joy () ∧
    let power := fun v => exercised (fun k => thinking (atTime d k) r panel)
      (i.idea a) tests (trial v)
    ((scene.context power read).attachment actor (!up) s ↔
      Profiles.Settled read (scene.role count actor) s ∧
        ∀ v, read s = read v → scene.legible count tests actor v) ∧
    (tests = [count s,count s+1] → (∀ v, read s = read v → count s = count v) →
      (scene.context power read).feeling (!up) s ∧
      ((scene.context power read).attachment actor (!up) s ↔
        Profiles.Settled read (scene.role count actor) s)) := by
  obtain ⟨_,_,_,no,joy,_,c,on,off,token,_⟩ :=
    III.p23 h reg need loss appears hate now after fixed retain tries couple back tests
  have change := c.active
  rw [on,off,token] at change
  exact ⟨joy,reportedCredit scene count read (mind := fun k => thinking (atTime d k) r panel)
    appears no change capacity tests reports pictured⟩

end Ethica.Proofs.III
