import Ethica.Proofs.Reasons
import Ethica.Proofs.ImaginedAffection
import Ethica.Proofs.ReturningImageTests
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.III.ImaginedAffectionTests

open I II PartII Imagery BodilyDispositions ImaginedAffection
open DispositionTests (frame ground ideas inputs account)
open ImageTrials (d hit reg eventIff gone)
open ImageTests (quiet clear)

theorem analysis : FiniteAnalysis frame (fun _ => True) :=
  fullAnalysis.mpr fun _ _ need => .edge need

theorem finiteStock (n : Nat) : bounded d 3 n := by
  refine ⟨List.range 12,?_⟩
  intro z ev u link
  have need : frame.needs z u := by simpa only [IdeaOrder,ideas.faithful] using link
  have eq := (eventIff n z).mp ev
  simp only [frame,inputs] at need
  apply List.mem_range.mpr
  split at eq <;> omega

theorem small (n : Nat) : DetectsOmissions d 3 n :=
  detectsOfBounded d (Witness.labelTests rfl) (finiteStock n)

theorem immediate :
    presents d 3 (signature ideas) quiet 0 6 0 4 ∧
    ∃ z, Actual d account 3 0 z ∧ IncludesNature frame z 4 ∧ Path frame.cause 4 z := by
  have image := (presentationIff d ground reg (hit 4 (.inl rfl)) (Nat.le_refl _)
    (clear 0 4) (small 0)).mpr (fun _ link => ⟨6,(eventIff 0 6).mpr rfl,link⟩)
  obtain ⟨z,_,_,_,now,nature⟩ :=
    imaginedAffection d ground reg image (small 0) (narrowAnalysis analysis (fun _ _ => trivial))
  exact ⟨image,z,now,nature⟩

theorem misses {x : Nat} (old : x = 4 ∨ x = 10) : ¬ Path frame.cause x 9 := by
  let earlier (u : Nat) := u = 4 ∨ u = 10 ∨ (6 ≤ u ∧ u ≤ 8)
  have step {u v : Nat} (edge : frame.cause u v) (prev : earlier u) : earlier v := by
    simp only [frame,inputs] at edge
    unfold earlier at *
    omega
  have reaches {u v : Nat} (path : Path frame.cause u v) (prev : earlier u) : earlier v := by
    induction path with
    | edge link => exact step link prev
    | step link _ ih => exact ih (step link prev)
  intro path
  have bad := reaches path (by unfold earlier; omega)
  exact (by decide : ¬ earlier 9) bad

/-- Even the recurrent motion of II.17C and the equivalence of
orders in II.7 leave a gap. Neither original source is an ancestor
of the current carrier. The richer conceptual marks fail here. -/
theorem recurrence (n : Nat) (pos : 0 < n) (x : Nat) (old : x = 4 ∨ x = 10) :
    (∀ u v, Path frame.cause u v ↔ Path (IdeaOrder frame ideas) (ideas.idea u) (ideas.idea v)) ∧
    ¬ frame.holds (d.date n) x ∧
    presents d 3 ReturningImageTests.marks ReturningImageTests.excludes 0 6 n x ∧
    Actual d account 3 n 9 ∧
    (¬ ∃ z, d.event n 3 z ∧ (IncludesNature frame z x ∨ Path frame.cause x z)) ∧
    ¬ presents d 3 (signature ideas) quiet 0 6 n x := by
  obtain ⟨away,image⟩ := ReturningImageTests.again n pos x old
  obtain ⟨z,_,_,_,now⟩ := carrier d ground reg image
  have nine (u) (ev : d.event n 3 u) : u = 9 := by
    simpa only [ite_eq_right (Nat.ne_of_gt pos)] using (eventIff n u).mp ev
  have no : ¬ ∃ z, d.event n 3 z ∧ (IncludesNature frame z x ∨ Path frame.cause x z) := by
    rintro ⟨u,ev,dep⟩
    rw [nine u ev] at dep
    exact misses old (dep.elim (fun link => .edge link.1) id)
  refine ⟨fun u v => II.byAnalysis ground.cognition ideas analysis u v trivial,away,image,
    nine z now.event ▸ now,no,?_⟩
  intro strong
  obtain ⟨u,_,_,_,here,_,path⟩ := imaginedAffection d ground reg strong (small n)
    (narrowAnalysis analysis (fun _ _ => trivial))
  exact no ⟨u,here.event,.inr path⟩

/-- The same obstruction holds for the companion recalled by
II.18 from the earlier joint encounter. -/
theorem companion :
    presents d 3 (ImageTests.ink 2 4) quiet 0 6 1 4 ∧
    presents d 3 (ImageTests.ink 2 10) quiet 0 6 1 10 ∧
    ¬ ∃ z, d.event 1 3 z ∧ IncludesNature frame z 10 := by
  obtain ⟨_,_,cue,other⟩ := ImageTests.together
  have no := (recurrence 1 (by decide) 10 (.inr rfl)).2.2.2.2.1
  exact ⟨cue,other,fun ⟨z,ev,nature⟩ => no ⟨z,ev,.inl nature⟩⟩

namespace InfiniteStock

abbrev world := ReasonTests.restricted false true
def code : Ideas world := ⟨0,1,Nat.zero_ne_one,id,id,fun _ => rfl,fun _ => 0,fun _ => rfl⟩

/-- All positive modes look alike. A single feature still separates the
one omitted object from every member of this infinite stock. -/
theorem unbounded :
    Ground world ∧ ¬ Discernible world ∧ Detects code (fun x => x ≠ 0) ∧
      ¬ ∃ xs : List Nat, ∀ x : Nat, x ≠ 0 → x ∈ xs := by
  refine ⟨ReasonTests.scopedGround false true,
    fun sep => Bool.false_ne_true ((ReasonTests.globalCosts false true).1.mp sep),?_,?_⟩
  · intro x missing
    have eq : x = 0 := Classical.byContradiction missing
    subst x
    exact ⟨.feature 0,.inl rfl,fun _ pos h => pos (h.resolve_right (fun bad => Bool.false_ne_true bad.1))⟩
  · rintro ⟨xs,all⟩
    have upper (ys : List Nat) : ∃ n : Nat, ∀ x ∈ ys, x < n := by
      induction ys with
      | nil => exact ⟨0,by simp⟩
      | cons a ys ih =>
        obtain ⟨n,lt⟩ := ih
        refine ⟨n+a+1,fun x mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | h
        · omega
        · have := lt x h
          omega
    obtain ⟨n,lt⟩ := upper xs
    have := lt (n+1) (all _ (Nat.succ_ne_zero _))
    omega

end InfiniteStock

namespace Unlabelled

namespace Comparison

variable (keep : Bool)

/-- Keep the recorded events and causes, erasing the labels on modes.
Vary only whether 9 retains the conceptual requirements of 6. -/
def world : Frame Nat Nat (Option DispositionTests.Trial) :=
  { DispositionTests.frame with
    has := fun x _ => x = 0
    needs := if keep then fun e y => frame.needs e y ∨ (e = 9 ∧ frame.needs 6 y)
      else frame.needs }

def code : Ideas (world keep) :=
  ⟨0,1,Nat.zero_ne_one,ideas.idea,ideas.object,ideas.faithful,ideas.aspect,ideas.thinking⟩

def rules : CausalAccount (world keep) :=
  ⟨account.rule,account.exerts,account.produces,account.external,account.present,
    account.covers,account.sufficient⟩

theorem basis : Ground (world keep) := by
  have a4 : A4 (world keep) := by
    intro x y cause
    cases keep
    · exact cause
    · exact Or.inl cause
  have only {x} (sub : Substance (world keep) x) : x = 0 :=
    (sub.2 0 (a4 0 x (Or.inl rfl))).symm
  have zero : Substance (world keep) 0 := by
    refine ⟨Or.inl rfl,?_⟩
    intro u dep
    cases keep <;> simpa [world,frame,inputs] using dep
  refine ⟨?_,a4,⟨none,0,Or.inl rfl,fun _ h => (h.2.1 (only h.1).symm).elim⟩,
    ⟨(rules keep).reasons.substances⟩,fun _ _ sx sy ne => (ne ((only sx).trans (only sy).symm)).elim,
    ?_,?_,ground.abundant,fun _ _ => ⟨0,zero,rfl,rfl⟩,fun _ sub => ⟨0,only sub⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,a4 0 x (Or.inl rfl)⟩
  · exact fun _ _ sx sy _ _ => iff_of_true (only sx) (only sy)
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl

def observer : Observer (code keep) (Option DispositionTests.Trial) where
  act := ImageTrials.observer.act
  before := ImageTrials.observer.before
  asymmetric := ImageTrials.observer.asymmetric
  thinking := ImageTrials.observer.thinking
  now := ImageTrials.observer.now
  actual := ImageTrials.observer.actual
  fidelity := ImageTrials.observer.fidelity
  subject := 3
  a3 := ImageTrials.observer.a3
  focus := ImageTrials.observer.focus
  absent := ImageTrials.observer.absent
  object := (· = 3)
  includes := rfl
  view := ImageTrials.observer.view

def replay : Trials (observer keep) Nat :=
  ⟨d.date,d.actual,d.fidelity,d.event⟩

theorem registered : (replay keep).Registered (rules keep) 3 := by
  have laws (n) : Registration ((replay keep).during n) (rules keep) ((replay keep).event n) :=
    ⟨(ImageTrials.laws n).dated,(ImageTrials.laws n).active,(ImageTrials.laws n).stable⟩
  have ev : (replay keep).event 0 3 6 := (eventIff 0 6).mpr rfl
  exact ⟨laws,⟨0,6,ev,II.p12 _ (basis keep) (laws 0) 3 rfl 6 ev⟩,fun bad => (bad rfl).elim⟩

theorem agree (x y) (test : Test Nat Nat) :
    evaluate (world keep) ((code keep).idea x) test ↔ evaluate (world keep) ((code keep).idea y) test := by
  induction test with
  | feature => simp [evaluate,world,code,ideas]
  | affection => simp [evaluate,world,DispositionTests.frame,Witness.frame,code,ideas]
  | negate _ ih => exact not_congr ih
  | both _ _ left right => exact and_congr left right

end Comparison

abbrev world := Comparison.world false
abbrev code := Comparison.code false
abbrev rules := Comparison.rules false
abbrev observer := Comparison.observer false
abbrev replay := Comparison.replay false
theorem basis : Ground world := Comparison.basis false
theorem registered : replay.Registered rules 3 := Comparison.registered false

/-- Even all Boolean marks of the earlier affection recur. The idea of
the missing source passes no test that distinguishes it from the idea of 3.
The finite stock, the date and the causal analysis have not changed. -/
theorem lostSource :
    Ground world ∧ replay.Registered rules 3 ∧ bounded replay 3 1 ∧
    FiniteAnalysis world (replay.event 1 3) ∧
    presents replay 3 (signature code) quiet 0 6 1 4 ∧
    Actual replay rules 3 1 9 ∧ ¬ DetectsOmissions replay 3 1 ∧ ¬ DetectsEarlier replay 3 1 ∧
    ¬ ∃ z, replay.event 1 3 z ∧ (IncludesNature world z 4 ∨ Path world.cause 4 z) := by
  have now : replay.event 1 3 9 := (eventIff 1 9).mpr rfl
  have need : IdeaOrder world code (code.idea 3) (code.idea 9) := by
    simp only [IdeaOrder,code.faithful]
    exact .inr (.inr (.inl ⟨by decide,by decide,.inr (.inl rfl)⟩))
  have cover : covered replay 3 (signature code) 6 1 := by
    rintro test ⟨x,_,yes⟩
    exact ⟨9,now,3,need,(Comparison.agree false x 3 test).mp yes⟩
  have past : contact replay.event rules replay.date 0 3 4 6 := hit 4 (.inl rfl)
  have before := ((II.p16 basis.cognition (physical replay.event rules replay.date 0) past).2.2 code).2
  have mark : signature code 6 (.negate (.feature 0)) :=
    ⟨4,before,by change ¬ (4 : Nat) + 20 = 0; decide⟩
  have seen := (II.p17 replay basis registered past (.inr rfl) ⟨_,mark⟩
    (by decide : 0 ≤ 1) (excludes := quiet) (clear 1 4)).mpr cover
  have no : ¬ ∃ z, replay.event 1 3 z ∧ (IncludesNature world z 4 ∨ Path world.cause 4 z) := by
    rintro ⟨z,ev,dep⟩
    have eq : z = 9 := (eventIff 1 z).mp ev
    subst z
    exact misses (.inl rfl) (dep.elim (fun h => .edge h.1) id)
  have finite : FiniteAnalysis world (replay.event 1 3) :=
    narrowAnalysis (fullAnalysis.mpr fun _ _ h => .edge h) (fun _ _ => trivial)
  have fails : ¬ DetectsEarlier replay 3 1 := by
    intro detect
    obtain ⟨z,act,origin⟩ := involving replay basis registered seen (fun _ => detect)
    exact no ⟨z,act.event,.inl origin⟩
  exact ⟨basis,registered,finiteStock 1,finite,seen,actual replay basis registered now,
    fun detect => fails (earlier replay detect),fails,no⟩

end Unlabelled

namespace Trace

/-- Compare a reading on which the original impression 6 is a
cause of the later affection 9. Conceptual requirements now follow
all finite paths of causes. The rules exercised on each occasion,
the observer's information, and all dates are unchanged. -/
def causes (x y : Nat) := DispositionTests.frame.cause x y ∨ (x = 6 ∧ y = 9)

def frame : Frame Nat Nat (Option DispositionTests.Trial) :=
  { DispositionTests.frame with cause := causes, needs := fun z x => Path causes x z }

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := DispositionTests.ideas.idea
  object := DispositionTests.ideas.object
  faithful := DispositionTests.ideas.faithful
  aspect := DispositionTests.ideas.aspect
  thinking := DispositionTests.ideas.thinking

def account : CausalAccount frame where
  rule := DispositionTests.account.rule
  exerts := DispositionTests.account.exerts
  produces e req rule u member := .inl (DispositionTests.account.produces e req rule u member)
  external := DispositionTests.account.external
  present := DispositionTests.account.present
  covers := DispositionTests.account.covers
  sufficient := DispositionTests.account.sufficient

private theorem rootOnly {x} (sub : Substance frame x) : x = 0 :=
  (sub.2 0 (.edge (.inl (.inl rfl)))).symm

private theorem first {x y : Nat} (chain : Path causes x y) (zero : y = 0) : x = 0 := by
  have step {u v} (edge : causes u v) (eq : v = 0) : u = 0 := by
    subst v
    simp [causes,DispositionTests.frame,inputs] at edge
    exact edge
  induction chain with
  | edge edge => exact step edge zero
  | step edge _ ih => exact step edge (ih zero)

theorem ground : Ground frame := by
  have zero : Substance frame 0 := ⟨Or.inl rfl,fun _ need => first need rfl⟩
  refine ⟨?_,fun _ _ h => .edge h,⟨none,0,Or.inl rfl,fun _ h => (h.2.1
    (rootOnly h.1).symm).elim⟩,⟨account.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (rootOnly sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,.edge (.inl (.inl rfl))⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [rootOnly sx,rootOnly sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [rootOnly sx,rootOnly sy]
    exact fun _ => Iff.rfl

def observer : Observer ideas (Option DispositionTests.Trial) where
  act := ImageTrials.observer.act
  before := ImageTrials.observer.before
  asymmetric := ImageTrials.observer.asymmetric
  thinking := ImageTrials.observer.thinking
  now := ImageTrials.observer.now
  actual := ImageTrials.observer.actual
  fidelity := ImageTrials.observer.fidelity
  subject := 3
  a3 := ImageTrials.observer.a3
  focus := ImageTrials.observer.focus
  absent := ImageTrials.observer.absent
  object := (· = 3)
  includes := rfl
  view := ImageTrials.observer.view

def d : Trials observer Nat where
  date := ImageTrials.d.date
  actual := ImageTrials.d.actual
  fidelity := ImageTrials.d.fidelity
  event := ImageTrials.d.event

theorem reg : d.Registered account 3 := by
  have laws (n) : Registration (d.during n) account (d.event n) :=
    ⟨(ImageTrials.laws n).dated,(ImageTrials.laws n).active,(ImageTrials.laws n).stable⟩
  have ev : d.event 0 3 6 := (eventIff 0 6).mpr rfl
  exact ⟨laws,⟨0,6,ev,II.p12 _ ground (laws 0) 3 rfl 6 ev⟩,fun bad => (bad rfl).elim⟩

theorem finiteStock (n : Nat) : bounded d 3 n := by
  have atMost {x y} (path : Path causes x y) : x < 12 := by
    have step {u v} (edge : causes u v) : u < 12 := by
      simp only [causes,DispositionTests.frame,inputs] at edge
      omega
    cases path with
    | edge link | step link _ => exact step link
  refine ⟨List.range 12,?_⟩
  intro z _ u dep
  apply List.mem_range.mpr
  apply atMost (y := z)
  simp only [IdeaOrder,ideas.faithful] at dep
  exact dep

theorem small (n : Nat) : DetectsOmissions d 3 n :=
  detectsOfBounded d (Witness.labelTests rfl) (finiteStock n)

/-- Both absent contributors to the old encounter are recovered
through 6. Neither is exercising a rule in the body on this date.
The additional edge is in the causal order, not a new joint hit. -/
theorem restored (n : Nat) (later : 0 < n) (x : Nat) (old : x = 4 ∨ x = 10) :
    ¬ frame.holds (d.date n) 6 ∧ ¬ frame.holds (d.date n) x ∧
    (¬ ∃ z, contact d.event account d.date n 3 x z) ∧
    presents d 3 (signature ideas) quiet 0 6 n x ∧
    Actual d account 3 n 9 ∧ IncludesNature frame 9 x ∧ Path frame.cause x 9 := by
  have past : contact d.event account d.date 0 3 x 6 := hit x old
  have nine (z) (ev : d.event n 3 z) : z = 9 := by
    simpa only [ite_eq_right (Nat.ne_of_gt later)] using (eventIff n z).mp ev
  have newEvent : d.event n 3 9 :=
    (eventIff n 9).mpr (by rw [ite_eq_right (Nat.ne_of_gt later)])
  have image := (presentationIff d ground reg past (Nat.zero_le n)
    (excludes := quiet) (clear n x) (small n)).mpr (by
      intro u link
      refine ⟨9,newEvent,?_⟩
      simp only [IdeaOrder,ideas.faithful] at link ⊢
      exact joinPath link (.edge (.inr ⟨rfl,rfl⟩)))
  have full : FiniteAnalysis frame (fun _ => True) := fullAnalysis.mpr (fun _ _ path => path)
  obtain ⟨z,_,_,_,active,nature,path⟩ := imaginedAffection d ground reg image (small n)
    (narrowAnalysis full (fun _ _ => trivial))
  have eq := nine z active.event
  subst z
  have away : ¬ frame.holds (d.date n) x := gone n later x old
  have absent := (ReturningImageTests.together n later).1
  exact ⟨fun present => absent ((DispositionTests.agrees 6 (by decide) _).mpr present),away,
    fun ⟨_,joint⟩ => away (BodilyDispositions.actual d.event account d.date joint).2.1,
    image,active,nature,path⟩

end Trace
end Ethica.Proofs.III.ImaginedAffectionTests
