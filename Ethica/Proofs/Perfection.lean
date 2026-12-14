import Ethica.Proofs.SelfLove
import Ethica.Proofs.Attributes

namespace Ethica.Proofs.V

open PartI.Reality

variable {S O A X W : Type}

def activity (view : S → O) (q : S → Prop) := III.Active (appraisalOf view q)
def passivity (view : S → O) (q : S → Prop) := III.Passive (appraisalOf view q)

theorem activityIff (view : S → O) (q : S → Prop) :
    activity view q ↔ PartII.Determines view q := (III.reportIff (appraisalOf view q)).1

theorem passiveIff (view : S → O) (q : S → Prop) :
    passivity view q ↔ ¬ activity view q := by
  rw [activityIff]
  exact (III.reportIff (appraisalOf view q)).2

/-- Changing the interpretation, while keeping its support,
cannot alter the comparison of action with passion. -/
theorem sameStatus (j : II.Judgment S O Prop) :
    (activity j.signal j.reality ↔ III.Active j) ∧
    (passivity j.signal j.reality ↔ III.Passive j) :=
  ⟨(activityIff _ _).trans (III.reportIff j).1.symm,
   (III.reportIff (appraisalOf j.signal j.reality)).2.trans (III.reportIff j).2.symm⟩

/-- Compare the same possible effects in the two conditions.
No finite total is required. -/
theorem actionAndPassion (before after : S → O) :
    (IV.extendsPower (activity before) (activity after) ↔ IV.adds before after) ∧
    (IV.extendsPower (activity before) (activity after) ↔
      IV.extendsPower (passivity after) (passivity before)) := by
  constructor
  · rw [(IV.rationalQuestions before after).2.2.1]
    simp only [IV.extendsPower,IV.improves,activityIff]
  · simp only [IV.extendsPower,passiveIff,Classical.not_not]
    constructor
    · rintro ⟨keep,q,now,was⟩
      exact ⟨fun k h old => h (keep k old),q,was,now⟩
    · rintro ⟨fewer,q,was,now⟩
      exact ⟨fun k old => Classical.byContradiction fun h => fewer k h old,q,now,was⟩

/-- An encounter expresses a profile of attributes. The subject's
own contribution registers the encounter under each attribute
belonging to its nature. This is the interpretive link to III.3. -/
def register (field : S → A → Prop) (has : A → Prop) (s : S) (a : A) :=
  has a ∧ field s a

/-- Can each expression vary while the rest are held fixed? -/
def variesAlone (field : S → A → Prop) (a : A) :=
  ∃ s t, field s a ∧ ¬ field t a ∧ ∀ b, b ≠ a → field s b = field t b

def isolates (field : S → A → Prop) := ∀ a, variesAlone field a

theorem registerKeeps (field : S → A → Prop) {first second : A → Prop}
    (incl : ∀ a, first a → second a) :
    ∀ q, activity (register field first) q → activity (register field second) q := by
  intro q old
  apply (activityIff _ _).mpr
  intro s t same
  apply (activityIff _ _).mp old
  funext a
  exact propext ⟨fun h => ⟨h.1,(Eq.mp (congrFun same a) ⟨incl a h.1,h.2⟩).2⟩,
    fun h => ⟨h.1,(Eq.mpr (congrFun same a) ⟨incl a h.1,h.2⟩).2⟩⟩

theorem readsAspect (field : S → A → Prop) (sep : isolates field)
    (has : A → Prop) (a : A) :
    activity (register field has) (fun s => field s a) ↔ has a := by
  rw [activityIff]
  constructor
  · intro known
    apply Classical.byContradiction
    intro absent
    obtain ⟨s,t,yes,no,other⟩ := sep a
    have same : register field has s = register field has t := by
      funext b
      by_cases eq : b = a
      · subst b
        simp [register,absent]
      · unfold register
        rw [other _ eq]
    exact no (Eq.mp (known s t same) yes)
  · intro feature s t same
    simpa only [register,and_iff_right feature] using congrFun same a

theorem activityOrder (field : S → A → Prop) (sep : isolates field)
    (first second : A → Prop) :
    IV.extendsPower (activity (register field first)) (activity (register field second)) ↔
      Enriches first second := by
  have back {left right : A → Prop}
      (keep : ∀ q, activity (register field left) q → activity (register field right) q) :
      ∀ a, left a → right a :=
    fun a h => (readsAspect field sep right a).mp (keep _ ((readsAspect field sep left a).mpr h))
  constructor
  · rintro ⟨keep,q,now,was⟩
    refine ⟨back keep,Classical.byContradiction fun none => ?_⟩
    exact was (registerKeeps field (fun a ha => Classical.byContradiction
      fun missed => none ⟨a,ha,missed⟩) q now)
  · rintro ⟨keep,a,now,was⟩
    exact ⟨registerKeeps field keep,_,(readsAspect field sep second a).mpr now,
      fun old => was ((readsAspect field sep first a).mp old)⟩

theorem oneOmission (field : S → A → Prop) (a : A) (before after : A → Prop)
    (rest : ∀ b, b ≠ a → before b)
    (gain : IV.extendsPower (activity (register field before))
      (activity (register field after))) : variesAlone field a := by
  obtain ⟨_,q,new,old⟩ := gain
  obtain ⟨s,t,same,diff⟩ := (passiveIff _ _).mpr old
  change register field before s = register field before t at same
  have other (b) (ne : b ≠ a) : field s b = field t b := by
    simpa only [register,and_iff_right (rest b ne)] using congrFun same b
  have changes : field s a ≠ field t a := by
    intro eq
    apply diff
    apply (activityIff _ _).mp new
    funext b
    by_cases equal : b = a
    · subst b
      rw [register,register,eq]
    · rw [register,register,other _ equal]
  by_cases yes : field s a
  · exact ⟨s,t,yes,fun h => changes (propext ⟨fun _ => h,fun _ => yes⟩),other⟩
  · exact ⟨t,s,Classical.byContradiction fun no =>
      changes (propext ⟨fun h => (yes h).elim,fun h => (no h).elim⟩),yes,
      fun b ne => (other b ne).symm⟩

/-- Testing each profile against the one obtained by dropping
a single attribute suffices to detect every failure of isolation. -/
theorem isolationIff (field : S → A → Prop) :
    isolates field ↔ ∀ first second, Enriches first second →
      IV.extendsPower (activity (register field first)) (activity (register field second)) := by
  constructor
  · exact fun sep first second => (activityOrder field sep first second).mpr
  intro always a
  let missing := fun b => b ≠ a
  let all := fun _ : A => True
  exact oneOmission field a missing all (fun _ h => h)
    (always missing all ⟨fun _ _ => trivial,a,trivial,fun ne => ne rfl⟩)

variable {f : I.Frame X A W} (p : I.Production f)

/-- A presented effect is considered under the same ranges of
divine action as in V.35. The empty presentation means no report
in this trial. It is no claim about an empty world. -/
def presented (g : X) : Option X → A → Prop
  | none => fun _ => False
  | some y => fun a => extent f p.express g a y

theorem singleExpression (unique : I.Distinctive p.express) {g : X} (root : I.Root f g) (a : A) :
    ∃ y, ∀ b, presented p g (some y) b ↔ b = a := by
  obtain ⟨y,has,alone⟩ := unique a
  have owns := root.1.1.2.1 a
  refine ⟨y,fun b => ⟨fun h => (alone _ h.2.1).symm,?_⟩⟩
  rintro rfl
  exact ⟨owns,has,p.efficacy g y _ root.1.1.1 owns has⟩

theorem independentReports (unique : I.Distinctive p.express) {g : X} (root : I.Root f g) :
    isolates (presented p g) := by
  intro a
  obtain ⟨y,only⟩ := singleExpression p unique root a
  exact ⟨some y,none,(only a).mpr rfl,id,fun b ne =>
    propext ⟨fun h => (ne ((only b).mp h)).elim,False.elim⟩⟩

/-- II D6 identifies perfection with reality. Use the comparison
of essential content from I.9. Characterize the same order by
active judgments and its reverse by passive ones, locating an
individual change of status whenever the increase is strict. -/
def comparisons {K : Type} {f : I.Frame X A W} (field : S → A → Prop) (content : X → K → Prop) (x y : X) :=
  let first := register field (f.has x)
  let second := register field (f.has y)
  (Enriches (content x) (content y) ↔ IV.extendsPower (activity first) (activity second)) ∧
  (Enriches (content x) (content y) ↔ IV.extendsPower (passivity second) (passivity first)) ∧
  (Enriches (content x) (content y) ↔ IV.adds first second) ∧
  (Enriches (content x) (content y) → ∃ a, ¬ f.has x a ∧ f.has y a ∧
    passivity first (fun s => field s a) ∧ activity second (fun s => field s a))

theorem comparePerceived {K : Type} (field : S → A → Prop)
    (content : X → K → Prop) (see : A → K → Prop) (d4 : I.Perceives f content see)
    (specific : I.Distinctive see)
    (separates : ∀ x a, activity (register field (f.has x)) (fun s => field s a) → f.has x a)
    (x y : X) : comparisons (f := f) field content x y := by
  let view := fun z => register field (f.has z)
  have knows (z a) (has : f.has z a) : activity (view z) (fun s => field s a) := by
    apply (activityIff _ _).mpr
    intro s t same
    simpa only [view,register,and_iff_right has] using congrFun same a
  have bridge : Enriches (content x) (content y) →
      ∃ a, ¬ f.has x a ∧ f.has y a ∧ passivity (view x) (fun s => field s a) ∧
        activity (view y) (fun s => field s a) := by
    intro gain
    obtain ⟨_,a,yes,no⟩ := I.p9 f content see d4 specific gain
    exact ⟨a,no,yes,(passiveIff _ _).mpr (fun h => no (separates _ _ h)),knows y a yes⟩
  have actions : Enriches (content x) (content y) ↔
      IV.extendsPower (activity (view x)) (activity (view y)) := by
    constructor
    · intro gain
      obtain ⟨a,_,_,was,now⟩ := bridge gain
      exact ⟨registerKeeps field (I.p9 f content see d4 specific gain).1,_,now,(passiveIff _ _).mp was⟩
    · rintro ⟨keep,q,now,was⟩
      apply (I.perceivedOrder content see d4 specific x y).mpr
      refine ⟨fun a h => separates y a (keep _ (knows x a h)),?_⟩
      apply Classical.byContradiction
      intro none
      have reverse (a) (h : f.has y a) : f.has x a :=
        Classical.byContradiction fun lost => none ⟨a,h,lost⟩
      exact was (registerKeeps field reverse _ now)
  have both := actionAndPassion (view x) (view y)
  exact ⟨actions,actions.trans both.2,actions.trans both.1,bridge⟩

theorem compareEffects (field : S → A → Prop)
    (content : X → A → Prop) (d4 : I.Expresses f content)
    (separates : ∀ x a, activity (register field (f.has x)) (fun s => field s a) → f.has x a)
    (x y : X) : comparisons (f := f) field content x y :=
  comparePerceived field content Eq (I.directPerception content d4) I.eqDistinguishes separates x y

theorem p40 {K : Type} (h : I.Ground f)
    (independent : ∀ g, I.Root f g → isolates (presented p g))
    (content : X → K → Prop) (see : A → K → Prop) (d4 : I.Perceives f content see)
    (specific : I.Distinctive see) :
    ∃ g, I.Root f g ∧ (∀ y, f.cause g y ∧ f.inside y g) ∧
      ∀ x y, comparisons (f := f) (presented p g) content x y := by
  obtain ⟨g,root,all⟩ := I.p18 h p
  exact ⟨g,root,all,comparePerceived _ content see d4 specific
    (fun x a => (readsAspect _ (independent g root) (f.has x) a).mp)⟩

def occupied (g : X) (y : X) := presented p g (some y)

/-- With no blank trial and only the profiles actually instantiated,
it suffices to test the single omissions that someone has. Even the
forward direction alone requires those contrasts. -/
def contrastsNeeded (g : X) :=
  ∀ x a, ¬ f.has x a → (∀ b, b ≠ a → f.has x b) → variesAlone (occupied p g) a

theorem occupiedComparison (unique : I.Distinctive p.express) {g : X} (root : I.Root f g)
    (content : X → A → Prop) (d4 : I.Expresses f content)
    (room : contrastsNeeded p g) :
    ∀ x y, comparisons (f := f) (occupied p g) content x y := by
  apply compareEffects _ content d4
  intro x a active
  apply Classical.byContradiction
  intro absent
  have rest (b) (diff : b ≠ a) : f.has x b := by
    apply Classical.byContradiction
    intro missing
    obtain ⟨s,left⟩ := singleExpression p unique root a
    obtain ⟨t,right⟩ := singleExpression p unique root b
    have same : register (occupied p g) (f.has x) s = register (occupied p g) (f.has x) t := by
      funext c
      exact propext ⟨fun h => (absent ((left c).mp h.2 ▸ h.1)).elim,
        fun h => (missing ((right c).mp h.2 ▸ h.1)).elim⟩
    exact diff ((right a).mp (Eq.mp ((activityIff _ _).mp active s t same)
      ((left a).mpr rfl))).symm
  obtain ⟨s,t,yes,no,same⟩ := room x a absent rest
  apply no
  refine Eq.mp ((activityIff _ _).mp active s t ?_) yes
  funext b
  by_cases eq : b = a
  · subst b
    simp [register,absent]
  · rw [register,register,same b eq]

theorem occupiedIff (unique : I.Distinctive p.express) {g : X} (root : I.Root f g)
    (content : X → A → Prop) (d4 : I.Expresses f content) :
    contrastsNeeded p g ↔ ∀ x y, Enriches (content x) (content y) →
      IV.extendsPower (activity (register (occupied p g) (f.has x)))
        (activity (register (occupied p g) (f.has y))) := by
  refine ⟨fun room x y => (occupiedComparison p unique root content d4 room x y).1.mp,?_⟩
  intro forward x a absent rest
  have full (b) := (d4 g b).mpr (root.1.1.2.1 b)
  exact oneOmission _ a (f.has x) (f.has g) rest
    (forward x g ⟨fun b _ => full b,a,full a,fun h => absent ((d4 x a).mp h)⟩)

open Classical in
/-- On a finite sample the numerical test is strict precisely when
the sample contains a newly active judgment. -/
theorem countedEffects (before after : S → O)
    (keep : ∀ q, activity before q → activity after q) (sample : List (S → Prop)) :
    let more := (sample.filter (activity before)).length < (sample.filter (activity after)).length
    let fewer := (sample.filter (passivity after)).length < (sample.filter (passivity before)).length
    (more ↔ fewer) ∧ (more ↔ ∃ q ∈ sample, activity after q ∧ passivity before q) := by
  have count : (sample.filter (activity before)).length ≤ (sample.filter (activity after)).length ∧
      (sample.filter (activity before)).length + (sample.filter (passivity before)).length =
        (sample.filter (activity after)).length + (sample.filter (passivity after)).length ∧
      ((sample.filter (activity before)).length < (sample.filter (activity after)).length ↔
        ∃ q ∈ sample, activity after q ∧ passivity before q) := by
    induction sample with
    | nil => simp
    | cons q qs ih =>
      have old := passiveIff before q
      have new := passiveIff after q
      have found : (∃ k ∈ q :: qs, activity after k ∧ passivity before k) ↔
          (activity after q ∧ passivity before q) ∨
          ∃ k ∈ qs, activity after k ∧ passivity before k := by
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
      rw [found]
      by_cases a : activity before q
      · have b := keep q a
        simp [old,new,a,b]
        exact ⟨ih.1,by omega,ih.2.2⟩
      · by_cases b : activity after q
        · simp [old,new,a,b]
          omega
        · simp [old,new,a,b]
          exact ⟨ih.1,by omega,ih.2.2⟩
  exact ⟨by omega,count.2.2⟩

section Singular

variable {H Rule T Move N : Type} {world : PartIII.World X}
  {o : I.Order f H Rule} {l : III.Life world T Move}
  {prod : I.Production f} (d : III.Dynamics l o N)

/-- A second reading for singular things. Compare the distinctions
made by the actual essence across a family of cases. The causal
side observes what the agent can bring about alone or in company. -/
def essentialDifferences (subject : S → X) (pair : S × S) :=
  d.essence (subject pair.1) ≠ d.essence (subject pair.2)

def contributions (subject : S → X) (s : S) :=
  III.Exertion d (subject s)

/-- III.7 identifies striving with actual essence even against
other candidates. The comparative argument needs less. -/
theorem viaStriving (b : III.Embodiment l o prod) (unique : III.Distinguishes d) :
    separatesActual d := by
  intro x y same
  exact (III.identityOfDistinction d b unique y _).mp ((III.strivingProfile d b y _).mpr same)

theorem contributionEq (b : III.Embodiment l o prod) (x y : X) :
    III.Exertion d x = III.Exertion d y ↔
      d.response (d.essence x) = d.response (d.essence y) := by
  constructor
  · intro same
    funext c
    have yes := (III.contribution d b x c _).mpr rfl
    rw [same] at yes
    exact ((III.contribution d b y _ _).mp yes).symm
  · intro same
    funext c a
    exact propext (by rw [III.contribution d b,III.contribution d b,same])

theorem singularComparison (b : III.Embodiment l o prod) (sep : separatesActual d)
    (first second : S → X) :
    let earlier := contributions d first
    let later := contributions d second
    let gain := Enriches (essentialDifferences d first) (essentialDifferences d second)
    (gain ↔ IV.extendsPower (activity earlier) (activity later)) ∧
    (gain ↔ IV.extendsPower (passivity later) (passivity earlier)) := by
  intro earlier later gain
  have eq (who : S → X) (s t) :
      contributions d who s = contributions d who t ↔
        d.essence (who s) = d.essence (who t) :=
    (contributionEq d b _ _).trans ⟨sep _ _,congrArg d.response⟩
  have refines : gain ↔ IV.Refines later earlier ∧ ¬ IV.Refines earlier later := by
    constructor
    · rintro ⟨keep,⟨s,t⟩,new,old⟩
      refine ⟨fun u v same => (eq first _ _).mpr (Classical.byContradiction fun diff =>
        keep (u,v) diff ((eq second _ _).mp same)),?_⟩
      exact fun rev => new ((eq second _ _).mp
        (rev s t ((eq first _ _).mpr (Classical.byContradiction old))))
    · rintro ⟨keep,strict⟩
      refine ⟨fun z diff same => diff ((eq first _ _).mp
        (keep _ _ ((eq second _ _).mpr same))),?_⟩
      apply Classical.byContradiction
      intro none
      apply strict
      intro u v same
      exact (eq second _ _).mpr (Classical.byContradiction fun diff =>
        none ⟨(u,v),diff,fun old => old ((eq first _ _).mp same)⟩)
  have both := actionAndPassion earlier later
  have acts := (refines.trans (IV.rationalQuestions _ _).2.2.2.symm).trans both.1.symm
  exact ⟨acts,acts.trans both.2⟩

/-- A two-case comparison already detects a failure of separation.
Compare a constant subject to a choice between the two subjects. -/
theorem actualIff (b : III.Embodiment l o prod) :
    separatesActual d ↔ ∀ first second : Bool → X,
      Enriches (essentialDifferences d first) (essentialDifferences d second) →
      IV.extendsPower (activity (contributions d first)) (activity (contributions d second)) := by
  refine ⟨fun sep first second => (singularComparison d b sep first second).1.mp,?_⟩
  intro gains x y same
  apply Classical.byContradiction
  intro diff
  let first := fun _ : Bool => x
  let second := fun z : Bool => if z then y else x
  have richer : Enriches (essentialDifferences d first) (essentialDifferences d second) :=
    ⟨fun _ h => (h rfl).elim,(false,true),diff,fun h => h rfl⟩
  obtain ⟨_,q,now,was⟩ := gains first second richer
  have unchanged : contributions d first = contributions d second := by
    funext z
    cases z
    · rfl
    · exact (contributionEq d b x y).mpr same
  exact was (unchanged.symm ▸ now)

end Singular

end Ethica.Proofs.V
