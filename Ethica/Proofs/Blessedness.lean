import Ethica.Proofs.SelfLove

namespace Ethica.Proofs.V

open PartIII PartIV

variable {X A W H Rule T Move N S K U D : Type} {f : I.Frame X A W} {i : II.Ideas f}
  {world : World X} {l : III.Life world T Move} {o : I.Order f H Rule}
  {p : I.Production f} (d : III.Dynamics l o N) (mind : S → II.Mind i)
  (story : ∀ s, Biography (mind s))

/-- IV D8. An affirmative exercise of one's own power. The rule
must work for every disposition that counts as this body's own,
in isolation and in the presence of any partner. -/
def virtue (s : S) (q : S → Prop) :=
  q s ∧ ∃ read : (Option X → Move) → Prop, ∀ t n,
    IV.ownPower d (mind t).body n → read (d.response n) = q t

/-- V.36. Take the judgments of divine self-understanding that
are explicable through this mind, on the chosen subject matter. -/
def blessedOn (topic : K → S → X) (p : I.Production f) (g : X) (s : S) (q : S → Prop) :=
  ∃ k, throughMind d topic mind p g k s q

def blessed (p : I.Production f) (g : X) (s : S) :=
  blessedOn d mind (Inquiry.select (p := p) (S := S)) p g s

theorem virtueIff (b : III.Embodiment l o p)
    (s : S) (q : S → Prop) :
    virtue d mind s q ↔ q s ∧ PartII.Determines (coreView d mind) q := by
  have own (t : S) (n) : IV.ownPower d (mind t).body n ↔
      d.response n = d.response (d.essence (mind t).body) := by
    rw [(IV.priorityOfEffort d b _).1,III.strivingProfile d b]
  have same (t) : coreView d mind t = d.response (d.essence (mind t).body) :=
    congrArg (fun x => d.response (d.essence x)) (II.bodyReport (mind t) b.ground).1
  rw [← explanationIff _ _ False]
  constructor
  · rintro ⟨yes,read,works⟩
    exact ⟨yes,read,fun t => by rw [same]; exact works _ _ ((own _ _).mpr rfl)⟩
  · rintro ⟨yes,read,works⟩
    exact ⟨yes,read,fun t n act => by rw [(own t n).mp act,← same]; exact works t⟩

theorem virtueOn (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (topic : K → S → X) (s : S) (q : S → Prop) :
    blessedOn d mind topic p g s q ↔
      virtue d mind s q ∧ ∃ k, q = creditedInsight d topic g k s := by
  unfold blessedOn
  rw [← sameAct d topic mind b r,virtueIff d mind b]
  constructor
  · rintro ⟨k,act⟩
    obtain ⟨love,eq⟩ := (humanActIff _ _ _ _ _ _ _).mp act
    exact ⟨eq.symm ▸ ((III.judgedIff _ _ _).mp ((possessionIff _ _ _).mp love)),k,eq⟩
  · rintro ⟨⟨here,clear⟩,k,rfl⟩
    exact ⟨k,(humanActIff _ _ _ _ _ _ _).mpr
      ⟨(possessionIff _ _ _).mpr ((III.judgedIff _ _ _).mpr ⟨here,clear⟩),rfl⟩⟩

/-- Keep the topic fixed before any judgment is proposed. In each
case ask about the very body of which this mind is the idea. -/
def bodyInquiry (_ : Unit) (s : S) := (mind s).body

theorem bodyContent (b : III.Embodiment l o p) {g : X} (r : I.Root f g) (s : S) :
    creditedInsight d (bodyInquiry mind) g () s = fun t => coreView d mind s = coreView d mind t := by
  funext t
  have law := sourceLaw d b.ground p r
  unfold creditedInsight expression coreView formalContent bodyInquiry
  rw [and_iff_right (law _).1,← (law _).2.2,(II.bodyReport _ b.ground).1,
    (II.bodyReport (mind t) b.ground).1]

theorem bodilyRange (b : III.Embodiment l o p) {g : X} (r : I.Root f g) (s : S) (q : S → Prop) :
    blessedOn d mind (bodyInquiry mind) p g s q ↔
      q = fun t => coreView d mind s = coreView d mind t := by
  rw [virtueOn d mind b r,virtueIff d mind b]
  constructor
  · rintro ⟨_,⟨⟩,eq⟩
    exact eq.trans (bodyContent d mind b r s)
  · rintro rfl
    exact ⟨⟨rfl,fun _ _ same => congrArg (fun v => coreView d mind s = v) same⟩,(),
      (bodyContent d mind b r s).symm⟩

theorem bodilyObstruction (b : III.Embodiment l o p) {g : X} (r : I.Root f g) (s t u : S)
    (st : coreView d mind s ≠ coreView d mind t) (su : coreView d mind s ≠ coreView d mind u)
    (tu : coreView d mind t ≠ coreView d mind u) :
    ∃ q, virtue d mind s q ∧ ¬ q u ∧ ¬ blessedOn d mind (bodyInquiry mind) p g s q := by
  refine ⟨fun v => coreView d mind v ≠ coreView d mind u,?_,fun h => h rfl,?_⟩
  · exact (virtueIff d mind b s _).mpr
      ⟨su,fun _ _ same => congrArg (fun v => v ≠ coreView d mind u) same⟩
  · intro yes
    exact st (Eq.mp (congrFun ((bodilyRange d mind b r s _).mp yes) t) tu)

/-- At a fixed standpoint the body question expresses every
exercise that can be false exactly when all profiles other than
the actual one agree. This includes the constant-view limit. -/
theorem bodilyCoverage (b : III.Embodiment l o p) {g : X} (r : I.Root f g) (s : S) :
    (∀ q, virtue d mind s q → (∃ u, ¬ q u) →
      blessedOn d mind (bodyInquiry mind) p g s q) ↔
    ∀ t u, coreView d mind s ≠ coreView d mind t →
      coreView d mind s ≠ coreView d mind u → coreView d mind t = coreView d mind u := by
  constructor
  · intro covers t u st su
    apply Classical.byContradiction
    intro tu
    obtain ⟨q,own,miss,no⟩ := bodilyObstruction d mind b r s t u st su tu
    exact no (covers q own ⟨u,miss⟩)
  · rintro agree q own ⟨u,miss⟩
    obtain ⟨yes,reads⟩ := (virtueIff d mind b s q).mp own
    apply (bodilyRange d mind b r s q).mpr
    funext t
    apply propext
    refine ⟨fun hit => Classical.byContradiction fun st => ?_,
      fun st => Eq.mp (reads s t st) yes⟩
    have su := fun same => miss (Eq.mp (reads s u same) yes)
    exact miss (Eq.mp (reads t u (agree t u st su)) hit)

/-- Even the constant truth must be expressible for full equality.
It can be the body's own answer only when the profile is fixed. -/
theorem bodilyIdentity (b : III.Embodiment l o p) {g : X} (r : I.Root f g) (s : S) :
    blessedOn d mind (bodyInquiry mind) p g s = virtue d mind s ↔
      ∀ t, coreView d mind s = coreView d mind t := by
  constructor
  · intro eq t
    have yes : virtue d mind s (fun _ => True) :=
      (virtueIff d mind b s _).mpr ⟨trivial,fun _ _ _ => rfl⟩
    rw [← eq] at yes
    exact Eq.mp (congrFun ((bodilyRange d mind b r s _).mp yes) t) trivial
  · intro fixed
    funext q
    apply propext
    refine ⟨fun act => ((virtueOn d mind b r _ _ _).mp act).1,fun own => ?_⟩
    obtain ⟨yes,reads⟩ := (virtueIff d mind b s q).mp own
    apply (bodilyRange d mind b r s q).mpr
    exact funext fun t => propext ⟨fun _ => fixed t,fun st => Eq.mp (reads s t st) yes⟩

theorem identityOfPowers (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S) :
    blessed d mind p g s = virtue d mind s := by
  funext q
  apply propext
  unfold blessed blessedOn
  rw [← sameAct d (Inquiry.select (p := p)) mind b r,
    virtueIff d mind b]
  exact (rangeOfActs d mind b r pair s q).2

/-- Where bodily powers vary, their own equality test is a
nonconstant exercise of virtue. Identifying the two powers then
requires a response contrast under a single attribute. -/
theorem identityIff (b : III.Embodiment l o p) {g : X} (r : I.Root f g)
    (s t : S) (diff : coreView d mind s ≠ coreView d mind t) :
    blessed d mind p g s = virtue d mind s ↔ responseContrast d p := by
  refine ⟨fun eq => ?_,fun pair => identityOfPowers d mind b r pair s⟩
  let q := fun u => coreView d mind s = coreView d mind u
  have own : virtue d mind s q := (virtueIff d mind b s q).mpr
    ⟨rfl,fun _ _ same => congrArg (fun v => coreView d mind s = v) same⟩
  rw [← eq] at own
  obtain ⟨k,act,_⟩ := own
  exact (contrastOfAct d b r act (show ¬ q t from diff)).2

/-- With earlier evidence retained, even a prior ability that is
not now being exercised cannot be lost in this active judgment. -/
theorem activePossession (b : III.Embodiment l o p)
    {s : S} {q : S → Prop} (own : virtue d mind s q) (old : S → U)
    (keeps : PartII.Determines (coreView d mind) old) :
    IV.exercises (coreView d mind) q ∧
    III.activeAffect old (coreView d mind) s q ∧
    ¬ III.growth (coreView d mind) old s := by
  have known := (virtueIff d mind b s q).mp own
  have act := (III.activeAffectIff _ _ _ _).mpr ⟨(III.judgedIff _ _ _).mpr known,keeps⟩
  refine ⟨(IV.exerciseIff _ _).mpr ((IV.executable _ _).mpr known.2),act,fun loss => ?_⟩
  rcases III.activeJudgment _ _ _ _ .pain (fun _ _ => loss) act with eq | eq <;> cases eq

/-- The question to be answered is which way to oppose the urge.
Its polarity at the reference case fixes the naming of the two answers. -/
def sameDirection (urge : S → Impulse) (s t : S) :=
  (urge t).direction = (urge s).direction

def succeeds (view : S → U) (urge : S → Impulse) (policy : U → Impulse) (t : S) :=
  IV.Checks (policy (view t)) (urge t)

def canCheck (view : S → U) (urge : S → Impulse) (reserve : Nat) :=
  ∃ policy : U → Impulse, (∀ u, (policy u).force ≤ reserve) ∧
    ∀ t, succeeds view urge policy t

noncomputable def counter (read : U → Prop) (reference : Bool) (reserve : Nat) (u : U) :
    Impulse := by
  classical
  exact ⟨if read u then !reference else reference,reserve⟩

theorem counterWorks {view : S → U} {urge : S → Impulse} {s : S} {reserve : Nat}
    (felt : ∀ t, 0 < (urge t).force) (enough : ∀ t, (urge t).force ≤ reserve)
    (read : U → Prop) (right : ∀ t, read (view t) = sameDirection urge s t) :
    ∀ t, succeeds view urge (counter read (urge s).direction reserve) t := by
  intro t
  apply (IV.opposingImpulses _ _ (felt t)).1.mpr
  refine ⟨?_,enough t⟩
  unfold counter
  by_cases yes : (urge t).direction = (urge s).direction
  · rw [ite_eq_left (Eq.mpr (right t) yes)]
    simp [yes]
  · rw [ite_eq_right (fun h => yes (Eq.mp (right t) h))]
    exact Ne.symm yes

theorem checkIff (view : S → U) (urge : S → Impulse) (s : S) (reserve : Nat)
    (felt : ∀ t, 0 < (urge t).force) :
    canCheck view urge reserve ↔
      PartII.Determines view (sameDirection urge s) ∧ ∀ t, (urge t).force ≤ reserve := by
  constructor
  · rintro ⟨policy,limit,checks⟩
    have opposes (t) := (IV.opposingImpulses _ _ (felt t)).1.mp (checks t)
    refine ⟨fun t u same => ?_,fun t => Nat.le_trans (opposes t).2 (limit _)⟩
    have first := (opposes t).1
    have second := (opposes u).1
    rw [same] at first
    have equal : (urge t).direction = (urge u).direction := by
      cases a : (urge t).direction <;> cases c : (urge u).direction <;>
        cases e : (policy (view u)).direction <;> simp_all
    exact congrArg (fun bit => bit = (urge s).direction) equal
  · rintro ⟨clear,enough⟩
    obtain ⟨read,right⟩ := (explanationIff _ _ False).mpr clear
    exact ⟨counter read (urge s).direction reserve,fun _ => Nat.le_refl _,
      counterWorks felt enough read right⟩

/-- The very interpretation witnessing the act of intellectual
love can direct the contrary impulse. It does not supply force
without a reserve. A failed intervention at execution need not
remove the act of understanding. -/
theorem directs (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) {s : S} {urge : S → Impulse} {reserve : Nat}
    (felt : ∀ t, 0 < (urge t).force) (enough : ∀ t, (urge t).force ≤ reserve)
    (love : blessed d mind p g s (sameDirection urge s)) :
    ∃ j : II.Judgment S (Option X → Move) Prop,
      j.signal = coreView d mind ∧ j.reality = sameDirection urge s ∧
      III.Active j ∧ ¬ III.Passive j ∧
      (∀ t, succeeds j.signal urge (counter j.interpret (urge s).direction reserve) t) ∧
      (∀ t, ¬ succeeds j.signal urge (counter j.interpret (urge s).direction 0) t) := by
  obtain ⟨k,act⟩ := love
  rw [← sameAct d (Inquiry.select (p := p)) mind b r] at act
  obtain ⟨j,signal,_,active,_,_,answers⟩ := act
  have adequate := (III.reportIff j).1.mp active
  have right := II.supportedTruth j adequate
  have eq : j.reality = sameDirection urge s := (funext right).symm.trans answers.symm
  refine ⟨j,signal,eq,active,(activeOfClear j adequate).2,
    counterWorks felt enough j.interpret (fun t => congrFun answers.symm t),?_⟩
  intro t checks
  exact Nat.lt_irrefl 0 (IV.truthWithoutForce _ _ (felt t) checks)

/-- Feed back the result of the action, retaining the original
evidence. This models learning the verdict, without an additional
source of information or a separate prize. -/
def feedback (view : S → U) (urge : S → Impulse) (policy : U → Impulse) :=
  IV.pool view (succeeds view urge policy)

theorem feedbackIff (view : S → U) (urge : S → Impulse) (policy : U → Impulse) (s : S) :
    III.growth view (feedback view urge policy) s ↔
      ∃ t, view s = view t ∧ (succeeds view urge policy s ≠ succeeds view urge policy t) := by
  constructor
  · rintro ⟨_,q,new,old⟩
    apply Classical.byContradiction
    intro none
    apply old
    intro t same
    exact new t (Prod.ext same (Classical.byContradiction fun diff => none ⟨t,same,diff⟩))
  · rintro ⟨t,same,diff⟩
    refine ⟨III.preserves (old := view) (view := feedback view urge policy)
      (fun _ _ eq => congrArg Prod.fst eq) s,
      fun u => succeeds view urge policy s = succeeds view urge policy u,?_,?_⟩
    · exact fun _ eq => congrArg Prod.snd eq
    · exact fun known => diff (known t same)

theorem noReward (view : S → U) (urge : S → Impulse) (policy : U → Impulse)
    (reliable : ∀ t, succeeds view urge policy t) (s : S) :
    ¬ III.growth view (feedback view urge policy) s ∧
      ∀ q, IV.exercises (feedback view urge policy) q ↔ IV.exercises view q := by
  have constant (u t) : succeeds view urge policy u = succeeds view urge policy t :=
    propext ⟨fun _ => reliable t,fun _ => reliable u⟩
  rw [feedbackIff]
  refine ⟨fun ⟨t,_,diff⟩ => diff (constant s t),fun q => ?_⟩
  rw [IV.exerciseIff,IV.exerciseIff,IV.executable,IV.executable]
  exact ⟨fun known u t eq => known u t (Prod.ext eq (constant u t)),
    fun known u t eq => known u t (congrArg Prod.fst eq)⟩

/-- A separate award may communicate facts beyond successful
execution itself. Its value can vary across situations. -/
noncomputable def award (view : S → U) (urge : S → Impulse) (policy : U → Impulse)
    (gift : S → D) (t : S) := by
  classical
  exact (view t,if succeeds view urge policy t then some (gift t) else none)

theorem awardIff (view : S → U) (urge : S → Impulse) (policy : U → Impulse)
    (reliable : ∀ t, succeeds view urge policy t) (gift : S → D) :
    PartII.Determines view (award view urge policy gift) ↔ PartII.Determines view gift := by
  have paid (t) : award view urge policy gift t = (view t,some (gift t)) := by
    simp [award,reliable]
  constructor
  · intro recover t u same
    have eq := recover t u same
    rw [paid,paid] at eq
    exact Option.some.inj (congrArg Prod.snd eq)
  · intro recover t u same
    rw [paid,paid,same,recover t u same]

theorem prizeRequiresNewEvidence (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S) (urge : S → Impulse)
    (policy : (Option X → Move) → Impulse)
    (reliable : ∀ t, succeeds (coreView d mind) urge policy t)
    (gift : S → D) (later : S → II.Mind i)
    (learns : PartII.Determines (award (coreView d mind) urge policy gift) (coreView d later))
    (gain : ∃ q, blessed d later p g s q ∧ ¬ blessed d mind p g s q) :
    ¬ PartII.Determines (coreView d mind) gift := by
  intro old
  have known := (awardIff _ _ _ reliable gift).mpr old
  obtain ⟨q,new,missing⟩ := gain
  rw [identityOfPowers d later b r pair s,virtueIff d later b] at new
  rw [identityOfPowers d mind b r pair s,virtueIff d mind b] at missing
  exact missing ⟨new.1,fun t u eq => new.2 t u (learns t u (known t u eq))⟩

theorem recoverTest {p q : Prop} (same : (¬ p) = (¬ q)) : p = q :=
  propext ⟨fun yes => Classical.byContradiction fun no => (Eq.mpr same no) yes,
    fun yes => Classical.byContradiction fun no => (Eq.mp same no) yes⟩

/-- Compare the stock of affirmative judgments at a fixed case.
Either a test or its negation is affirmative there. -/
theorem moreUnderstanding {before after : S → U} {s : S}
    (more : IV.extendsPower (fun q : S → Prop => q s ∧ PartII.Determines before q)
      (fun q : S → Prop => q s ∧ PartII.Determines after q)) :
    IV.adds before after := by
  obtain ⟨keep,q,⟨yes,new⟩,missing⟩ := more
  apply (IV.rationalQuestions _ _).2.2.1.mpr
  refine ⟨fun test known => ?_,q,new,fun old => missing ⟨yes,old⟩⟩
  by_cases actual : test s
  · exact (keep _ ⟨actual,known⟩).2
  · have neg := (keep (fun t => ¬ test t)
      ⟨actual,fun _ _ same => congrArg Not (known _ _ same)⟩).2
    intro u v same
    exact recoverTest (neg u v same)

def manageable (view : S → U) (urge : S → Impulse) :=
  (∀ t, 0 < (urge t).force) ∧ canCheck view urge 1

noncomputable def pressureFor (q : S → Prop) (t : S) : Impulse := by
  classical
  exact ⟨decide (q t),1⟩

theorem pressureTest (view : S → U) (s : S) (q : S → Prop) (yes : q s) :
    manageable view (pressureFor q) ↔ PartII.Determines view q := by
  classical
  have felt (t) : 0 < (pressureFor q t).force := Nat.zero_lt_one
  have bound (t) : (pressureFor q t).force ≤ 1 := Nat.le_refl _
  have eq : sameDirection (pressureFor q) s = q := by
    funext t
    simp [sameDirection,pressureFor,yes]
  unfold manageable
  rw [and_iff_right felt,checkIff _ _ s _ felt,eq,and_iff_left bound]

theorem broaderControl {before after : S → U} (s : S) (gain : IV.adds before after) :
    IV.extendsPower (manageable before) (manageable after) := by
  have keeps := ((IV.rationalQuestions _ _).2.2.2.mp gain).1
  obtain ⟨_,q,yes,no⟩ := (IV.rationalQuestions _ _).2.2.1.mp gain
  constructor
  · rintro urge ⟨felt,can⟩
    obtain ⟨reads,bound⟩ := (checkIff _ _ s _ felt).mp can
    exact ⟨felt,(checkIff _ _ s _ felt).mpr ⟨fun _ _ same => reads _ _ (keeps _ _ same),bound⟩⟩
  · by_cases here : q s
    · exact ⟨pressureFor q,(pressureTest after s q here).mpr yes,
        fun can => no ((pressureTest before s q here).mp can)⟩
    · let nq := fun t => ¬ q t
      refine ⟨pressureFor nq,(pressureTest after s nq here).mpr
        (fun _ _ same => congrArg Not (yes _ _ same)),fun can => no ?_⟩
      have known := (pressureTest before s nq here).mp can
      exact fun _ _ eq => recoverTest (known _ _ eq)

/-- The new attribution of V.32 is one of the exercises
identified here, even with the topic family held fixed. -/
theorem fromIntuition (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (topic : K → S → X) (unique : separatesOn d topic)
    (a : Aspects p topic)
    (studies : ∀ k, representedLaw d mind story topic g (fun _ _ => True) k)
    (old : S → U) (s : S) (about : PartII.Determines (natures d topic) old)
    (k : K) (learning : ∃ t, old s = old t ∧ d.essence (topic k s) ≠ d.essence (topic k t)) :
    contentment old (expression d topic g) s ∧
    ∃ q, III.learned old (expression d topic g) s q ∧
      blessedOn d mind topic p g s q ∧ virtue d mind s q := by
  obtain ⟨real,always⟩ := p33 d topic mind story b unique a r studies
  obtain ⟨love,gain⟩ := always o.initial _ (real o.initial)
  obtain ⟨joy,learned,_⟩ := gain old s about k learning
  have own := (virtueIff d mind b s _).mpr
    ((III.judgedIff _ _ _).mp ((possessionIff _ _ _).mp (love k s)))
  exact ⟨joy,_,learned,(virtueOn d mind b r topic s _).mpr ⟨own,k,rfl⟩,own⟩

/-- On the original inquiry, acquisition of the answer from a
blank view is possible exactly when the answer could be false.
No recovery of every essence from this inquiry is asserted. -/
theorem acquisitionAtIff (b : III.Embodiment l o p) {g : X} (r : I.Root f g)
    {s : S} {q : S → Prop} {k : Inquiry p S}
    (act : divineAct d Inquiry.select p i g k s q) :
    let one := fun _ : Unit => k.select
    let view := expression d one g
    (contentment III.blank view s ∧ III.learned III.blank view s q ∧ III.judged view s q) ↔
      ∃ t, ¬ q t := by
  intro one view
  constructor
  · rintro ⟨_,⟨_,fresh⟩,_⟩
    exact Classical.not_forall.mp fun all => fresh fun t _ => all t
  · rintro ⟨t,miss⟩
    have law := sourceLaw d b.ground p r
    have eq : q = creditedInsight d one g () s := (divineActIff _ _ b i r _ _ _).mp act
    have yes : q s := by rw [eq]; exact ⟨(law _).1,(law _).2.2⟩
    have reads : PartII.Determines view q := by
      intro u v same
      unfold view at same
      rw [eq]
      unfold creditedInsight
      rw [and_iff_right (law _).1,and_iff_right (law _).1,congrFun same ()]
    have gain : III.learned III.blank view s q :=
      ⟨fun u same => Eq.mp (reads s u same) yes,fun old => miss (old t rfl)⟩
    have keeps : PartII.Determines view III.blank := fun _ _ _ => rfl
    have more : III.growth III.blank view s := ⟨III.preserves keeps _,q,gain⟩
    exact ⟨(III.activeAffectIff _ _ _ _).mpr
      ⟨(III.judgedIff _ _ _).mpr ⟨more,III.growthDetermined keeps⟩,keeps⟩,
      gain,(III.judgedIff _ _ _).mpr ⟨yes,reads⟩⟩

/-- Given an affirmative act whose content could have been false,
exhibit the transition from ignorance described by V.32. The
binary inquiry preserves the answer, possibly changing the topic. A claim
true in all cases need not involve any such transition. -/
theorem acquisitionOf (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) {s : S} {q : S → Prop}
    (love : blessed d mind p g s q) (varies : ∃ t, ¬ q t) :
    ∃ k : Inquiry p S, let one := fun _ : Unit => k.select
      q = creditedInsight d one g () s ∧
      contentment III.blank (expression d one g) s ∧
      III.learned III.blank (expression d one g) s q ∧
      III.judged (expression d one g) s q := by
  obtain ⟨prior,act,_⟩ := love
  obtain ⟨t,falseAt⟩ := varies
  obtain ⟨yes,pair⟩ := contrastOfAct d b r act falseAt
  obtain ⟨k,eq,unique,_⟩ := binaryInquiry d b.ground r pair s q yes
  let one := fun _ : Unit => k.select
  let a : Aspects p one := ⟨fun _ => k.aspect,fun _ => k.mode,fun _ => k.expresses⟩
  have diff : d.essence (one () s) ≠ d.essence (one () t) := by
    intro same
    apply falseAt
    rw [eq]
    have law := sourceLaw d b.ground p r (one () t)
    exact ⟨law.1,(congrArg d.response same).trans law.2.2⟩
  exact ⟨k,eq,eq.symm ▸ p32 d one b unique i a r III.blank s (fun _ _ _ => rfl)
    () ⟨t,rfl,diff⟩⟩

/-- A single episode of opposition has two possible causal
directions to test. What can the judgment bring about, and what
can the verdict of a reliable check in turn teach the agent? -/
def restraintLaw (p : I.Production f) (g : X) (s : S) :=
  ∀ (urge : S → Impulse) (reserve : Nat), (∀ t, 0 < (urge t).force) →
    (canCheck (coreView d mind) urge reserve ↔
      blessed d mind p g s (sameDirection urge s) ∧ ∀ t, (urge t).force ≤ reserve) ∧
    ∀ policy, (∀ t, succeeds (coreView d mind) urge policy t) →
      ¬ III.growth (coreView d mind) (feedback (coreView d mind) urge policy) s ∧
      (∀ q, IV.exercises (feedback (coreView d mind) urge policy) q ↔
        IV.exercises (coreView d mind) q) ∧
      ∀ {D : Type} (gift : S → D) (later : S → II.Mind i),
        PartII.Determines (award (coreView d mind) urge policy gift) (coreView d later) →
        (∃ q, blessed d later p g s q ∧ ¬ blessed d mind p g s q) →
        ¬ PartII.Determines (coreView d mind) gift

theorem checkFromLove (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S) :
    restraintLaw d mind p g s := by
  intro urge reserve felt
  refine ⟨⟨fun can => ?_,?_⟩,?_⟩
  · obtain ⟨known,bound⟩ := (checkIff _ _ s _ felt).mp can
    rw [identityOfPowers d mind b r pair s,virtueIff d mind b]
    exact ⟨⟨rfl,known⟩,bound⟩
  · rintro ⟨love,enough⟩
    obtain ⟨j,signal,_,_,_,checks,_⟩ := directs d mind b r felt enough love
    rw [signal] at checks
    exact ⟨_,fun _ => Nat.le_refl _,checks⟩
  · intro policy all
    obtain ⟨unchanged,acts⟩ := noReward _ _ policy all s
    exact ⟨unchanged,acts,fun gift => prizeRequiresNewEvidence d mind b r pair s
      urge policy all gift⟩

def greaterPower (earlier : S → II.Mind i) (s : S) :=
  IV.adds (coreView d earlier) (coreView d mind) ∧
  IV.extendsPower (manageable (coreView d earlier)) (manageable (coreView d mind)) ∧
  ∀ {F : Type} (_ : F) (old new : II.Judgment S (Option X → Move) Bool),
    old.signal = coreView d earlier → new.signal = coreView d mind →
    old.reality = new.reality →
    (∀ r : Reminder F, fears new s r → fears old s r) ∧
    (IV.extendsPower (fears (F := F) new s) (fears old s) ↔
      II.CanDoubt old s ∧ II.ClearAt new s)

theorem moreLove (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S)
    (earlier : S → II.Mind i)
    (more : IV.extendsPower (blessed d earlier p g s) (blessed d mind p g s)) :
    greaterPower d mind earlier s := by
  have eq (m : S → II.Mind i) :
      blessed d m p g s = fun q => q s ∧ PartII.Determines (coreView d m) q := by
    rw [identityOfPowers d m b r pair s]
    exact funext fun q => propext (virtueIff d m b s q)
  rw [eq earlier,eq mind] at more
  have gain := moreUnderstanding more
  refine ⟨gain,broaderControl s gain,?_⟩
  intro F cue old new before after same
  have keeps : IV.Refines new.signal old.signal := by
    rw [before,after]
    exact ((IV.rationalQuestions _ _).2.2.2.mp gain).1
  exact ⟨(p38 cue old new s same keeps).1,(p38 cue old new s same keeps).2.1⟩

theorem p42 (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S) :
    blessed d mind p g s = virtue d mind s ∧
    (∀ q, blessed d mind p g s q → ∀ {O : Type} (old : S → O),
      PartII.Determines (coreView d mind) old →
      IV.exercises (coreView d mind) q ∧ III.activeAffect old (coreView d mind) s q ∧
        ¬ III.growth (coreView d mind) old s) ∧
    (∀ q, blessed d mind p g s q → (∃ t, ¬ q t) →
      ∃ k : Inquiry p S, let one := fun _ : Unit => k.select
        q = creditedInsight d one g () s ∧ contentment III.blank (expression d one g) s ∧
        III.learned III.blank (expression d one g) s q ∧ III.judged (expression d one g) s q) ∧
    restraintLaw d mind p g s ∧
    ∀ earlier : S → II.Mind i,
      IV.extendsPower (blessed d earlier p g s) (blessed d mind p g s) →
      greaterPower d mind earlier s := by
  have eq := identityOfPowers d mind b r pair s
  refine ⟨eq,?_,fun _ act => acquisitionOf d mind b r act,checkFromLove d mind b r pair s,
    moreLove d mind b r pair s⟩
  intro q yes O old keeps
  rw [eq] at yes
  exact activePossession d mind b yes old keeps

end Ethica.Proofs.V
