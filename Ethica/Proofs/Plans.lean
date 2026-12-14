import Ethica.Proofs.Reprise
import Ethica.Proofs.Endeavour

namespace Ethica.Proofs.III

variable {X F W : Type} {c : Scene X}

/-- Anticipated outcomes of operations available for a return to
the episode. A fact is secured only if it holds in every forecast. -/
structure Plans (c : Scene X) (F W : Type) where
  choices : Means c
  expects : c.a.Entity → W → Prop
  includes : W → F → Prop

namespace Plans

variable (p : Plans c F W)

def ready (u : c.a.Entity) :=
  p.choices.serves true u ∧
  PartII.Path (II.IdeaOrder c.a.frame c.a.ideas) c.viewer.mind (c.a.ideas.idea u) ∧
  ∃ w, p.expects u w

def secures (u : c.a.Entity) (x : F) := ∀ w, p.expects u w → p.includes w x

def covers (goal : F → Prop) := ∃ u, p.ready u ∧ ∀ x, goal x → p.secures u x

def separately (goal : F → Prop) := ∀ x, goal x → ∃ u, p.ready u ∧ p.secures u x

def directed := ∀ u v, p.ready u → p.ready v →
  ∃ w, p.ready w ∧ ∀ x, p.secures u x ∨ p.secures v x → p.secures w x

def finite (goal : F → Prop) :=
  (∃ xs : List F, ∀ x, goal x → x ∈ xs) ∨
  (∃ us : List c.a.Entity, ∀ u, p.ready u → u ∈ us)

/-- The subject need not explicitly list the circumstances if
each represented operation belongs to a single bodily repertoire. -/
theorem finiteAt (goal : F → Prop) (s : X)
    (locality : ∀ u, p.ready u → c.activity s u) : p.finite goal := by
  obtain ⟨xs,all⟩ := listMovements (c.a.countBody s)
  exact Or.inr ⟨xs,fun u h => all u (locality u h)⟩

theorem combine (join : p.directed) (goal : F → Prop) (some : ∃ x, goal x)
    (bound : p.finite goal) : p.covers goal ↔ p.separately goal := by
  constructor
  · exact fun ⟨u,ok,all⟩ x wanted => ⟨u,ok,all x wanted⟩
  intro each
  obtain ⟨x,wanted⟩ := some
  obtain ⟨start,ok,_⟩ := each x wanted
  rcases bound with ⟨xs,list⟩|⟨us,list⟩
  · suffices ∃ u, p.ready u ∧ ∀ y ∈ xs, goal y → p.secures u y by
      obtain ⟨u,h,all⟩ := this
      exact ⟨u,h,fun y yes => all y (list y yes) yes⟩
    clear list
    induction xs with
    | nil => exact ⟨start,ok,by simp⟩
    | cons y ys ih =>
      obtain ⟨u,h,old⟩ := ih
      by_cases yes : goal y
      · obtain ⟨v,hv,new⟩ := each y yes
        obtain ⟨w,hw,merge⟩ := join u v h hv
        refine ⟨w,hw,fun z mem need => merge z ?_⟩
        rcases List.mem_cons.mp mem with rfl|tail
        · exact Or.inr new
        · exact Or.inl (old z tail need)
      · exact ⟨u,h,fun z mem need => old z
          ((List.mem_cons.mp mem).resolve_left (fun eq => yes (eq ▸ need))) need⟩
  · suffices ∃ u, p.ready u ∧ ∀ v ∈ us, p.ready v → ∀ y, p.secures v y → p.secures u y by
      obtain ⟨u,h,all⟩ := this
      refine ⟨u,h,fun y yes => ?_⟩
      obtain ⟨v,hv,has⟩ := each y yes
      exact all v (list v hv) hv y has
    clear list
    induction us with
    | nil => exact ⟨start,ok,by simp⟩
    | cons v vs ih =>
      obtain ⟨u,h,old⟩ := ih
      by_cases hv : p.ready v
      · obtain ⟨w,hw,merge⟩ := join u v h hv
        refine ⟨w,hw,fun z mem ready y result => merge y ?_⟩
        rcases List.mem_cons.mp mem with rfl|tail
        · exact Or.inr result
        · exact Or.inl (old z tail ready y result)
      · exact ⟨u,h,fun z mem ready => old z
          ((List.mem_cons.mp mem).resolve_left (fun eq => hv (eq ▸ ready))) ready⟩

variable (e : Reprise c F)

def means (goal : F → Prop) : Means (e.scene goal) := ⟨p.choices.serves⟩

def intends (goal : F → Prop) :=
  (p.means e goal).aims true p.expects (fun w => ∀ x, goal x → p.includes w x)

/-- Preserve the identity of the operation when transferring
a path in the order of ideas to the order of bodies. -/
theorem individual (back : p.choices.analyzed) (u : c.a.Entity)
    (chosen : p.choices.serves true u) :
    PartII.Path (II.IdeaOrder c.a.frame c.a.ideas) c.viewer.mind (c.a.ideas.idea u) ↔
    PartII.Path c.a.frame.cause c.viewer.body u := by
  let only : Means c := ⟨fun _ v => v = u⟩
  have analysis : only.analyzed := by
    apply II.narrowAnalysis back
    rintro v ⟨_,h⟩
    exact ⟨true,(show v = u from h).symm ▸ chosen⟩
  simpa only [Means.imagined,Means.begins,only,exists_eq_left] using
    only.routeIff analysis true

theorem intendsIff (back : p.choices.analyzed) (goal : F → Prop)
    (motive : (e.scene goal).gain) : p.intends e goal ↔ p.covers goal := by
  constructor
  · rintro ⟨_,u,⟨op,path⟩,possible,all⟩
    exact ⟨u,⟨op,(p.individual back u op).mpr path,possible⟩,
      fun x wanted w result => all w result x wanted⟩
  · rintro ⟨u,⟨op,path,possible⟩,all⟩
    have route : (p.means e goal).imagined true := ⟨u,op,path⟩
    have attempt := (representedMeans (p.means e goal) back true motive route).2
    exact ⟨attempt.1,u,⟨op,(p.individual back u op).mp path⟩,possible,
      fun w result x wanted => all x wanted w result⟩

end Plans

def Plans.exactly (p : Plans c F W) (e : Reprise c F) (goal : F → Prop) :=
  (p.means e goal).aims true p.expects (fun w => p.includes w = goal)

namespace Reprise

variable (e : Reprise c F)

/-- Re-present the thing in imagination. The operation is the
affection representing it. Treat every earlier delight in the
thing as a possible outcome, with just its recorded circumstances.
There is no premise selecting the first over a later occasion. -/
def again : Plans c F Nat where
  choices := ⟨fun b u => b = true ∧ u = c.event⟩
  expects _ t := t < e.now ∧ e.delighted t
  includes := e.seen

theorem possibleReturn {t : Nat} (past : e.first t)
    (effort : (e.scene (e.seen t)).affirms) (test : Nat → Prop) :
    ((e.again.means e (e.seen t)).aims true e.again.expects test ↔
      ∀ j, j < e.now → e.delighted j → test j) := by
  constructor
  · rintro ⟨_,_,_,_,all⟩ j lt joy
    exact all j ⟨lt,joy⟩
  · exact fun all => ⟨effort.1,c.event,⟨⟨rfl,rfl⟩,.edge c.causes.1⟩,
      ⟨t,past.1,past.2.1⟩,fun j h => all j h.1 h.2⟩

theorem returnIff {t : Nat} (past : e.first t)
    (effort : (e.scene (e.seen t)).affirms) :
    (e.again.intends e (e.seen t) ↔
      ∀ j, j < e.now → e.delighted j → ∀ x, e.seen t x → e.seen j x) ∧
    (e.again.exactly e (e.seen t) ↔
      ∀ j, j < e.now → e.delighted j → e.seen j = e.seen t) :=
  ⟨e.possibleReturn past effort _,e.possibleReturn past effort _⟩

theorem onceOnly {t : Nat} (past : e.first t)
    (effort : (e.scene (e.seen t)).affirms)
    (only : ∀ j, t < j → j < e.now → ¬ e.delighted j) :
    e.again.intends e (e.seen t) ∧ e.again.exactly e (e.seen t) := by
  have same (j) (lt : j < e.now) (joy : e.delighted j) : e.seen j = e.seen t := by
    have left := Nat.le_of_not_gt fun before => past.2.2 j before joy
    have right := Nat.le_of_not_gt fun after => only j after lt joy
    exact congrArg e.seen (Nat.le_antisymm right left)
  have both := e.returnIff past effort
  exact ⟨both.1.mpr (fun j lt joy x => by rw [same j lt joy]; exact id),both.2.mpr same⟩

/-- Use only positive details in narrowing the forecast. In
particular the absence of a later guest is not itself a cue. -/
def usingCues (xs : List F) : Plans c F Nat :=
  { e.again with expects := fun u j => e.again.expects u j ∧ ∀ x ∈ xs, e.seen j x }

def available (t : Nat) (xs : List F) := ∀ x ∈ xs, e.seen t x ∧ e.details x

def noExtra (t : Nat) := ∀ j, j < e.now → e.delighted j →
  (∀ x, e.seen t x → e.seen j x) → e.seen j = e.seen t

/-- Each later candidate that fails a usable question can be
excluded by one such question. -/
theorem selectBy {t : Nat} (past : e.first t) (usable : F → Prop)
    (test : Nat → F → Prop) (self : ∀ x, usable x → test t x) (n : Nat) :
    ∃ xs : List F, xs.length ≤ n - (t+1) ∧ (∀ x ∈ xs, usable x) ∧
      ∀ j, j < n → e.delighted j → (∀ x ∈ xs, test j x) →
        ∀ x, usable x → test j x := by
  induction n with
  | zero => exact ⟨[],Nat.zero_le _,by simp,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨xs,size,seen,works⟩ := ih
    by_cases missing : e.delighted n ∧ ∃ x, usable x ∧ ¬ test n x
    · obtain ⟨pleased,x,here,gone⟩ := missing
      have after : t < n := by
        have le := Nat.le_of_not_gt fun lt => past.2.2 n lt pleased
        exact Nat.lt_of_le_of_ne le (fun eq => gone (eq ▸ self x here))
      refine ⟨x :: xs,by rw [List.length_cons]; omega,?_,?_⟩
      · intro y mem
        rcases List.mem_cons.mp mem with rfl|tail
        · exact here
        · exact seen _ tail
      · intro j lt joy agree
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before|rfl
        · exact works j before joy (fun y h => agree y (List.mem_cons_of_mem _ h))
        · exact (gone (agree _ List.mem_cons_self)).elim
    · refine ⟨xs,by omega,seen,?_⟩
      intro j lt joy agree
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before|rfl
      · exact works j before joy agree
      · exact fun x h => Classical.byContradiction fun no => missing ⟨joy,x,h,no⟩

/-- At most one positive cue per later date is needed, even
if the first scene has infinitely many recorded features. -/
theorem select {t : Nat} (past : e.first t) (memory : e.remembers) (n : Nat) :
    ∃ xs : List F, xs.length ≤ n - (t+1) ∧ e.available t xs ∧
      ∀ j, j < n → e.delighted j → (∀ x ∈ xs, e.seen j x) →
        ∀ x, e.seen t x → e.seen j x := by
  obtain ⟨xs,size,seen,works⟩ := e.selectBy past (e.seen t) e.seen (fun _ => id) n
  exact ⟨xs,size,fun x h => ⟨seen x h,(e.incidental past memory x (seen x h)).1⟩,works⟩

/-- An alternative for someone who remembers which features
were present or absent at the first encounter. The questions
may refer to any recalled feature, including a later addition. -/
def answers (t : Nat) (xs : List F) : Plans c F Nat :=
  { e.again with expects := fun u j =>
      e.again.expects u j ∧ ∀ x ∈ xs, e.seen j x ↔ e.seen t x }

theorem datedReturn {t : Nat} (past : e.first t) (memory : e.remembers)
    (effort : (e.scene (e.seen t)).affirms) :
    ∃ xs : List F, xs.length ≤ e.now - (t+1) ∧ (∀ x ∈ xs, e.details x) ∧
      (e.answers t xs).exactly e (e.seen t) := by
  obtain ⟨xs,size,seen,works⟩ := e.selectBy past e.details
    (fun j x => e.seen j x ↔ e.seen t x) (fun _ _ => Iff.rfl) e.now
  refine ⟨xs,size,seen,effort.1,c.event,⟨⟨rfl,rfl⟩,.edge c.causes.1⟩,
    ⟨t,⟨past.1,past.2.1⟩,fun _ _ => Iff.rfl⟩,?_⟩
  intro j h
  have agree := works j h.1.1 h.1.2 h.2
  exact funext fun x => propext
    ⟨fun hit => (agree x ((e.detailsIff x).mpr
      ⟨memory,j,h.1.1,h.1.2.1,hit⟩)).mp hit,
     fun hit => (agree x (e.incidental past memory x hit).1).mpr hit⟩

theorem chooseCues {t : Nat} (past : e.first t) (memory : e.remembers)
    (effort : (e.scene (e.seen t)).affirms) :
    ∃ xs : List F, xs.length ≤ e.now - (t+1) ∧ e.available t xs ∧
      (e.usingCues xs).intends e (e.seen t) := by
  obtain ⟨xs,size,seen,works⟩ := e.select past memory e.now
  exact ⟨xs,size,seen,effort.1,c.event,⟨⟨rfl,rfl⟩,.edge c.causes.1⟩,
    ⟨t,⟨past.1,past.2.1⟩,fun x mem => (seen x mem).1⟩,
    fun j h => works j h.1.1 h.1.2 h.2⟩

theorem exactIff {t : Nat} (past : e.first t) (memory : e.remembers)
    (effort : (e.scene (e.seen t)).affirms) :
    (∃ xs, e.available t xs ∧ (e.usingCues xs).exactly e (e.seen t)) ↔ e.noExtra t := by
  constructor
  · rintro ⟨xs,seen,_,u,_,_,all⟩ j lt joy contains
    exact all j ⟨⟨lt,joy⟩,fun x mem => contains x (seen x mem).1⟩
  · intro none
    obtain ⟨xs,_,seen,act,u,start,possible,all⟩ := e.chooseCues past memory effort
    exact ⟨xs,seen,act,u,start,possible,fun j h => none j h.1.1 h.1.2 (all j h)⟩

end Reprise

/-- III.36. A single earlier delight suffices for an exact return
under the episodic forecast. For practice with other means, test
whether every detail can be secured together. -/
theorem recalledScene (e : Reprise c F) (once : ∃ t, t < e.now ∧ e.delighted t)
    (memory : e.remembers)
    (law : ∀ t, e.first t → ∀ goal, (∀ x, goal x → e.seen t x) → e.replay goal)
    (free : ∀ t, e.first t → ∀ goal, e.part t goal → e.openAt t goal) :
    ∃ t, e.first t ∧
      (∀ x, e.seen t x → e.details x ∧ e.revives (· = x) (e.state t,e.feeling t)) ∧
      (∀ goal, e.part t goal → (e.scene goal).affirms) ∧
      (e.scene (e.seen t)).affirms ∧
      ((∀ j, t < j → j < e.now → ¬ e.delighted j) →
        e.again.intends e (e.seen t) ∧ e.again.exactly e (e.seen t)) ∧
      (∃ xs : List F, xs.length ≤ e.now - (t+1) ∧ e.available t xs ∧
        (e.usingCues xs).intends e (e.seen t)) ∧
      ((∃ xs, e.available t xs ∧ (e.usingCues xs).exactly e (e.seen t)) ↔ e.noExtra t) ∧
      (∃ xs : List F, xs.length ≤ e.now - (t+1) ∧ (∀ x ∈ xs, e.details x) ∧
        (e.answers t xs).exactly e (e.seen t)) ∧
      ¬ (e.scene (fun _ => False)).gain ∧
      ∀ {V : Type} (p : Plans c F V), p.choices.analyzed →
        (∀ goal, e.part t goal → (p.intends e goal ↔ p.covers goal)) ∧
        (p.directed → p.finite (e.seen t) →
          (p.intends e (e.seen t) ↔ ∀ x, e.seen t x → p.intends e (· = x))) := by
  obtain ⟨t,past⟩ := e.earliest once
  have whole : e.part t (e.seen t) := ⟨⟨e.item,past.2.1.1⟩,fun _ => id⟩
  have gain (goal) (part : e.part t goal) :=
    (e.dependence past goal part.2 (law t past goal part.2) (free t past goal part)).mpr
      ⟨memory,part.1⟩
  have effort := gainOption _ (gain _ whole)
  refine ⟨t,past,?_,fun g h => gainOption _ (gain g h),effort,e.onceOnly past effort,
    e.chooseCues past memory effort,e.exactIff past memory effort,e.datedReturn past memory effort,?_,?_⟩
  · intro x seen
    have cue := e.incidental past memory x seen
    exact ⟨cue.1,cue.2.2.1⟩
  · intro rise
    obtain ⟨_,⟨pair,hit,_⟩,_⟩ := (e.gainIff _ (law t past _ (fun _ h => h.elim))).mp rise
    obtain ⟨_,_,impossible,_⟩ := (e.association _ pair).mp hit
    exact impossible
  intro V p back
  have each (g) (h : e.part t g) := p.intendsIff e back g (gain g h)
  refine ⟨each,fun join bound => ?_⟩
  rw [each _ whole,p.combine join _ whole.1 bound]
  have one (x) (h : e.seen t x) :=
    each (· = x) ⟨⟨x,rfl⟩,by rintro _ rfl; exact h⟩
  constructor
  · intro separate x seen
    obtain ⟨u,op,yes⟩ := separate x seen
    exact (one x seen).mpr ⟨u,op,by rintro _ rfl; exact yes⟩
  · intro alone x seen
    obtain ⟨u,op,yes⟩ := (one x seen).mp (alone x seen)
    exact ⟨u,op,yes x rfl⟩

end Ethica.Proofs.III
