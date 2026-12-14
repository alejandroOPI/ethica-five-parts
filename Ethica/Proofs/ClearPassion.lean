import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.V

open I II III III.OriginOfAction

variable {X A W O U Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {old : Observer i U} {p : Production f}
  {t : History f W Act} {m : Mechanism f Act K D} {y : X} {j : K} {n : Nat}

namespace ClearPassion

/-- Keep the current value of one input. Set the remaining inputs
independently, and ask only about the resulting exercise at (y,j).
These are mathematical tests of a law, not proposed actual histories. -/
noncomputable def response (m : Mechanism f Act K D) (g y : X) (j : K)
    (z : X) (k : K) (base : X → K → D) (a : D) : D := by
  classical
  exact m.answer g y j (fun x l d => (if (x,l) = (z,k) then a else base x l) = d)

/-- A property of the rule alone, independent of any observer.
A pair of different values can never be substituted for each other
in all backgrounds without changing this effect. -/
def distinct (m : Mechanism f Act K D) (g y : X) (j : K) :=
  ∀ z k, m.uses (z,k) (y,j) → ∀ a b : D, a ≠ b →
    ∃ base, response m g y j z k base a ≠ response m g y j z k base b

/-- Clarity under thought. At each test the mind knows which
answer this exercise would give. No test directly queries a cause. -/
def understands (a : Form.Display o) (n : Nat) (t : History f W Act)
    (m : Mechanism f Act K D) (y : X) (j : K) :=
  ∀ z k, m.uses (z,k) (y,j) → ∀ base,
    a.knowsAgain (fun v => response m (t.source o.now) y j z k base (value t m z k o.now) =
      response m (t.source o.now) y j z k base (value t m z k v)) n o.now

/-- Exact residual ambiguity. After the full test there is still a
passion iff some used input can change invisibly to both the observer
and the exercise under every substitution. -/
theorem residual (h : Ground f) (op : Operation p t m) {a : Form.Display o}
    (known : understands a n t m y j) :
    passion o t m y j ↔
      ∃ z k, m.uses (z,k) (y,j) ∧ ∃ v, view o o.now = view o v ∧
        value t m z k o.now ≠ value t m z k v ∧
        ∀ base, response m (t.source o.now) y j z k base (value t m z k o.now) =
          response m (t.source o.now) y j z k base (value t m z k v) := by
  rw [(III.origins h op o y j).2]
  constructor
  · rintro ⟨z,k,used,hidden⟩
    refine ⟨z,k,used,Classical.byContradiction fun no => hidden fun v same =>
      Classical.byContradiction fun diff => no ⟨v,same,diff,fun base => ?_⟩⟩
    exact (a.iterated _ n o.now).mp (known z k used base) v same
  rintro ⟨z,k,used,v,same,diff,_⟩
  exact ⟨z,k,used,fun see => diff (see v same)⟩

/-- The old and the new views need not be globally ordered. -/
theorem activityIff (h : Ground f) (op : Operation p t m) (a : Form.Display o)
    (rich : distinct m (t.source o.now) y j) (n : Nat) :
    action o t m y j ↔ understands a n t m y j := by
  rw [(III.origins h op o y j).1]
  constructor
  · intro all z k used base
    apply (a.iterated _ _ _).mpr
    intro v same
    exact congrArg _ (all z k used v same)
  intro known z k used v same
  apply Classical.byContradiction
  intro diff
  obtain ⟨base,apart⟩ := rich z k used _ _ diff
  exact apart ((a.iterated _ _ _).mp (known z k used base) v same)

/-- For the affirmative and negative questions in III.58–59,
it suffices that each declared contributor make a difference
somewhere. The witnesses need not be the same background. -/
theorem binary {m : Mechanism f Act K Prop} {g : X} :
    distinct m g y j ↔ ∀ z k, m.uses (z,k) (y,j) →
      ∃ base, response m g y j z k base True ≠ response m g y j z k base False := by
  refine ⟨fun d z k used => d z k used True False (by simp),?_⟩
  intro diff z k used a b ne
  obtain ⟨base,apart⟩ := diff z k used
  refine ⟨base,?_⟩
  by_cases ha : a <;> by_cases hb : b <;> simp_all
  exact fun wrong => apart wrong.symm

/-- Support of a law restricted to assignments with exactly one
answer per question. The background need not be historically realized. -/
def supports (m : Mechanism f Act K D) (g y : X) (j : K) (keep : X → K → Prop) :=
  ∀ u v : X → K → D, (∀ z k, keep z k → u z k = v z k) →
    m.answer g y j (fun x l d => u x l = d) = m.answer g y j (fun x l d => v x l = d)

def least (m : Mechanism f Act K D) (g y : X) (j : K) :=
  ∀ keep, supports m g y j keep → ∀ z k, m.uses (z,k) (y,j) → keep z k

theorem declared (m : Mechanism f Act K D) (g y : X) (j : K) :
    supports m g y j (fun z k => m.uses (z,k) (y,j)) := by
  intro u v agree
  apply m.localAnswer
  intro z k used d
  rw [agree z k used]

/-- On binary exercises the structural condition is exactly that the
declared support be the least support of the answer on total inputs.
This allows a different setting for each indispensable contributor. -/
theorem leastIff {m : Mechanism f Act K Prop} {g : X} :
    least m g y j ↔ distinct m g y j := by
  classical
  constructor
  · intro small z k used a b diff
    apply Classical.byContradiction
    intro none
    have reduced : supports m g y j (fun u l => (u,l) ≠ (z,k)) := by
      intro u v agree
      have swap (p q : Prop) :
          response m g y j z k u p = response m g y j z k u q := by
        have same : response m g y j z k u a = response m g y j z k u b :=
          Classical.byContradiction fun ne => none ⟨u,ne⟩
        by_cases ha : a <;> by_cases hb : b <;> by_cases hp : p <;> by_cases hq : q <;>
          simp_all <;> exact same.symm
      have equal := swap (u z k) (v z k)
      unfold response at equal
      have set (r : X → K → Prop) (elsewhere : ∀ x l, (x,l) ≠ (z,k) → u x l = r x l) :
          (fun x l d => (if (x,l) = (z,k) then r z k else u x l) = d) =
            (fun x l d => r x l = d) := by
        funext x l d
        by_cases same : (x,l) = (z,k)
        · cases same
          simp
        simp [same,elsewhere x l same]
      rwa [set u (fun _ _ _ => rfl),set v agree] at equal
    exact (small _ reduced z k used) rfl
  intro rich keep ok z k used
  apply Classical.byContradiction
  intro no
  obtain ⟨base,ne⟩ := binary.mp rich z k used
  apply ne
  unfold response
  apply ok (fun x l => if (x,l) = (z,k) then True else base x l)
    (fun x l => if (x,l) = (z,k) then False else base x l)
  intro x l on
  have other : (x,l) ≠ (z,k) := by
    rintro eq
    cases eq
    exact no on
  simp [other]

end ClearPassion

open ClearPassion

/-- V.3, on the causal account of III.3. The subject, instant,
mechanism and particular mental exercise are held fixed.
The gain of information for this account is a conclusion. -/
theorem clearPassion (h : Ground f) (op : Operation p t m)
    (was : passion old t m (i.idea old.subject) j)
    (who : old.subject = o.subject) (whenEq : old.now = o.now)
    {a : Form.Display o} (known : understands a n t m (i.idea o.subject) j)
    (rich : distinct m (t.source o.now) (i.idea o.subject) j) :
    action o t m (i.idea o.subject) j ∧ ¬ passion o t m (i.idea o.subject) j ∧
    ∃ v, view old old.now = view old v ∧
      OriginOfAction.account t m (i.idea o.subject) j o.now ≠ OriginOfAction.account t m (i.idea o.subject) j v ∧
      view o o.now ≠ view o v := by
  have acts := (activityIff h op a rich n).mpr known
  obtain ⟨v,same,bad⟩ := was
  rw [who,whenEq] at bad
  exact ⟨acts,fun ⟨u,agree,diff⟩ => diff (acts u agree),
    v,same,bad,fun equal => bad (acts v equal)⟩

namespace ClearPassionTests

open III.ActiveLimitTests
open III.HelpfulImageTests (World Scene ideas ground)
open III.SupportForImagesTests (group other)

/-- A drive and an inhibitor. Each can make a difference at the
wire which registers the loss in III.59. -/
theorem essential (g : Nat) : distinct rule g 11 true := by
  apply binary.mpr
  intro z k used
  have eq : z = 14 := used.2
  subst z
  cases k
  · exact ⟨fun _ _ => True,by simp [response,rule,filter,other,group]⟩
  exact ⟨fun _ _ => False,by simp [response,rule,filter,other,group]⟩

def coarse : Form.Display (d.during 1) where
  write := display.write
  read := display.read

/-- Knowing the answer, with a genuine experience of pain,
does not give the counterfactual information, at any level. -/
theorem signOnly (n : Nat) :
    ActiveLimit.refers circuit 0 1 6 .pain ∧ circuit.calls 0 1 false 6 ∧
    clear (d.during 1) history rule 11 true ∧
    passion (d.during 1) history rule 11 true ∧
    ¬ understands coarse n history rule 11 true := by
  obtain ⟨_,pain,call,pass,_⟩ := ActiveLimitTests.contrast
  refine ⟨pain,call,Detail.paired.2.2.2.2.2.1,pass,fun enough => ?_⟩
  obtain ⟨v,same,ne⟩ := pass
  exact ne ((activityIff ground op coarse (essential _) n).mpr enough v same)

theorem reading (v : World) (k : Bool) : value history rule 14 k v = answer v 14 k :=
  (readIff ground op v 14 k _).mp ⟨_,rfl,rfl⟩

/-- Just one question. What would the response be if the
drive were on and the present state of the inhibitor retained? -/
noncomputable def test (w : World) :=
  response rule 0 11 true 14 false (fun _ _ => True) (value history rule 14 false w)

theorem testIff (w : World) : test w ↔ w.2 ≠ Scene.idle := by
  rw [test,reading]
  simp [response,rule,answer,filter,other,group]

noncomputable def inspect (n : Nat) : Observer ideas Prop :=
  { d.during n with view := fun _ w => test w }

noncomputable def reflected (n : Nat) : Form.Display (inspect n) where
  write p _ := p
  read _ _ same := congrFun same 0

/-- A single response suffices in the actual case. The observer
still confuses two histories, even at the point of evaluation. -/
theorem enough (n : Nat) :
    understands (reflected 1) n history rule 11 true ∧
    ∃ v, (inspect 1).now ≠ v ∧ view (inspect 1) (inspect 1).now = view (inspect 1) v := by
  constructor
  · intro z k used base
    apply ((reflected 1).iterated _ _ _).mpr
    intro v same
    have eq : z = 14 := used.2
    subst z
    have idle : v.2 = Scene.idle := by
      apply Classical.byContradiction
      intro no
      exact (testIff (d.date 1)).mp ((show test (d.date 1) = test v from same).mpr
        ((testIff v).mpr no)) rfl
    apply congrArg
    rw [reading,reading]
    change answer (d.date 1) 14 k = _
    simp [answer,idle,d]
  refine ⟨(false,.idle),fun eq => (by decide : true ≠ false) (congrArg Prod.fst eq),?_⟩
  change test (d.date 1) = test (false,.idle)
  simp [testIff,d]

theorem cease :
    ActiveLimit.refers circuit 0 1 6 .pain ∧ passion (d.during 1) history rule 11 true ∧
    action (inspect 1) history rule 11 true ∧ ¬ passion (inspect 1) history rule 11 true := by
  have past := ActiveLimitTests.contrast.2.2.2.1
  have act := clearPassion (o := inspect 1) (old := d.during 1)
    (i := ideas) (j := true) ground op past rfl rfl (enough 1).1 (essential _)
  exact ⟨ActiveLimitTests.contrast.2.1,past,act.1,act.2.1⟩

/-- The other question at 11 copies only the inhibitor, but the
mechanism declares both inputs. During recall the one test above
fully settles the copy under all interventions. A declared input
can nevertheless differ, as fatigue shows. -/
theorem idleInput (n : Nat) :
    understands (reflected 0) n history rule 11 false ∧
    clear (inspect 0) history rule 11 false ∧
    passion (inspect 0) history rule 11 false ∧
    ¬ distinct rule (history.source (inspect 0).now) 11 false := by
  have known : understands (reflected 0) n history rule 11 false := by
    intro z k used base
    apply ((reflected 0).iterated _ _ _).mpr
    intro v same
    have eq : z = 14 := used.2
    subst z
    have no : v.2 ≠ Scene.idle :=
      (testIff v).mp ((show test (d.date 0) = test v from same).mp
        ((testIff _).mpr (by simp [d])))
    rw [reading,reading]
    change response _ _ _ _ _ _ _ (answer (d.date 0) 14 k) = _
    cases k <;> simp [response,rule,filter,other,answer,group,d,no]
  have pass : passion (inspect 0) history rule 11 false := by
    apply (III.origins ground op _ _ _).2.mpr
    refine ⟨14,true,⟨.inl rfl,rfl⟩,fun fixed => ?_⟩
    have eq := fixed (true,.fatigue) (by
      change test (d.date 0) = test (true,.fatigue)
      simp [testIff,d])
    rw [reading,reading] at eq
    change answer (d.date 0) 14 true = _ at eq
    simp [answer,group,d] at eq
  refine ⟨known,?_,pass,fun rich => ?_⟩
  · intro v same
    have no : v.2 ≠ Scene.idle :=
      (testIff v).mp ((show test (d.date 0) = test v from same).mp
        ((testIff _).mpr (by simp [d])))
    have read (w : World) : value history rule 11 false w = answer w 11 false :=
      (readIff ground op w _ _ _).mp ⟨_,rfl,rfl⟩
    rw [read,read]
    change answer (d.date 0) 11 false = _
    simp [answer,no,d]
  obtain ⟨v,same,ne⟩ := pass
  exact ne ((activityIff ground op (reflected 0) rich n).mpr known v same)

end ClearPassionTests

end Ethica.Proofs.V
