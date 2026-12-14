import Ethica.Proofs.Freedom

namespace Ethica.Proofs.V

open PartIII PartIV Affect

variable {X S O L A W T Act N H Rule : Type} {f : I.Frame X A W}

/-- The second coordinate tests whether the agent could distinguish
two answers to the question of eternity. It ranges over epistemic
alternatives, without positing worlds where the doctrine is false. -/
def informedOf (known : Bool) (view : S → O) (s : S × Bool) :=
  (view s.1, if known then some s.2 else none)

def practical (q : S → L) (s : S × Bool) := q s.1

theorem independent (known : Bool) (view : S → O) (q : S → L) :
    PartII.Determines (informedOf known view) (practical q) ↔
      PartII.Determines view q := by
  constructor
  · exact fun read s t eq => read (s,true) (t,true)
      (congrArg (fun o => (o, if known then some true else none)) eq)
  · exact fun read _ _ eq => read _ _ (congrArg Prod.fst eq)

theorem practicalExercise (known : Bool) (view : S → O) (q : S → Prop) :
    IV.exercises (informedOf known view) (practical q) ↔ IV.exercises view q := by
  rw [IV.exerciseIff,IV.exerciseIff,(IV.rationalQuestions (informedOf known view) _).1,(IV.rationalQuestions view _).1,independent]

theorem sameReach (known : Bool) (fine coarse : S → O) :
    IV.Refines (informedOf known fine) (informedOf known coarse) ↔
      IV.Refines fine coarse := by
  constructor
  · intro reads
    apply (independent known fine coarse).mp
    exact fun _ _ same => congrArg Prod.fst (reads _ _ same)
  · intro reads s t same
    exact Prod.ext (reads _ _ (congrArg Prod.fst same)) (show (informedOf known fine s).2 =
      (informedOf known fine t).2 from congrArg Prod.snd same)

theorem sameGain (known : Bool) (before after : S → O) :
    IV.adds (informedOf known before) (informedOf known after) ↔ IV.adds before after := by
  rw [(IV.rationalQuestions _ _).2.2.2,(IV.rationalQuestions before after).2.2.2,sameReach,sameReach]

/-- The same comparison of available operations as in IV.46 and
IV.72, now admitting every question about the enlarged space. -/
def preferred (known : Bool) (feasible : X → Prop) (result : X → Int) (x : X) :=
  feasible x ∧ ∀ y, feasible y →
    ¬ IV.adds (informedOf known (IV.access (result x))) (informedOf known (IV.access (result y)))

theorem sameChoice (known : Bool) (feasible : X → Prop) (result : X → Int) (x : X) :
    preferred known feasible result x ↔ IV.undominated feasible result x := by
  simp only [preferred,IV.undominated,sameGain]

def extended (known : Bool) (j : II.Judgment S O L) :
    II.Judgment (S × Bool) (O × Option Bool) L where
  signal := informedOf known j.signal
  reality := practical j.reality
  interpret o := j.interpret o.1
  supported s := by
    obtain ⟨t,same,right⟩ := j.supported s.1
    exact ⟨(t,s.2),congrArg (fun v => (v,if known then some s.2 else none)) same,right⟩

/-- IV.22 supplies the preserving response. IV.24 reduces its
rational exercise to adequacy of the judgment about the task. -/
theorem ownAction (known : Bool) {world : World X} {o : I.Order f H Rule}
    {l : III.Life world T Act} {p : I.Production f} (d : III.Dynamics l o N)
    (b : III.Embodiment l o p) (x : X) (n : N)
    (own : IV.ownPower d x n) (c : Option X) (j : II.Judgment S O L) :
    (III.Active (extended known j) ∧ l.internal x (d.response n c)) ↔ II.Adequate j := by
  rw [IV.rationalSurvival]
  rw [(IV.priorityOfEffort d b x).1] at own
  have safe := (((own.2.2 c _).mp rfl).2)
  exact ⟨fun act => (independent known _ _).mp act.1,
    fun adequate => ⟨(independent known _ _).mpr adequate,safe⟩⟩

/-- The answers to the old practical questions remain available on
the same evidence. The extra question itself has a different status. -/
theorem extraQuestion (view : S → O) (s : S) (known : Bool) :
    IV.exercises (informedOf known view) (fun w => w.2 = true) ↔ known = true := by
  rw [IV.exerciseIff,IV.executable]
  cases known
  · exact ⟨fun knows => (Bool.false_ne_true
      (Eq.mpr (knows (s,false) (s,true) rfl) rfl)).elim,fun h => by cases h⟩
  · exact ⟨fun _ => rfl,fun _ _ _ same =>
      congrArg (fun b => b = true) (Option.some.inj (congrArg Prod.snd same))⟩

/-- The scope of the counterfactual is the practical judgments,
comparisons and choice rules of Part IV. -/
structure PracticalPriority (known : Bool) (f : I.Frame X A W) : Prop where
  actions : ∀ {S O L T Act N H Rule : Type} {world : World X} {o : I.Order f H Rule}
    {l : III.Life world T Act} {p : I.Production f} (d : III.Dynamics l o N),
    III.Embodiment l o p → ∀ x n, IV.ownPower d x n →
    ∀ c (j : II.Judgment S O L),
      (III.Active (extended known j) ∧ l.internal x (d.response n c)) ↔ II.Adequate j
  choice : ∀ {Z : Type} (feasible : Z → Prop) (value : Z → Int) (z : Z),
    preferred known feasible value z ↔ IV.undominated feasible value z
  religion : ∃ g, I.Root f g ∧ IV.Highest f g ∧
    ∀ {S : Type} (v : S → X → Prop) x q, IV.needsForAction f v x q →
      IV.exercises (informedOf known v) (practical q) ∧
      ¬ IV.exercises (informedOf known (IV.omitConcept f v g)) (practical q)
  piety : ∀ {Y S O D : Type} {c : III.Scene Y} {mine : S → O} {other : S → D}
    (e : IV.Exchange c mine other), ¬ PartII.Determines mine other →
    ∀ q, IV.exercises (informedOf known mine) (practical q) →
      e.means.aims true e.expects
        (fun w => IV.exercises (informedOf known (e.receives w)) (practical q))
  generosity : ∀ {Y : Type} (a : Affect), avoids a → ∀ {room : Nat}, 0 < room →
    ∀ plan : IV.Occasion Y true room, plan.aims ∧
      ∀ reply, preferred known (IV.feasibleReply room) (fun r => worth (a.add r)) reply ↔
        reply = positive room
  fidelity : ∀ benefit cost, cost < benefit → ∀ intent,
    preferred known (fun b => b = true ∨ b = false)
      (fun b => IV.proceeds benefit cost b b) intent ↔ intent = true
  courage : ∀ {S O : Type} (v : S → O) (risk strength : S → Impulse),
    (∀ s, 0 < (risk s).force) →
      (IV.exercises (informedOf known v)
        (practical (fun s => Overcomes (IV.flip (strength s)) (IV.flip (risk s)))) ↔
       IV.exercises v (fun s => Overcomes (strength s) (risk s)))

theorem p41 (h : I.Ground f) (i : II.Ideas f) (known : Bool) :
    PracticalPriority known f := by
  constructor
  · exact fun d => ownAction known d
  · exact sameChoice known
  · obtain ⟨g,r,_,_,highest,_⟩ := IV.highestProfile h i
    refine ⟨g,r,highest,?_⟩
    intro S v x q need
    rw [practicalExercise,practicalExercise]
    exact (highest v x).2.1 q need
  · intro Y S O D c mine other e gap q act
    have usable := (IV.exerciseIff _ _).mp ((practicalExercise _ _ _).mp act)
    obtain ⟨effort,u,start,possible,goal⟩ := (IV.educationalExchange e gap).1 q usable
    exact ⟨effort,u,start,possible,fun w yes => (practicalExercise _ _ _).mpr (goal w yes)⟩
  · intro Y a hostile room can plan
    obtain ⟨⟨reply,chosen⟩,all,_⟩ := IV.helpfulChoice a hostile can plan
    refine ⟨(all reply chosen).2.1,fun r => ?_⟩
    rw [sameChoice]
    exact IV.selection a r room
  · intro benefit cost surplus intent
    rw [sameChoice]
    exact (IV.p72 benefit cost surplus).1 intent
  · intro S O v risk strength felt
    rw [practicalExercise]
    have eq := funext fun s => propext (IV.p69 (risk s) (strength s) (felt s)).2
    rw [eq]

end Ethica.Proofs.V
