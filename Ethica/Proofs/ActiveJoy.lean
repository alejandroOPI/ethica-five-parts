import Ethica.Proofs.EnjoyingPower
import Ethica.Proofs.StrengthOfDesire

namespace Ethica.Proofs.III

open I II PartII II.Form SelfAccess IdeaEvents ReflectiveOrder BodilyKnowledge
  HelpfulImage PowerVariation EnjoyingPower StrengthOfDesire OriginOfAction

namespace ActiveJoy

variable {X A W V : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {d : Trials o Nat}
  {panel : X → Prop} (c : Circuit d r panel)

/-- Activity at the very output which registers the new exercise.
The observer must settle its causal account as well as its value. -/
def active (n : Nat) (e : X) :=
  OriginOfAction.action (d.during n) c.t c.m (i.idea o.subject) (c.wire e)

theorem activeIff (n : Nat) (e : X) :
    active c n e ↔ ∀ u j, c.m.uses (u,j) (i.idea o.subject,c.wire e) →
      OriginOfAction.clear (d.during n) c.t c.m u j :=
  (origins c.ground c.op (d.during n) _ _).1

theorem exactView (n : Nat) (e : X)
    (separates : ∀ v, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) v →
      d.date n = v) : active c n e := by
  apply (activeIff c n e).mpr
  exact fun _ _ _ v same => congrArg _ (separates v same)

/-- A sufficient condition which does not demand that the observer
distinguish histories. Only at this affirmative output must the
contributing inputs be recoverable. -/
def readable (n : Nat) (e : X) :=
  ∀ u j, c.m.uses (u,j) (i.idea o.subject,c.wire e) →
    ∀ v, value c.t c.m (i.idea o.subject) (c.wire e) v = True →
      value c.t c.m u j (d.date n) = value c.t c.m u j v

theorem byAnswer {n : Nat} {e : X} (recover : readable c n e)
    (yes : c.known n e true) : active c n e := by
  apply (activeIff c n e).mpr
  intro u j uses v same
  obtain ⟨_,_,rfl,_,_,out⟩ := yes v ((c.view.same _ _ _).mpr same)
  exact recover _ _ uses v (((OriginOfAction.readIff c.ground c.op v _ _ _).mp out).trans
    (eq_true rfl))

/-- A joy with an active newly acquired exercise, and the
conscious request on that same returning route. No conclusion
about every other contributor to every other response follows. -/
def joint (s t : Nat) (e : X) :=
  let mind := fun n => thinking (atTime d n) r panel
  moreWays (mind s) (mind t) ∧ new (mind s) (mind t) (i.idea e) ∧
  c.calls s t true e ∧ active c t e

theorem request {s t : Nat} {e : X} (before : c.Trial s) (after : c.Trial t)
    (gain : moreWays (thinking (atTime d s) r panel) (thinking (atTime d t) r panel))
    (movement : new (bodily (atTime d s) r panel) (bodily (atTime d t) r panel) e)
    (thought : new (thinking (atTime d s) r panel)
      (thinking (atTime d t) r panel) (i.idea e)) :
    c.calls s t true e ∧ (joint c s t e ↔ active c t e) := by
  have ask : c.calls s t true e := (c.callsIff before after movement.1.1).mpr movement
  exact ⟨ask,fun yes => yes.2.2.2,fun act => ⟨gain,thought,ask,act⟩⟩

/-- A change of the conscious response requires a change in some
actual input, by I.29 (total) and the local necessity argument of II.44.
The active exercise settles that input. -/
def freshInput (s t : Nat) (e : X) :=
  ∃ u j, c.m.uses (u,j) (i.idea o.subject,c.wire e) ∧
    value c.t c.m u j (d.date s) ≠ value c.t c.m u j (d.date t) ∧
    OriginOfAction.clear (d.during t) c.t c.m u j

theorem contributor {s t : Nat} {e : X} (works : joint c s t e) :
    freshInput c s t e := by
  obtain ⟨_,_,⟨negative,positive⟩,agency⟩ := works
  obtain ⟨_,_,rfl,_,_,before⟩ := negative _ rfl
  obtain ⟨_,_,rfl,_,_,after⟩ := positive _ rfl
  have left := (OriginOfAction.readIff c.ground c.op _ _ _ _).mp before
  have right := (OriginOfAction.readIff c.ground c.op _ _ _ _).mp after
  have required := (NecessityOfReason.necessaryIff c.ground c.op
    (expressed c.op (i.idea o.subject) (c.wire e)) (d.date s) _).mpr left
  apply Classical.byContradiction
  intro none
  have same : NecessityOfReason.inputs c.t c.m (i.idea o.subject) (c.wire e)
      (d.date s) (d.date t) := by
    intro u j edge z
    have fixed : value c.t c.m u j (d.date s) = value c.t c.m u j (d.date t) :=
      Classical.byContradiction fun diff =>
        none ⟨u,j,edge,diff,(activeIff c t e).mp agency u j edge⟩
    rw [OriginOfAction.readIff c.ground c.op,OriginOfAction.readIff c.ground c.op,fixed]
  have bad := (right.symm.trans (required _ same)).mp rfl
  contradiction

/-- III.9 on the specific route of III.58. The change concerns what
the subject strives for. The earlier negative answer already involves
conscious striving on this very route. -/
theorem consciousBoth {s t : Nat} {e : X} (check : panel e) (joined : joint c s t e) :
    ∀ n, n = s ∨ n = t →
      AwareEffort.conscious c.q c.nature c.t c.m c.out (i.idea o.subject)
        (c.view.atLevel 1) (d.date n) := by
  intro n atEnd
  refine ⟨_,_,c.via e check,?_⟩
  rcases atEnd with rfl|rfl
  · exact fun v same => (joined.2.2.1.1 v same).1
  exact fun v same => (joined.2.2.1.2 v same).1

end ActiveJoy

variable {X A W V K B : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {d : Trials o Nat} {n : Nat}
  {Y L U R : Type} {g : Frame Y L U} {j : Ideas g} {p : Observer j R}
  {run : Trials p Nat} {rules : CausalAccount g} {panel : Y → Prop}

/-- Separate experiments. Start with a registered event. In this case the
adequate answer concerns the subject's own positive contribution.
III.53 yields a particular newly enabled exercise. On a circuit
which can recover the inputs to that affirmative response, the
mind acts on the very route on which it knows itself to strive. -/
theorem pairedActivity (a : II.Form.Display o) (h : Ground f) (prod : Production f)
    (ev : BodyEvidence o prod r o.subject K)
    (reg : d.Registered r o.subject) {outside : X → Prop}
    (post : Regeneration.Postulate r i o.subject outside) (base : W → B)
    (loss : Regeneration.Interrupt r o.subject outside base (d.date n))
    (access : Access d r o.subject base n) (dates : agrees i o.subject)
    (lift : ∀ z, d.event n o.subject z → Path f.cause (i.idea o.subject) (i.idea z))
    (next : ∀ z, d.event n o.subject z → CompleteAt (d.during n) z)
    {e : X} (hit : d.event n o.subject e)
    (q : Panel o.subject run rules panel) (c : Circuit run rules panel) {s t : Nat} {x : Y}
    (first : c.Trial s) (last : c.Trial t)
    (before : q.tracks r (d.date n) base s)
    (after : q.tracks r (d.date n) (a.atLevel 1) t)
    (finite : ∃ k, Capacity (q.acts s) k)
    (aligned : ∀ y, panel y → q.bypass s y → q.guide y = x)
    (cover : ∀ z, d.event n o.subject z →
      ∃ y, panel y ∧ q.read y = z ∧ q.ready t y ∧ ¬ q.bypass s y)
    (up : control (atTime run s) (atTime run t) rules panel x)
    (down : control (atTime run t) (atTime run s) rules panel x)
    (recover : ∀ y, panel y → d.event n o.subject (q.read y) → ActiveJoy.readable c t y) :
    (∀ k, a.knowsAgain (fun w => input r w o.subject e) k (d.date n)) ∧
    ¬ knowsSelf i o.subject base (d.date n) ∧
    ∃ y, d.event n o.subject (q.read y) ∧
      aware a (d.date n) (i.idea (i.idea (q.read y))) ∧
      new (affirmed r o.subject base (d.date n))
        (affirmed r o.subject (a.atLevel 1) (d.date n)) (q.read y) ∧
      ActiveJoy.joint c s t y ∧ ActiveJoy.freshInput c s t y := by
  obtain ⟨again,self⟩ := ActiveJoy.selfOfContribution a reg hit dates
  obtain ⟨gap,rise,y,event,aware,additional,body,mind,_⟩ :=
    III.pairedReflection a h prod ev reg post base loss access dates lift next self q first.power last.power
      before after finite aligned cover up down
  obtain ⟨calls,iff⟩ := ActiveJoy.request c first last rise body mind
  have joined := iff.mpr (ActiveJoy.byAnswer c (recover y body.1.1 event) calls.2)
  exact ⟨again,gap,y,event,aware,additional,joined,ActiveJoy.contributor c joined⟩

/-- III.58. The exercise reflected on and the exercise to which
the conscious effort returns are the same. Earlier evidence permits
a world without that exercise. At both comparison trials the
circuit already tests the partners and alternative routes of III.53.
The gain supplies the path for II.22. Only the dates of the higher
idea remain to be checked for that stronger perception. -/
theorem p58 {tested : X → Prop} (c : Circuit d r tested)
    (ext : i.aspect o.subject = i.extension) {s t : Nat} {e : X}
    (check : tested e) (hit : d.event n o.subject e)
    (first : c.Trial s) (last : c.Trial t)
    (finite : ∃ k, Capacity (bodily (atTime d s) r tested) k)
    (only : ∀ y, tested y → f.cause (c.source e) y → y = e)
    (up : control (atTime d s) (atTime d t) r tested (c.source e))
    (down : preserve d r tested s t (c.source e) e)
    (base : W → B) (possible : ∃ v, base (d.date n) = base v ∧ ¬ f.holds v e)
    (before : reads d r base n s (c.source e) e)
    (after : reads d r (c.view.atLevel 1) n t (c.source e) e)
    (recover : ActiveJoy.readable c t e) :
    (∀ k, c.view.knowsAgain (fun w => input r w o.subject e) k (d.date n)) ∧
    knowsSelf i o.subject (c.view.atLevel 1) (d.date n) ∧
    (aware c.view (d.date n) (i.idea (i.idea e)) ↔ CompleteAt (d.during n) e) ∧
    new (affirmed r o.subject base (d.date n))
      (affirmed r o.subject (c.view.atLevel 1) (d.date n)) e ∧
    ActiveJoy.joint c s t e ∧ ActiveJoy.freshInput c s t e ∧
    ∀ l, l = s ∨ l = t →
      AwareEffort.conscious c.q c.nature c.t c.m c.out (i.idea o.subject)
        (c.view.atLevel 1) (d.date l) := by
  obtain ⟨self,again,yes,iff,changed⟩ := III.p53 c.view c.ground c.reg c.need check
    hit c.dates first.power last.power finite only up down base before
  obtain ⟨v,same,absent⟩ := possible
  have unknown : ¬ affirmed r o.subject base (d.date n) e :=
    fun known => absent (occurs (known v same))
  have gain := iff.mpr ⟨after,unknown,last.standBy e check,first.sole e check⟩
  obtain ⟨_,body,mind,_,path⟩ := changed gain
  have seen := Form.awareAtSource d c.view c.ground ext c.reg hit path
  obtain ⟨calls,active⟩ := ActiveJoy.request c first last gain body mind
  have joined := active.mpr (ActiveJoy.byAnswer c recover calls.2)
  exact ⟨again,self,seen,⟨yes,unknown⟩,joined,ActiveJoy.contributor c joined,
    ActiveJoy.consciousBoth c check joined⟩

end Ethica.Proofs.III
