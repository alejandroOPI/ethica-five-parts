import Ethica.Proofs.Certainty
import Ethica.Proofs.KnowingIdeas
import Ethica.Proofs.HelpfulImage
import Ethica.Proofs.Reprise
import Ethica.Proofs.ApprovalEffort

namespace Ethica.Proofs.III

open I II PartII Form SelfAccess IdeaEvents ReflectiveOrder BodilyKnowledge
open HelpfulImage PowerVariation

variable {X A W V K B C : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i V} {r : CausalAccount f} {d : Trials o Nat} {n : Nat}
  {Y L U R : Type} {g : Frame Y L U} {j : Ideas g} {p : Observer j R}
  {run : Trials p Nat} {rules : CausalAccount g} {panel : Y → Prop}

namespace EnjoyingPower

/-- The question is whether the subject contributes to an exercised
rule, even if it cannot produce this effect on its own. -/
def affirmed (r : CausalAccount f) (body : X) (view : W → B) (w : W) (e : X) :=
  Knows (fun s t => view s = view t) (fun v => input r v body e) w

theorem recognized (a : II.Form.Display o) (reg : d.Registered r o.subject)
    {e : X} (hit : d.event n o.subject e) :
    affirmed r o.subject (a.atLevel 1) (d.date n) e := by
  obtain ⟨req,law,own,acts⟩ := (reg.laws n).active _ _ o.includes hit
  exact fun v same => ⟨req,law,own,fun z key =>
    (reg.laws n).stable _ _ o.includes hit z (acts z key) v ((a.same _ _ _).mp same)⟩

/-- No knowledge of even one such positive contribution is possible
on a report that leaves the existence of this mind in doubt. -/
theorem none {body : X} {w : W} {view : W → B} (dates : agrees i body)
    (gap : ¬ knowsSelf i body view w) (e : X) : ¬ affirmed r body view w e := by
  intro yes
  apply gap
  intro v same
  obtain ⟨_,_,own,acts⟩ := yes v same
  exact (dates v).mpr (r.present _ _ _ (acts body own))

/-- An experiment on the same person's responses, possibly described
with a different vocabulary. Each response tests a particular exercise
of that person. The guide is a candidate input, not a conclusion about
what the person can do. -/
structure Panel (body : X) (run : Trials p Nat) (rules : CausalAccount g)
    (panel : Y → Prop) where
  names : Y → X
  subject : names p.subject = body
  read : Y → X
  guide : Y → Y
  ground : Ground g
  need : requiresBody rules p.subject panel

namespace Panel

variable {body : X} (q : Panel body run rules panel) {w : W}
  {old : W → B} {fine : W → C} {s t : Nat}

def tracks (r : CausalAccount f) (w : W) (view : W → B) (t : Nat) :=
  ∀ y, panel y → (rules.exerts (run.date t) (q.guide y) y ↔
    affirmed r (q.names p.subject) view w (q.read y))

/-- A route is available apart from the guide. -/
def ready (t : Nat) (y : Y) :=
  ∃ req, rules.rule y req ∧ req (q.guide y) ∧
    ∀ z, req z → z ≠ q.guide y → rules.exerts (run.date t) z y

def bypass (t : Nat) (y : Y) :=
  ∃ req, rules.rule y req ∧ ¬ req (q.guide y) ∧
    ∀ z, req z → rules.exerts (run.date t) z y

abbrev acts (_q : Panel body run rules panel) (t : Nat) := bodily (atTime run t) rules panel
abbrev thinks (_q : Panel body run rules panel) (t : Nat) := thinking (atTime run t) rules panel

theorem actsOf (link : q.tracks r w fine t) {y : Y} (test : panel y)
    (route : q.ready t y) (yes : affirmed r body fine w (q.read y)) : q.acts t y := by
  obtain ⟨req,law,_,others⟩ := route
  refine ⟨test,(),req,law,q.need y test req law,?_⟩
  intro z key
  by_cases eq : z = q.guide y
  · subst z
    exact (link y test).mpr (by rw [q.subject]; exact yes)
  exact others z key eq

theorem knowsOf (link : q.tracks r w old s) {y : Y} (act : q.acts s y)
    (only : ¬ q.bypass s y) : affirmed r body old w (q.read y) := by
  obtain ⟨test,_,req,law,_,used⟩ := act
  have key : req (q.guide y) := Classical.byContradiction fun no =>
    only ⟨req,law,no,used⟩
  simpa only [q.subject] using (link y test).mp (used _ key)

/-- For two views of the same situation, any old exercise is
retained if the other inputs are ready and no old exercise bypassed
its guide. Only an additional positive answer on the panel can
make the joy strictly greater from the same starting point. -/
theorem stronger {k l start : Nat}
    (first : TrialsOfPower (atTime run s) rules panel)
    (last : TrialsOfPower (atTime run t) rules panel)
    (before : q.tracks r w old s) (after : q.tracks r w fine t)
    (only : ∀ y, panel y → ¬ q.bypass s y)
    (later : ∀ y, panel y → ¬ q.bypass t y)
    (prior : ∀ y, panel y → q.ready s y)
    (paths : ∀ y, panel y → q.ready t y)
    (keep : ∀ v, fine w = fine v → old w = old v)
    (left : Capacity (q.thinks s) k) (right : Capacity (q.thinks t) l)
    (up : start ≤ k) :
    k - start < l - start ↔ ∃ y, panel y ∧
      affirmed r body fine w (q.read y) ∧ ¬ affirmed r body old w (q.read y) := by
  have a : Capacity (q.acts s) k :=
    ⟨(thresholds q.ground q.need first k).mpr left.1,
      fun m fit => left.2 m ((thresholds q.ground q.need first m).mp fit)⟩
  have b : Capacity (q.acts t) l :=
    ⟨(thresholds q.ground q.need last l).mpr right.1,
      fun m fit => right.2 m ((thresholds q.ground q.need last m).mp fit)⟩
  have retained (y) (act : q.acts s y) : q.acts t y :=
    q.actsOf after act.1 (paths y act.1)
      (fun v eq => q.knowsOf before act (only y act.1) v (keep v eq))
  rw [show k - start < l - start ↔ k < l by omega, freshMovement a b retained]
  constructor
  · rintro ⟨y,hit,missing⟩
    exact ⟨y,hit.1,q.knowsOf after hit (later y hit.1),
      fun yes => missing (q.actsOf before hit.1 (prior y hit.1) yes)⟩
  rintro ⟨y,test,yes,no⟩
  exact ⟨y,q.actsOf after test (paths y test) yes,fun hit => no (q.knowsOf before hit (only y test))⟩

/-- An already working rule bypasses the tested input. The
downward control of III.11 keeps all its contributors active. -/
theorem carry {x y : Y} (hit : panel y) (saved : q.bypass s y)
    (same : q.guide y = x)
    (down : control (atTime run t) (atTime run s) rules panel x) :
    q.acts t y := by
  obtain ⟨req,law,miss,acts⟩ := saved
  obtain ⟨_,away,_⟩ := down () y hit (rules.sufficient _ _ law _ acts)
  refine ⟨hit,(),req,law,q.need _ hit _ law,fun z key => ?_⟩
  exact away z (fun eq => miss ((eq.trans same.symm) ▸ key)) (acts _ key)

end Panel

end EnjoyingPower

open EnjoyingPower

/-- Comparison across two experiments. The onset of reflective self-knowledge yields a new
affirmed contribution. Other responses
can be active already. We need one prepared response per
registered affection without an old route around its guide.
For earlier independent responses the guide must agree with
the input held apart in the comparison of III.11. -/
theorem pairedReflection (a : II.Form.Display o) (h : Ground f) (prod : Production f)
    (ev : BodyEvidence o prod r o.subject K)
    (reg : d.Registered r o.subject) {outside : X → Prop}
    (post : Regeneration.Postulate r i o.subject outside) (base : W → B)
    (loss : Regeneration.Interrupt r o.subject outside base (d.date n))
    (access : Access d r o.subject base n) (dates : agrees i o.subject)
    (lift : ∀ z, d.event n o.subject z → Path f.cause (i.idea o.subject) (i.idea z))
    (next : ∀ z, d.event n o.subject z → CompleteAt (d.during n) z)
    (self : knowsSelf i o.subject (a.atLevel 1) (d.date n))
    (q : Panel o.subject run rules panel) {s t : Nat} {x : Y}
    (first : TrialsOfPower (atTime run s) rules panel)
    (last : TrialsOfPower (atTime run t) rules panel)
    (before : q.tracks r (d.date n) base s)
    (after : q.tracks r (d.date n) (a.atLevel 1) t)
    (finite : ∃ k, Capacity (q.acts s) k)
    (aligned : ∀ y, panel y → q.bypass s y → q.guide y = x)
    (cover : ∀ e, d.event n o.subject e →
      ∃ y, panel y ∧ q.read y = e ∧ q.ready t y ∧ ¬ q.bypass s y)
    (up : control (atTime run s) (atTime run t) rules panel x)
    (down : control (atTime run t) (atTime run s) rules panel x) :
    ¬ knowsSelf i o.subject base (d.date n) ∧
    moreWays (q.thinks s) (q.thinks t) ∧
    ∃ y, d.event n o.subject (q.read y) ∧
      aware a (d.date n) (i.idea (i.idea (q.read y))) ∧
      new (affirmed r o.subject base (d.date n))
        (affirmed r o.subject (a.atLevel 1) (d.date n)) (q.read y) ∧
      new (q.acts s) (q.acts t) y ∧ new (q.thinks s) (q.thinks t) (j.idea y) ∧
      Path (IdeaOrder g j) (j.idea x) (j.idea y) := by
  obtain ⟨gap,iff,_⟩ := II.p23 d a h prod ev reg post base loss access dates lift next
  obtain ⟨e,hit,_,_,reflected⟩ := iff.mp self
  obtain ⟨y,test,rfl,ready,only⟩ := cover _ hit
  have fresh := recognized a reg hit
  have previous (u) (used : q.acts s u) : q.bypass s u :=
    Classical.byContradiction fun no =>
      EnjoyingPower.none dates gap _ (q.knowsOf before used no)
  have keep (u) (used : q.acts s u) : q.acts t u :=
    q.carry used.1 (previous u used) (aligned u used.1 (previous u used)) down
  have add : new (q.acts s) (q.acts t) y :=
    ⟨q.actsOf after test ready fresh,fun yes => only (previous y yes)⟩
  obtain ⟨k,count⟩ := finite
  have gain : moreWays (q.acts s) (q.acts t) :=
    ⟨k+1,adjoinMovement count.1 keep add.1 add.2,
      fun yes => Nat.not_succ_le_self _ (count.2 _ yes)⟩
  obtain ⟨parallel,_,help,_⟩ := III.p11 q.ground q.need first last up down
  exact ⟨gap,parallel.mp gain,y,hit,reflected,⟨fresh,EnjoyingPower.none dates gap _⟩,
    add,(help y add).1,(help y add).2.1⟩

/-- Special case where all responses require their own guide.
Knowledge of self is initially absent, so the initial count is zero. -/
theorem fromRest (a : II.Form.Display o) (h : Ground f) (prod : Production f)
    (ev : BodyEvidence o prod r o.subject K)
    (reg : d.Registered r o.subject) {outside : X → Prop}
    (post : Regeneration.Postulate r i o.subject outside) (base : W → B)
    (loss : Regeneration.Interrupt r o.subject outside base (d.date n))
    (access : Access d r o.subject base n) (dates : agrees i o.subject)
    (lift : ∀ z, d.event n o.subject z → Path f.cause (i.idea o.subject) (i.idea z))
    (next : ∀ z, d.event n o.subject z → CompleteAt (d.during n) z)
    (self : knowsSelf i o.subject (a.atLevel 1) (d.date n))
    (q : Panel o.subject run rules panel) {s t : Nat} {x : Y}
    (first : TrialsOfPower (atTime run s) rules panel)
    (last : TrialsOfPower (atTime run t) rules panel)
    (before : q.tracks r (d.date n) base s)
    (after : q.tracks r (d.date n) (a.atLevel 1) t)
    (only : ∀ y, panel y → ¬ q.bypass s y)
    (cover : ∀ e, d.event n o.subject e → ∃ y, panel y ∧ q.read y = e ∧ q.ready t y)
    (up : control (atTime run s) (atTime run t) rules panel x)
    (down : control (atTime run t) (atTime run s) rules panel x) :
    ¬ knowsSelf i o.subject base (d.date n) ∧
    moreWays (q.thinks s) (q.thinks t) ∧
    ∃ y, d.event n o.subject (q.read y) ∧
      aware a (d.date n) (i.idea (i.idea (q.read y))) ∧
      new (affirmed r o.subject base (d.date n))
        (affirmed r o.subject (a.atLevel 1) (d.date n)) (q.read y) ∧
      new (q.acts s) (q.acts t) y ∧ new (q.thinks s) (q.thinks t) (j.idea y) ∧
      Path (IdeaOrder g j) (j.idea x) (j.idea y) := by
  have gap := (II.p23 d a h prod ev reg post base loss access dates lift next).1
  have empty (u) (used : q.acts s u) := EnjoyingPower.none dates gap _
    (q.knowsOf before used (only u used.1))
  have cap : Capacity (q.acts s) 0 := by
    refine ⟨⟨Fin.elim0,fun j => Fin.elim0 j,fun ⦃j⦄ => Fin.elim0 j⟩,?_⟩
    rintro k ⟨_,all,_⟩
    exact Nat.le_of_not_gt (fun pos => empty _ (all ⟨0,pos⟩))
  refine pairedReflection a h prod ev reg post base loss access dates lift next self q first last
    before after ⟨0,cap⟩ (fun y mem yes => (only y mem yes).elim) ?_ up down
  intro e hit
  obtain ⟨y,test,eq,route⟩ := cover e hit
  exact ⟨y,test,eq,route,only y test⟩

section OneHistory

variable {tested : X → Prop} {s t : Nat} {x e : X}

namespace EnjoyingPower

/-- One input to a thought registers whether this subject can affirm
its contribution to the original exercise. The other inputs and the
existence of alternative rules are independent questions. -/
def reads (d : Trials o Nat) (r : CausalAccount f) (view : W → B) (n t : Nat) (x e : X) :=
  r.exerts (d.date t) (i.idea x) (i.idea e) ↔ affirmed r o.subject view (d.date n) e

/-- The new positive distinction is about this exercise. The
counterfactual can preserve the subject while removing the effect. -/
theorem splitIff {base : W → B} {fine : W → C}
    (need : requiresBody r o.subject tested) (check : tested e)
    (yes : affirmed r o.subject fine (d.date n) e) :
    ¬ affirmed r o.subject base (d.date n) e ↔
      ∃ v, base (d.date n) = base v ∧ fine (d.date n) ≠ fine v ∧ ¬ f.holds v e := by
  constructor
  · intro missing
    apply Classical.byContradiction
    intro no
    apply missing
    intro v same
    apply member need check
    exact Classical.byContradiction fun off =>
      no ⟨v,same,fun eq => off (occurs (yes v eq)),off⟩
  rintro ⟨v,same,_,off⟩ known
  exact off (occurs (known v same))

/-- Under control of all other contributors, any exercise gained
on the panel must be the one reached by this source. -/
theorem locate (need : requiresBody r o.subject tested)
    (only : ∀ y, tested y → f.cause x y → y = e)
    (up : control (atTime d s) (atTime d t) r tested x) {y : X}
    (gain : new (bodily (atTime d s) r tested) (bodily (atTime d t) r tested) y) : y = e := by
  obtain ⟨check,_,act⟩ := gain.1
  have here := occurs act
  obtain ⟨_,others,_⟩ := up () y check here
  have off : ¬ f.holds (d.date s) y := fun yes => gain.2 ⟨check,(),member need check yes⟩
  obtain ⟨req,law,used,_⟩ := (isolate here off others).1
  exact only _ check (r.produces _ _ law _ used)

/-- Earlier contributors to other exercises stay available. No
comparison of the two routes to e is required. In particular an
earlier substitute for x can be gone at the later trial. -/
def preserve (d : Trials o Nat) (r : CausalAccount f) (tested : X → Prop)
    (s t : Nat) (x e : X) :=
  ∀ y, tested y → y ≠ e → f.holds (d.date s) y →
    apart r (d.date s) (d.date t) x y ∧
    apart r (d.date s) (d.date t) (i.idea x) (i.idea y)

/-- The increase direction of III.11 only needs the forward control. -/
theorem gained (h : Ground f) (need : requiresBody r o.subject tested)
    (first : TrialsOfPower (atTime d s) r tested) (last : TrialsOfPower (atTime d t) r tested)
    (only : ∀ y, tested y → f.cause x y → y = e)
    (up : control (atTime d s) (atTime d t) r tested x)
    (gain : moreWays (thinking (atTime d s) r tested) (thinking (atTime d t) r tested)) :
    new (bodily (atTime d s) r tested) (bodily (atTime d t) r tested) e := by
  have rise : moreWays (bodily (atTime d s) r tested) (bodily (atTime d t) r tested) := by
    simpa only [moreWays,thresholds h need first,thresholds h need last] using gain
  obtain ⟨y,add⟩ := SupportForImages.witness rise
  exact locate need only up add ▸ add

open ApprovalEffort in
/-- Exact test for joy on this panel. The observer can already
have other exercises. Only the earlier repertoire must be finite.
The controls apply to inputs, never to the size of the gain. -/
theorem joyIff (h : Ground f) (need : requiresBody r o.subject tested)
    (first : TrialsOfPower (atTime d s) r tested) (last : TrialsOfPower (atTime d t) r tested)
    (finite : ∃ k, Capacity (bodily (atTime d s) r tested) k)
    (check : tested e) (only : ∀ y, tested y → f.cause x y → y = e)
    (up : control (atTime d s) (atTime d t) r tested x)
    (down : preserve d r tested s t x e)
    (base : W → B) (before : reads d r base n s x e)
    {fine : W → C} (yes : affirmed r o.subject fine (d.date n) e) :
    moreWays (thinking (atTime d s) r tested) (thinking (atTime d t) r tested) ↔
      reads d r fine n t x e ∧ ¬ affirmed r o.subject base (d.date n) e ∧
      ready d r e (i.idea x) t ∧ ¬ bypass d r e (i.idea x) s := by
  constructor
  · intro gain
    have add := gained h need first last only up gain
    obtain ⟨thought,_,_,_,⟨req,law,own,acts⟩,_,decides⟩ := helped h need first last up add
    have path : ready d r e (i.idea x) t :=
      ⟨req,law,own,decides.2.2 _ law acts,fun z key _ => acts z key⟩
    have on : r.exerts (d.date t) (i.idea x) (i.idea e) := acts _ (decides.2.2 _ law acts)
    exact ⟨iff_of_true on yes,mt before.mpr decides.2.1,path,
      (criterion check path on decides.2.1).mp thought⟩
  · rintro ⟨after,unknown,path,exclusive⟩
    have on := after.mpr yes
    have thought := (criterion check path on (mt before.mp unknown)).mpr exclusive
    obtain ⟨y,now,eq⟩ := (correspondence h need last _).mp thought.1
    have same : y = e := by simpa only [i.faithful] using congrArg i.object eq
    subst y
    have absent : ¬ bodily (atTime d s) r tested e :=
      fun yes => thought.2 ((correspondence h need first _).mpr ⟨e,yes,rfl⟩)
    have back : control (atTime d t) (atTime d s) r tested x := by
      intro _ y test active
      have ne : y ≠ e := by
        rintro rfl
        exact absent ⟨check,(),member need check active⟩
      exact ⟨(),down y test ne active⟩
    have parallel := (III.p11 h need first last up back).1
    have keep (u) (old : bodily (atTime d s) r tested u) : bodily (atTime d t) r tested u := by
      apply Classical.byContradiction
      intro lost
      have eq := locate need only back (y := u) ⟨old,lost⟩
      exact lost (eq.symm ▸ now)
    obtain ⟨k,count⟩ := finite
    exact parallel.mp ⟨k+1,adjoinMovement count.1 keep now absent,
      fun many => Nat.not_succ_le_self _ (count.2 _ many)⟩

end EnjoyingPower

namespace ActiveJoy

/-- The II.43 reflection test applied to one's contribution
to an actual event. A correct affirmative answer alone would
not supply the settlement obtained here from registration. -/
theorem selfOfContribution (a : II.Form.Display o) (reg : d.Registered r o.subject)
    {n : Nat} {e : X} (hit : d.event n o.subject e) (dates : agrees i o.subject) :
    (∀ k, a.knowsAgain (fun w => input r w o.subject e) k (d.date n)) ∧
    knowsSelf i o.subject (a.atLevel 1) (d.date n) := by
  let target := fun w => input r w o.subject e
  have sure := recognized a reg hit
  have right : Certainty.right o (fun _ => True) target (d.date n) := (eq_true (sure _ rfl)).symm
  have settled : Profiles.Settled (o.view (i.idea o.subject)) target (d.date n) :=
    fun v same => propext (iff_of_true (sure _ rfl) (sure v ((a.same _ _ _).mpr same)))
  have again (k) : a.knowsAgain target k (d.date n) := by
    have eq : Certainty.right o (fun _ => True) target = target := by
      funext w
      exact propext ⟨fun yes => of_eq_true (Eq.symm yes),fun yes => (eq_true yes).symm⟩
    rw [← eq]
    exact (Certainty.reflectionIff a _ _ k _).mpr ⟨right,settled⟩
  refine ⟨again,?_⟩
  intro v same
  obtain ⟨_,_,own,acts⟩ := again 1 v same v rfl
  exact (dates v).mpr (r.present _ _ _ (acts _ own))

end ActiveJoy

/-- III.53 in a single history. Reflect on a registered exercise,
then compare responses to two views of that episode. Prior doubt
concerns that exercise alone. The same person may already know
that they exist. -/
theorem p53 (a : II.Form.Display o) (h : Ground f) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject tested) (check : tested e)
    (hit : d.event n o.subject e) (dates : agrees i o.subject)
    (first : TrialsOfPower (atTime d s) r tested) (last : TrialsOfPower (atTime d t) r tested)
    (finite : ∃ k, Capacity (bodily (atTime d s) r tested) k)
    (only : ∀ y, tested y → f.cause x y → y = e)
    (up : control (atTime d s) (atTime d t) r tested x)
    (down : preserve d r tested s t x e)
    (base : W → B) (before : reads d r base n s x e) :
    knowsSelf i o.subject (a.atLevel 1) (d.date n) ∧
    (∀ k, a.knowsAgain (fun w => input r w o.subject e) k (d.date n)) ∧
    affirmed r o.subject (a.atLevel 1) (d.date n) e ∧
    (moreWays (thinking (atTime d s) r tested) (thinking (atTime d t) r tested) ↔
      reads d r (a.atLevel 1) n t x e ∧ ¬ affirmed r o.subject base (d.date n) e ∧
      ApprovalEffort.ready d r e (i.idea x) t ∧ ¬ ApprovalEffort.bypass d r e (i.idea x) s) ∧
    (moreWays (thinking (atTime d s) r tested) (thinking (atTime d t) r tested) →
      (∃ v, base (d.date n) = base v ∧ a.atLevel 1 (d.date n) ≠ a.atLevel 1 v ∧ ¬ f.holds v e) ∧
      new (bodily (atTime d s) r tested) (bodily (atTime d t) r tested) e ∧
      new (thinking (atTime d s) r tested) (thinking (atTime d t) r tested) (i.idea e) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea e) ∧
      Path f.cause (i.idea o.subject) (i.idea e)) := by
  obtain ⟨again,self⟩ := ActiveJoy.selfOfContribution a reg hit dates
  have yes := recognized a reg hit
  have iff := joyIff h need first last finite check only up down base before yes
  refine ⟨self,again,yes,iff,?_⟩
  intro gain
  have add := gained h need first last only up gain
  have parallel := helped h need first last up add
  -- The new thought itself contains an exercised rule. Its edge belongs
  -- to the single causal order shared by the two trials and the encounter.
  obtain ⟨_,_,⟨req,rule,own,_⟩,_⟩ := parallel.2.2
  exact ⟨(splitIff need check yes).mp (iff.mp gain).2.1,add,parallel.1,parallel.2.1,
    .edge (r.produces _ _ rule _ own)⟩

/-- The stronger perception claim even in an idle comparison. Here a
separate intervention at the encounter can supply the missing path. -/
theorem EnjoyingPower.atEncounter (a : II.Form.Display o) (h : Ground f)
    (ext : i.aspect o.subject = i.extension) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject tested) (check : tested e)
    (hit : d.event n o.subject e) (remove : Interrupt r i (d.date n) o.subject e) :
    aware a (d.date n) (i.idea (i.idea e)) ↔ CompleteAt (d.during n) e := by
  have seen := d.represented h reg n e hit
  obtain ⟨_,law,own,_⟩ := (indispensable (d.during n) seen (need _ check)
    (fun v => (reg.laws n).dated _ _ o.includes hit v |>.mp) remove).1
  exact Form.awareAtSource d a h ext reg hit (.edge (r.produces _ _ law _ own))

end OneHistory
end Ethica.Proofs.III
