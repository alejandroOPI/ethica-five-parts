import Ethica.Proofs.RecallRelief
import Ethica.Proofs.Attribution

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HelpfulImage ImaginedAffection PursuingImages SupportForImages HinderingImage

variable {X A W O S N Act K R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K R} {out : Output X K R}
  {d : Trials o Nat} {before : Trials o S} {n j l : Nat} {a e x z : X}
  {excludes : X → X → Prop}

namespace PreservingLove

/-- III.13S. Attribute the original passage to a perceived contact
when the other inputs at work in the tested results can be retained
on the comparison trials. This condition is independent of the sign
of the change. The thought that accompanies joy is the idea of the
affection. The new thought need not be that idea. -/
def encounter (d : Trials o Nat) (before : Trials o S) (r : CausalAccount f)
    (panel : X → Prop) (j : Nat) (e : X) : V.Context Unit X X where
  joy _ := moreWays (thinking before r panel) (thinking (atTime d j) r panel)
  sadness _ := moreWays (thinking (atTime d j) r panel) (thinking before r panel)
  withIdea _ := (d.during j).sees
  presents y u := y = i.idea e ∧
    BodilyDispositions.contact d.event r d.date j o.subject u e ∧
    ∀ b, panel b → f.holds (d.date j) b → ∃ s, apart r (d.date j) (before.date s) e b

theorem loveIff (h : Ground f) (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (first : TrialsOfPower (atTime d j) r panel) :
    (encounter d before r panel j e).love x () ↔ Benefit d before r panel j x e := by
  have same : moreWays (thinking before r panel) (thinking (atTime d j) r panel) ↔
      moreWays (bodily before r panel) (bodily (atTime d j) r panel) := by
    simp only [moreWays,thresholds h need base,thresholds h need first]
  constructor
  · rintro ⟨gain,_,_,_,hit,others⟩
    exact ⟨hit,same.mp gain,others⟩
  intro good
  exact ⟨same.mpr good.increase,_,(atTime d j).represented h first.reg () e good.contact.1,
    rfl,good.contact,good.other⟩

/-- A sign of continued existence need supply only the requirement
peculiar to x, when the body and the rest of the background are in
place. It does not entail that x actually survives. -/
theorem stillHere (h : Ground f) (reg : d.Registered r o.subject)
    (hit : BodilyDispositions.contact d.event r d.date j o.subject x e)
    (later : j ≤ n) (shared : background d e x n)
    (affirm : ∃ u, d.event n o.subject u ∧ f.needs u x)
    (clear : ¬ veto d o.subject excludes n x) :
    presents d o.subject (signature i) excludes j e n x := by
  obtain ⟨u,ev,depends⟩ := affirm
  have now := ImaginedAffection.actual d h reg ev
  apply (marksIff d h reg hit later clear).mpr
  exact fun key old => ⟨u,ev,carriesAll shared now (natureOfNeed depends) key old⟩

/-- Apply the competition test of III.13 to the *excluding*
affection. Its resource use can be tested without assuming that
any carrier of the loved image has disappeared. -/
def conflicts (d : Trials o Nat) (r : CausalAccount f) (excludes : X → X → Prop)
    (l : Nat) (x a : X) :=
  ∃ budget : Resource r o.subject a, ∀ u, d.event l o.subject u → excludes u x →
    ∀ req, r.rule a req → ∃ y, req y ∧ budget.limit (d.date l) < budget.load u + budget.cost y

theorem blocked (h : Ground f) (reg : d.Registered r o.subject)
    (against : veto d o.subject excludes l x)
    (tight : conflicts d r excludes l x a) :
    ¬ f.holds (d.date l) a := by
  obtain ⟨u,ev,against⟩ := against
  obtain ⟨budget,limit⟩ := tight
  obtain ⟨_,_,own,works⟩ := (ImaginedAffection.actual d h reg ev).input
  intro yes
  obtain ⟨req,rule,acts⟩ := r.covers _ _ yes
  obtain ⟨_,member,over⟩ := limit _ ev against req rule
  exact Nat.not_le_of_lt over (budget.joint _ _ _ (works _ own) (acts _ member))

/-- Removing one common exercise lowers every positive finite test
by one. If it is among the first k entries, move the last into its place. -/
private theorem removeOne {P : X → Prop} {x : X} (hx : P x) (k : Nat) :
    Fits P (k+1) ↔ Fits (fun y => P y ∧ y ≠ x) k := by
  classical
  constructor
  · rintro ⟨a,ok,inj⟩
    have diff (j : Fin k) : a j.castSucc ≠ a (Fin.last k) :=
      fun eq => (by have := congrArg Fin.val (inj eq); simp at this; omega)
    refine ⟨fun j => if a j.castSucc = x then a (Fin.last k) else a j.castSucc,?_,?_⟩
    · intro j
      dsimp only
      split
      · next eq => exact ⟨ok _,fun hit => diff j (eq.trans hit.symm)⟩
      · next ne => exact ⟨ok _,ne⟩
    intro u v eq
    have same : a u.castSucc = a v.castSucc := by
      dsimp only at eq
      split at eq <;> split at eq
      · next eu ev => exact eu.trans ev.symm
      · exact (diff v eq.symm).elim
      · exact (diff u eq).elim
      · exact eq
    exact Fin.ext (congrArg (fun j : Fin (k+1) => j.val) (inj same))
  · exact fun fit => adjoinMovement fit (fun _ h => h.1) hx (fun h => h.2 rfl)

private theorem cancelOne {P Q : X → Prop} {x : X} (p : P x) (q : Q x) :
    moreWays P Q ↔ moreWays (fun y => P y ∧ y ≠ x) (fun y => Q y ∧ y ≠ x) := by
  constructor
  · rintro ⟨_|k,fit,no⟩
    · exact (no ⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩).elim
    exact ⟨k,(removeOne q k).mp fit,mt (removeOne p k).mpr no⟩
  · rintro ⟨k,fit,no⟩
    exact ⟨k+1,(removeOne q k).mpr fit,mt (removeOne p k).mp no⟩

/-- Only the common exercises need a bound. Either side can have
arbitrarily many exercises outside their intersection. -/
theorem cancelShared {P Q : X → Prop} {k : Nat}
    (bound : ¬ Fits (fun y => P y ∧ Q y) k) :
    moreWays P Q ↔ moreWays (new Q P) (new P Q) := by
  induction k generalizing P Q with
  | zero => exact (bound ⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩).elim
  | succ k ih =>
    by_cases meet : ∃ x, P x ∧ Q x
    · obtain ⟨x,hp,hq⟩ := meet
      rw [cancelOne hp hq]
      have smaller : ¬ Fits (fun y => (P y ∧ y ≠ x) ∧ (Q y ∧ y ≠ x)) k := by
        rintro ⟨a,ok,inj⟩
        apply bound
        exact (removeOne (P := fun y => P y ∧ Q y) ⟨hp,hq⟩ k).mpr
          ⟨a,fun j => ⟨⟨(ok j).1.1,(ok j).2.1⟩,(ok j).1.2⟩,inj⟩
      rw [ih (P := fun y => P y ∧ y ≠ x) (Q := fun y => Q y ∧ y ≠ x) smaller]
      have unchanged {A B : X → Prop} (hb : B x) :
          new (fun y => B y ∧ y ≠ x) (fun y => A y ∧ y ≠ x) = new B A := by
        funext y
        by_cases eq : y = x
        · subst y; simp [new,hb]
        simp [new,eq]
      rw [unchanged hq,unchanged hp]
    · have left : new Q P = P := funext fun y =>
        propext ⟨And.left,fun p => ⟨p,fun q => meet ⟨y,p,q⟩⟩⟩
      have right : new P Q = Q := funext fun y =>
        propext ⟨And.left,fun q => ⟨q,fun p => meet ⟨y,p,q⟩⟩⟩
      rw [left,right]

/-- Every sufficient rule for this bodily result lacks at least
one contributing exercise. Different rules can fail for different reasons. -/
def interrupted (r : CausalAccount f) (w : W) (a : X) :=
  ∀ req, r.rule a req → ∃ u, req u ∧ ¬ r.exerts w u a

theorem interruptedIff {w : W} : interrupted r w a ↔ ¬ f.holds w a := by
  constructor
  · intro stop yes
    obtain ⟨req,rule,all⟩ := r.covers w a yes
    obtain ⟨u,mem,no⟩ := stop req rule
    exact no (all u mem)
  · intro no req rule
    exact Classical.byContradiction fun none => no (r.sufficient _ _ rule w fun u mem =>
      Classical.byContradiction fun off => none ⟨u,mem,off⟩)

/-- A possible compensating thought at exclusion. Its bodily result
was unavailable both at the encounter and throughout the comparison
trials. This tests exercised rules, independently of the affect. -/
def replacement (d : Trials o Nat) (before : Trials o S) (r : CausalAccount f)
    (panel : X → Prop) (j l : Nat) (y : X) :=
  thinking (atTime d l) r panel y ∧ interrupted r (d.date j) (i.object y) ∧
    ∀ s, interrupted r (before.date s) (i.object y)

/-- A newly available thought at exclusion cannot come from an old
ability acquired with the loved object. Every such route is blocked.
Only fidelity at exclusion is used, without a further power trial. -/
theorem replacements (h : Ground f) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel) (base : TrialsOfPower before r panel)
    (against : veto d o.subject excludes l x)
    (tight : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      conflicts d r excludes l x a) :
    new (thinking before r panel) (thinking (atTime d l) r panel) =
      replacement d before r panel j l := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨⟨a,check,rfl⟩,t,act⟩,no⟩
    have old : ¬ bodily before r panel a :=
      fun yes => no ((correspondence h need base _).mpr ⟨a,yes,rfl⟩)
    have off : ¬ f.holds (d.date j) a := fun yes =>
      blocked h reg against (tight a ⟨⟨check,(),member need check yes⟩,old⟩)
        (d.fidelity l a (occurs act))
    refine ⟨⟨⟨a,check,rfl⟩,t,act⟩,?_,?_⟩
    · rw [i.faithful]
      exact interruptedIff.mpr off
    · rw [i.faithful]
      exact fun s => interruptedIff.mpr fun yes => old ⟨check,s,member need check yes⟩
  · rintro ⟨present,_,off⟩
    refine ⟨present,?_⟩
    intro was
    obtain ⟨a,⟨_,s,active⟩,rfl⟩ := (correspondence h need base _).mp was
    rw [i.faithful] at off
    exact interruptedIff.mp (off s) (occurs active)

/-- Compare the whole repertoire with one starting point. The
original joy supplies the finite bound needed for cancellation.
Neither the body nor the mind at exclusion needs an assigned size. -/
theorem sadnessIff (h : Ground f) (reg : d.Registered r o.subject)
    (love : (encounter d before r panel j e).love x ())
    (need : requiresBody r o.subject panel) (base : TrialsOfPower before r panel)
    (against : veto d o.subject excludes l x)
    (tight : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      conflicts d r excludes l x a) :
    moreWays (thinking (atTime d l) r panel) (thinking before r panel) ↔
      moreWays (replacement d before r panel j l)
        (new (thinking (atTime d l) r panel) (thinking before r panel)) := by
  obtain ⟨k,_,no⟩ := love.1
  rw [← replacements h reg need base against tight]
  apply cancelShared (k := k)
  rintro ⟨a,ok,inj⟩
  exact no ⟨a,fun u => (ok u).2,inj⟩

/-- Check the rules exercised at exclusion against the old encounter.
This one-sided control requires no comparison of sizes. -/
def noNewSupply (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (j l : Nat) :=
  ∀ a, panel a → ∀ req, r.rule a req → req o.subject →
    (∀ u, req u → r.exerts (d.date l) u a) →
    ∀ u, req u → r.exerts (d.date j) u a

theorem noReplacement (need : requiresBody r o.subject panel)
    (same : noNewSupply d r panel j l) (y : X) :
    ¬ replacement d before r panel j l y := by
  rintro ⟨⟨⟨a,check,rfl⟩,_,act⟩,stop,_⟩
  obtain ⟨req,rule,all⟩ := r.covers _ _ (d.fidelity l a (occurs act))
  rw [i.faithful] at stop
  obtain ⟨u,mem,off⟩ := stop req rule
  exact off (same a check req rule (need a check req rule) all u mem)

theorem withoutReplacement {B N L : X → Prop}
    (gain : moreWays B N) (none : ∀ y, ¬ new B L y) :
    moreWays L N ∧ (moreWays L B ↔ ∃ y, new L B y) := by
  have sub (y) (yes : L y) : B y := Classical.byContradiction fun off => none y ⟨yes,off⟩
  obtain ⟨k,fit,no⟩ := gain
  have small : ¬ Fits (fun y => L y ∧ B y) k := by
    rintro ⟨a,ok,inj⟩
    exact no ⟨a,fun u => (ok u).2,inj⟩
  refine ⟨⟨k,fit,?_⟩,witness,?_⟩
  · rintro ⟨a,ok,inj⟩
    exact no ⟨a,fun u => sub _ (ok u),inj⟩
  rintro ⟨y,hit⟩
  exact (cancelShared (P := L) (Q := B) small).mpr
    ⟨1,⟨fun _ => y,fun _ => hit,fun _ _ _ => Subsingleton.elim _ _⟩,
      fun ⟨a,ok,_⟩ => none _ (ok 0)⟩

/-- The subject can also suffer a strict decrease from the *same*
standard used for joy. Besides loss of a newly regained thought,
test a capacity already possessed at that standard. An additional
unrelated capacity could otherwise compensate for the loss. -/
theorem commonStandard (h : Ground f) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (later : TrialsOfPower (atTime d l) r panel)
    (against : veto d o.subject excludes l x) (tight : conflicts d r excludes l x a)
    (old : bodily before r panel a) {k : Nat}
    (cap : Capacity (bodily (atTime d l) r panel) k)
    (noOffset : ∀ b, bodily (atTime d l) r panel b → bodily before r panel b) :
    moreWays (thinking (atTime d l) r panel) (thinking before r panel) := by
  have gone : ¬ bodily (atTime d l) r panel a :=
    fun ⟨_,_,act⟩ => blocked h reg against tight (occurs act)
  have down : moreWays (bodily (atTime d l) r panel) (bodily before r panel) :=
    ⟨k+1,adjoinMovement cap.1 noOffset old gone,fun yes => Nat.not_succ_le_self _ (cap.2 _ yes)⟩
  simpa only [moreWays,thresholds h need base,thresholds h need later] using down

end PreservingLove
open PreservingLove

/-- III.19. Affirming the continued existence of the loved thing
revives an image. With the replay and organizational premises of
III.12 the mind gains power and supports a carrier of the image.
The opposite report defeats presentation. Under competition it
also costs a thought in whose production that very carrier's idea
participated. For sadness we compare departures with replacement
exercises. Without fresh supply, exclusion lowers power relative
to preservation. A fall below the original standard costs one of
the abilities held already at that standard. -/
theorem p19 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (love : (encounter d before r panel j e).love x ())
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (first : TrialsOfPower (atTime d j) r panel)
    (later : j ≤ n) (shared : background d e x n)
    (affirm : ∃ u, d.event n o.subject u ∧ f.needs u x)
    (clear : ¬ veto d o.subject excludes n x)
    (play : Replay d r panel x e j n) (now : TrialsOfPower (atTime d n) r panel)
    (controlled : ∀ z, d.event n o.subject z → IncludesNature f z x →
      control before (atTime d n) r panel z)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (inside : partners d before r panel members n)
    (minimal : ∀ u, members u → indispensable q members u)
    (against : veto d o.subject excludes l x)
    (tight : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      conflicts d r excludes l x a)
    (other : ∀ a, new (bodily before r panel) (bodily (atTime d j) r panel) a →
      ∀ z, d.event n o.subject z → IncludesNature f z x →
        apart r (d.date n) (d.date l) (i.idea z) (i.idea a)) :
    presents d o.subject (signature i) excludes j e n x ∧
    pursuit d q t m out (signature i) e n ∧
    moreWays (thinking before r panel) (thinking (atTime d n) r panel) ∧
    ¬ presents d o.subject (signature i) excludes j e l x ∧
    (moreWays (thinking (atTime d l) r panel) (thinking before r panel) ↔
      moreWays (replacement d before r panel j l)
        (new (thinking (atTime d l) r panel) (thinking before r panel))) ∧
    (noNewSupply d r panel j l →
      moreWays (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) ∧
      (moreWays (thinking (atTime d l) r panel) (thinking before r panel) ↔
        ∃ y, new (thinking (atTime d l) r panel) (thinking before r panel) y)) ∧
    ∃ a z, Path f.cause x a ∧ Actual d r o.subject n z ∧ IncludesNature f z x ∧
      toward q t m out (i.idea o.subject) (i.idea z) (d.date n) ∧
      new (thinking before r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      new (thinking (atTime d l) r panel) (thinking (atTime d n) r panel) (i.idea a) ∧
      decisive r (d.date n) (d.date l) (i.idea z) (i.idea a) := by
  have good := (loveIff h need base first).mp love
  have image := stillHere h reg good.contact later shared affirm clear
  obtain ⟨z,ev,dep⟩ := affirm
  obtain ⟨a,added⟩ := witness good.increase
  obtain ⟨path,up,_,effort,act,origin,route,_,gain⟩ :=
    supportAt h op reg ev dep shared need good.contact added good.other play base now
      (controlled z ev (natureOfNeed dep)) view dates law within inside minimal
  have off : ¬ f.holds (d.date l) (i.idea a) :=
    mt (d.fidelity l a) (blocked h reg against (tight a added))
  obtain ⟨_,input⟩ := up.1.2
  have joy := gain good.increase
  refine ⟨image,effort,joy,defeated d h reg against,
    sadnessIff h reg love need base against tight,?_,
    a,z,path,act,origin,route,up,⟨up.1,fun ⟨_,_,used⟩ => off (occurs used)⟩,
    isolate (occurs input) off (other a added z act.event origin)⟩
  intro same
  apply withoutReplacement joy
  rw [replacements h reg need base against tight]
  exact noReplacement need same

end Ethica.Proofs.III
