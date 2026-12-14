import Ethica.Proofs.JointAttachment
import Ethica.Proofs.ResemblingAffectTests

namespace Ethica.Proofs.III.JointAttachmentTests

open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect ResemblingAffect
  JointAttachment AccidentalAffectTests ResemblingAffectTests

/-- In the III.16 tests both attachments concern 9. But removing
the acquired response eliminates both changes. In particular
contact with 9 cannot itself consume the resource needed for 7. -/
theorem bothLearned :
    Joint d account (panel true) (panel false) 0 5 6 7 9 (fun _ => True) ∧
    ¬ Hurt d account (panel false) 4 6 9 7 ∧ ¬ obstructs account 1 8 7 := by
  refine ⟨⟨loveAndHate.2,loveAndHate.1⟩,?_,?_⟩
  · intro pain
    have same := (similar false).unaffected
    exact pain.2.1.2 (same ▸ pain.2.1.1)
  intro cost
  obtain ⟨_,_,_,_,body,_,use⟩ := AccidentalAffectTests.fresh 6 (.inr rfl)
  exact blocked cost (use _ body) ⟨rfl,off 6 (by decide)⟩

/-- Change just the response of 7 and its idea 17. They fail in the
presence of the stranger (trials 5 and 6), independently of the
learned pattern. Use the old off/on rows of the table for them.
All other responses, in particular 6 and 16, keep their rows. -/
def row (n e : Nat) := if e % 10 = 7 then (if n = 5 ∨ n = 6 then 5 else 0) else n

def f : Frame Nat Nat World :=
  { frame with holds := fun w e => live (w.1,row w.2 e) e }

theorem partner (w : World) (z e : Nat) (hit : edge z e) :
    live (w.1,row w.2 e) z ↔ f.holds w z := by
  change live _ z ↔ live (w.1,row w.2 z) z
  by_cases h : e % 10 = 7
  · have eq : z = 0 ∨ z = 1 ∨ z = 11 := by unfold edge at hit; omega
    rcases eq with rfl|rfl|rfl <;> exact Iff.rfl
  have ok : z % 10 ≠ 7 := by unfold edge at hit; omega
  simp [row,h,ok]

def r : CausalAccount f where
  rule := Rule
  exerts w z e := acts (w.1,row w.2 e) z e ∧ f.holds w z
  produces := account.produces
  external := account.external
  present _ _ _ hit := hit.2
  covers := by
    intro w e yes
    obtain ⟨req,law,use⟩ := account.covers (w.1,row w.2 e) e yes
    exact ⟨req,law,fun z mem =>
      ⟨use z mem,(partner w z e (account.produces _ _ law z mem)).mp (use z mem).1⟩⟩
  sufficient e req law w use :=
    account.sufficient _ _ law (w.1,row w.2 e) (fun z mem => (use z mem).1)

theorem h : Ground f := by
  refine ⟨ground.classification,ground.cognition,⟨(true,0),0,trivial,fun _ mode => (mode.2.1
    (only mode.1).symm).elim⟩,⟨r.reasons.substances⟩,?_,ground.unity,ground.fixed,ground.abundant,
    ground.joint,ground.endowed⟩
  exact Discernible.substances (Witness.labelTests rfl)

def i : Ideas f where
  thought := ideas.thought
  extension := ideas.extension
  distinct := ideas.distinct
  idea := ideas.idea
  object := ideas.object
  faithful := ideas.faithful
  aspect := ideas.aspect
  thinking := ideas.thinking

theorem dates (e) : IdeaEvents.agrees i e := by
  intro w
  simp [f,i,ideas,row,live]

def observer : Observer i World where
  act := o.act
  before := o.before
  asymmetric := o.asymmetric
  thinking := o.thinking
  now := o.now
  actual := by rintro _ (rfl : _ = 11); rfl
  fidelity x := (dates x _).mp
  subject := 1
  a3 := o.a3
  focus := o.focus
  absent := ⟨(false,0),Bool.false_ne_true⟩
  object := o.object
  includes := o.includes
  view := o.view

def tr : Trials observer Nat where
  date := d.date
  actual := by rintro _ _ (rfl : _ = 11); rfl
  fidelity _ x := (dates x _).mp
  event n x e := d.event (row n e) x e

abbrev atDay (n) := atTime tr n

theorem registered (n) : Registration (tr.during n) r (tr.event n) := by
  refine ⟨fun _ e _ _ => dates e,?_,?_⟩
  · intro x e mem ev
    obtain ⟨req,rule,part,use⟩ := (laws (row n e)).active x e mem ev
    exact ⟨req,rule,part,fun z yes =>
      ⟨use z yes,(partner (true,n) z e (account.produces _ _ rule z yes)).mp (use z yes).1⟩⟩
  intro x e _ _ z active v same
  have eq : tr.date n = v := same
  exact eq ▸ active

theorem eventAt (n) : ∃ e, tr.event n 1 e := by
  by_cases yes : stranger n
  · exact ⟨8,(AccidentalAffectTests.fresh n yes).1⟩
  refine ⟨7,rfl,.inr (.inr (.inr (.inl rfl))),rfl,?_⟩
  unfold stranger at yes
  simpa [row,yes] using off 0 (by decide)

theorem record : tr.Registered r 1 := by
  obtain ⟨e,hit⟩ := eventAt 0
  exact ⟨registered,⟨0,e,hit,II.p12 _ h (registered 0) 1 rfl e hit⟩,fun no => (no rfl).elim⟩

theorem trials (n b) : TrialsOfPower (atDay n) r (panel b) := by
  obtain ⟨e,hit⟩ := eventAt n
  refine ⟨⟨fun _ => registered n,⟨(),e,hit,tr.represented h record _ _ hit⟩,
    fun no => (no rfl).elim⟩,?_,?_⟩
  · rintro a ⟨check,s,act⟩
    exact ⟨s,rfl,by cases b <;> simp [panel,topic] at check <;> simp [check],occurs act⟩
  rintro s _ (rfl : _ = (topic b).effect) _
  refine ⟨(false,n),Bool.false_ne_true,?_⟩
  intro z ne
  cases b <;> simp [i,ideas,observer,r,atDay,atTime,tr,d,acts,topic,row,f] at ne ⊢
  all_goals grind [live]

theorem controlAt (u v b) :
    control (atDay u) (atDay v) r (panel b) (if b then 5 else 1) := by
  rintro _ _ (rfl : _ = (topic b).effect) _
  refine ⟨(),?_,?_⟩
  all_goals
    intro z diff active
    cases b <;> simp [i,ideas,r,topic,atDay,tr,d,atTime,acts,row,f] at diff active ⊢
    all_goals
      first
      | exact (diff active.1.2.1).elim
      | have eq := active.1.2.resolve_right diff
        subst z
        simp [live]

theorem liftHit {n x e} (same : e % 10 ≠ 7)
    (hit : contact d.event account d.date n 1 x e) :
    contact tr.event r tr.date n 1 x e := by
  obtain ⟨ev,ne,req,law,body,other,use⟩ := hit
  have eq : row n e = n := by simp [row,same]
  refine ⟨by simpa only [tr,eq] using ev,ne,req,law,body,other,?_⟩
  intro z mem
  have active : acts (true,row n e) z e := eq.symm ▸ (show acts (true,n) z e from use z mem)
  exact ⟨active,(partner (true,n) _ e (account.produces _ _ law z mem)).mp active.1⟩

theorem memory : Memory tr r AccidentalAffectTests.archive ink 1 5 := by
  refine ⟨by decide,?_,?_,fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id⟩
  · rintro _ ⟨_,rfl|rfl⟩
    · exact ⟨4,liftHit (by decide) (touch 1 (.inl rfl))⟩
    · exact ⟨5,liftHit (by decide) AccidentalAffectTests.paired⟩
  rintro _ ⟨_,rfl|rfl⟩ z ⟨_,_,req,law,body,other,_⟩ k
  all_goals
    change Rule _ _ at law
    cases law <;> simp [pair,AccidentalAffectTests.archive,ink,observer] at *

theorem okay (n x) : ¬ veto tr 1 excludes n x := by rintro ⟨_,_,bad⟩; exact bad

theorem cycle : coupled tr 1 AccidentalAffectTests.archive ink 5 2 := by
  intro all x k code active
  change x = k at code
  subst k
  obtain ⟨t,_,kept⟩ := active
  obtain ⟨_,hp,_⟩ := (AccidentalAffectTests.archive.retainedIff t x 5).mp kept
  obtain ⟨y,⟨_,cases⟩,rfl⟩ := hp
  rcases cases with rfl|rfl
  · exact all 2 rfl
  · exact ⟨5,⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem linkedCue : relay tr r AccidentalAffectTests.archive ink 5 8 3 := by
  refine ⟨3,rfl,?_⟩
  intro z ev key req rule body used
  have eq := five key
  subst z
  obtain ⟨k,eqK,via⟩ := connection (.inr ⟨rfl,rfl⟩)
  subst k
  exact via 5 ev key req rule body (fun p yes => (used p yes).1)

theorem needAt (b) : requiresBody r observer.subject (panel b) := need b

theorem uninterrupted (b u v) (hu : ¬ pattern u) (hv : ¬ pattern v)
    (same : b = true ∨ (¬ stranger u ∧ ¬ stranger v)) :
    fixed tr r (panel b) u v := by
  rintro _ (rfl : _ = (topic b).effect) req law z mem
  cases b
  · change Rule 7 _ at law
    cases law <;> try contradiction
    subst z
    obtain ⟨left,right⟩ := same.resolve_left Bool.false_ne_true
    unfold stranger at left right
    simp [r,tr,d,topic,row,left,right,f,live,acts]
  change Rule 6 _ at law
  cases law <;> simp [pair] at *
  rcases mem with rfl|rfl <;> simp [r,tr,d,topic,row,hu,hv,f,live,acts]

theorem controls : Controls tr r (panel true) 0 4 6 5 9 8 where
  off := (second true).off
  absent := (second true).absent
  alone := liftHit (by decide) (second true).alone
  now := liftHit (by decide) (second true).now
  untrained := trials _ _
  single := trials _ _
  compare := uninterrupted _ _ _ (off _ (by decide)) (off _ (by decide)) (.inl rfl)
  neutral := uninterrupted _ _ _ (off _ (by decide)) (off _ (by decide)) (.inl rfl)
  indirect := (second true).indirect

theorem exposure : Felt tr (atDay 0) r (panel true) ink excludes 1 1 (topic true) := by
  have hit := liftHit (by decide) AccidentalAffectTests.paired
  have mark : ∃ k, ink 3 5 k := ⟨3,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  have got : new (bodily (atDay 0) r (panel true)) (bodily (atDay 1) r (panel true)) 6 := by
    refine ⟨⟨rfl,(),member (needAt true) rfl ⟨rfl,.inl rfl⟩⟩,?_⟩
    rintro ⟨_,_,act⟩
    exact off 0 (by decide) (show live (true,0) 6 from occurs act).2
  exact ⟨⟨5,hit,(II.p17 tr h record hit (.inr rfl) mark (Nat.le_refl _) (okay 1 3)).mpr
    fun _ key => ⟨5,hit.1,key⟩⟩,got,
    ((III.p11 h (needAt true) (trials 0 true) (trials 1 true)
      (controlAt 0 1 true) (controlAt 1 0 true)).2.2.1 6 got).1⟩

theorem reaction : Responsive tr (atDay 0) r (panel true)
    AccidentalAffectTests.archive ink excludes 1 5 (topic true) := by
  refine ⟨okay _ _,needAt true,trials _ _,trials _ _,?_,_,controlAt 0 5 true,controlAt 5 0 true⟩
  refine ⟨3,rfl,5,liftHit (by decide) AccidentalAffectTests.paired,?_,?_⟩
  · exact ((controlAt 5 1 true) () 6 rfl ⟨rfl,.inl rfl⟩).choose_spec.1
  intro z ev key
  have eq := five key
  subst z
  refine ⟨?_,fun _ => ⟨⟨ev.2.2,.inr rfl⟩,ev.2.2⟩⟩
  intro a _ req rule _
  refine ⟨req,rule,fun u hit => ?_⟩
  by_cases same : u = 5
  · exact .inl same
  exact .inr ⟨same,hit⟩

/-- The load is charged to the very first bodily event of
contact with 9, with no need to activate the learned relay 5. -/
def cost : HinderingImage.Resource r 1 7 where
  limit _ := 1
  load z := if z = 8 then 1 else 0
  cost u := if u = 1 then 1 else 0
  joint := by
    intro w z u active use
    by_cases eq : z = 8
    · subst z
      have yes : w.2 = 5 ∨ w.2 = 6 := active.1.2
      have no : ¬ pattern (row w.2 7) := use.1.2.2
      rcases yes with a|a <;> simp [row,a,pattern,linked] at no
    simp [eq]
    split <;> decide

theorem painful : TrialsOfLoss tr r (panel false) 0 4 6 5 8 7 where
  question := rfl
  ready := ⟨rfl,off _ (by decide)⟩
  need := needAt false
  cost := ⟨cost,fun _ _ law => ⟨1,needAt false 7 rfl _ law,by change 1 < 1 + 1; decide⟩⟩
  before := trials _ _
  after := trials _ _
  prior := trials _ _
  alone := trials _ _
  same := uninterrupted _ _ _ (off _ (by decide)) (off _ (by decide)) (.inr (by simp [stranger]))
  learned := ⟨_,controlAt _ _ false,controlAt _ _ false⟩
  unlearned := ⟨_,controlAt _ _ false,controlAt _ _ false⟩

theorem read (z) (yes : z = 4 ∨ z = 8) : calibrated i reading ink 2 z := by
  intro k
  have seen : reading.notices (i.idea z) false := by
    rcases yes with rfl|rfl
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr rfl⟩
  exact ⟨fun mark => ⟨false,seen,mark.1,rfl⟩,
    fun ⟨_,_,key,_⟩ => ⟨key,.inl ⟨rfl,yes⟩⟩⟩

/-- The untrained contact costs 7 and 17, while leaving the
6/16 test unchanged. On the trained trial the loss remains and
the gain joins it. Strict credit defeats the joint attachment. -/
theorem simultaneous :
    Incidental tr r (panel true) ink excludes 0 4 6 1 5 9 8 (topic true) ∧
    Hurt tr r (panel false) 4 6 9 7 ∧ Hurt tr r (panel false) 0 5 9 7 ∧
    (obstructionCredit tr r (panel false) 4 6 7).hate 9 () ∧
    (obstructionCredit tr r (panel false) 0 5 7).hate 9 () ∧
    Joint tr r (panel true) (panel false) 0 5 6 7 9 (fun _ => True) ∧
    ¬ Joint tr r (panel true) (panel false) 0 5 6 7 9
      (fun v => input r (tr.date 5) v 6) := by
  have noticed : reading.notices (i.idea 8) false := .inl ⟨rfl,.inr rfl⟩
  have select : ∀ j, used i reading 2 4 j → j = false := by
    rintro _ ⟨_,_,_,eq⟩
    exact eq
  exact (p17 tr h record memory ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩ cycle
    reaction exposure controls (liftHit (by decide) (touch 1 (.inl rfl)))
    (read _ (.inl rfl)) (read _ (.inr rfl)) select noticed (okay _ _)
    linkedCue (show 5 ≠ 1 by decide) rfl painful).2.2

abbrev scene := episode tr r (panel true) (panel false) 0 5 6 7 (fun _ => True)

/-- Only the weight of the recovered thought varies. Equal
starting strengths leave the two present strengths undetermined. -/
def weight (k n p : Nat) := if n = 5 ∧ p = 16 then k else 2

theorem scaleTest (k : Nat) :
    weight k 1 16 = weight k 6 17 ∧
    weight k 6 17 = weight k 5 17 ∧
    (amount (fun _ => weight k 5 16) (scene.love 9) [()] =
     amount (fun _ => weight k 5 17) (scene.hate 9) [()] ↔ k = 2) := by
  have both := simultaneous.2.2.2.2.2.1
  have iff := balance tr (t := 1) (solo := 6) both (weight k) rfl rfl
  exact ⟨rfl,rfl,by simpa [weight,scene,i,ideas] using iff⟩

theorem unequal : scene.hate 9 () ∧ scene.love 9 () ∧
    amount (fun _ => weight 1 5 16) (scene.love 9) [()] ≠
    amount (fun _ => weight 1 5 17) (scene.hate 9) [()] :=
  ⟨simultaneous.2.2.2.2.2.1.1,simultaneous.2.2.2.2.2.1.2,mt (scaleTest 1).2.2.1 (by decide)⟩

end Ethica.Proofs.III.JointAttachmentTests
