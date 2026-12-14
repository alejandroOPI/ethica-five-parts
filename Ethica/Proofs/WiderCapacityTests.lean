import Ethica.Proofs.WiderCapacity
import Ethica.Proofs.PossibilityTests
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.IV.WiderCapacityTests

open I II III II.BodilyDispositions II.ConsequentIdeas RationalSources WiderCapacity

section Response
open II.DispositionTests II.PossibilityTests

/-- The external condition is fixed. The larger family has two
different replies, two incoming affections and two bodily ideas. -/
theorem responses :
    both.receives account body 2 ∧
    moreWays (repertoire single.event body) (repertoire both.event body) ∧
    moreWays (single.bodily body) (both.bodily body) := by
  have increase := outwardGain single both ground (registered _ false) order
    (fun e => response e false) (fun j => law (trials j)) (by
      intro j k ne
      apply distinct (order j) (order k)
      intro eq
      apply ne
      apply Fin.ext
      simp only [order,decide_eq_decide] at eq
      omega) (oneOnly _ (fun _ => rfl))
  exact ⟨increase.1,increase.2,(Trials.moreIff single both ground
    (registered _ ()) (registered _ false)).mp increase.2⟩

/-- On histories in which the subject exists, 4 and 5 are
complements. Both directions of the numerical comparison can
therefore fail to give a difference in understanding. -/
def signal (y : Nat) (s : Trial) := frame.holds (date s) y

theorem redundant :
    moreWays (single.bodily body) (both.bodily body) ∧
    ¬ increase single both body signal ∧ ¬ increase both single body signal := by
  have one : single.bodily body 24 :=
    (single.imageIff ground (registered _ ()) 24).mpr ⟨4,⟨(),Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
  have includeOld := keepIdeas single both ground (registered _ ()) (registered _ false)
    (fun _ ⟨_,hit⟩ => ⟨false,hit⟩)
  refine ⟨responses.2.2,?_,fun ⟨_,q,yes,no⟩ => no (retained single both body signal includeOld q yes)⟩
  intro more
  obtain ⟨u,v,same,y,on,diff⟩ := (strictIff single both body signal includeOld (false,false)).mp more
  obtain ⟨a,⟨s,hit⟩,rfl⟩ := (both.imageIff ground (registered _ false) y).mp on
  have eq := (inputIff (trials s) _).mp hit
  subst a
  have first := same 24 one
  rcases u with ⟨u,b⟩
  rcases v with ⟨v,c⟩
  cases u <;> cases v <;> cases s <;>
    simp [signal,date,frame,live,state,internal,ideas,trials,output] at first diff <;> omega

end Response

open III.HelpfulImageTests III.StrengthOfDesireTests
open III.SupportForImagesTests (group other partner)
open II.CommonFeatures

theorem baseline (e : Nat) : repertoire (day 0).event 1 e ↔ e = 5 := by
  constructor
  · rintro ⟨_,_,rfl|rfl|rfl|rfl|rfl,on⟩ <;>
      simp_all [stage,pattern,live]
  rintro rfl
  exact ⟨(),rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩

theorem keep (e : Nat) (hit : repertoire (day 0).event 1 e) :
    repertoire (day 1).event 1 e := by
  obtain rfl := (baseline e).mp hit
  exact ⟨(),rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩

theorem many : (day 1).receives account 1 2 := by
  have other : contact d.event account d.date 1 1 3 6 := by
    refine ⟨⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inl rfl⟩,by decide,
      _,Rule.old,.inl rfl,.inr rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    exact ⟨rfl,.inr (.inl rfl)⟩
  refine ⟨fun j => if j.val = 0 then 3 else 6,?_,?_⟩
  · intro j
    dsimp only
    split
    · exact ⟨(),2,hit⟩
    exact ⟨(),3,other⟩
  intro j k eq
  apply Fin.ext
  dsimp only at eq
  split at eq <;> split at eq <;> omega

theorem control : WiderCapacity.separates (day 0) (day 1) account 1 := by
  rintro e ⟨_,_,received⟩ extra
  have on : frame.holds (d.date 1) e := (actual _ _ _ received).2.2
  have off : ¬ frame.holds (d.date 0) e := by
    obtain ⟨_,rfl|rfl|rfl|rfl|rfl,_⟩ := received.1
    all_goals first | exact (extra ((baseline _).mpr rfl)).elim | simp [d,stage,frame,live,pattern]
  refine ⟨d.date 1,d.date 0,?_,account.covers _ _ on,
    fun req rule yes => off (account.sufficient _ _ rule _ yes)⟩
  intro a old req valid
  obtain rfl := (baseline a).mp old
  change Rule 5 req at valid
  cases valid with
  | plain =>
    apply iff_of_true <;> rintro _ rfl <;> exact ⟨rfl,rfl,by decide⟩
  | general _ _ miss => exact (miss rfl).elim

def present (y : Nat) (w : World) := frame.holds w y

theorem growth :
    Fits (day 1).able 2 ∧ moreWays ((day 0).bodily 1) ((day 1).bodily 1) ∧
    increase (day 0) (day 1) 1 present ∧ ¬ increase (day 1) (day 0) 1 present := by
  apply p38 (day 0) (day 1) ground (power 0).1 (power 1).1 keep many _ control
  rintro ⟨family,on,inj⟩
  exact (by decide : (0 : Fin 2) ≠ 1) (inj (((baseline _).mp (on 0)).trans
    ((baseline _).mp (on 1)).symm))

/-- Does the body exercise 6 through the trace 4? At the joint
exercise the participants each supply their part in the same rule. -/
def trace (w : World) := Joint account 1 4 6 w

theorem traceIff (w : World) : trace w ↔ w.1 = true ∧ w.2 = Scene.recall := by
  constructor
  · rintro ⟨req,law,body,pattern,works⟩
    have h : acts w 4 6 := works _ pattern
    exact ⟨(works _ body).1,((h.2.resolve_left (by decide)).resolve_left (by decide)).2⟩
  rintro ⟨on,active⟩
  refine ⟨_,Rule.fresh,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact ⟨on,.inl rfl⟩
  exact ⟨.inl active,.inr (.inr ⟨rfl,active⟩)⟩

/-- Exercise 6 without the original encounter 3 distinguishes
the recollection. The old test 5 cannot make that distinction. -/
theorem explanation : From (stock (day 1) 1 present) trace ∧
    ¬ From (stock (day 0) 1 present) trace := by
  have inSix : (day 1).bodily 1 16 :=
    ((day 1).imageIff ground (power 1).1 _).mpr
      ⟨6,⟨(),rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inl rfl⟩,rfl⟩
  have inThree : (day 1).bodily 1 13 :=
    ((day 1).imageIff ground (power 1).1 _).mpr ⟨3,⟨(),hit.1⟩,rfl⟩
  constructor
  · apply factor.mpr
    refine ⟨fun packet => packet ⟨16,inSix⟩ ∧ ¬ packet ⟨13,inThree⟩,fun w => ?_⟩
    change (present 16 w ∧ ¬ present 13 w) = trace w
    rw [propext (traceIff w)]
    rcases w with ⟨b,s⟩
    cases s <;> simp [present,frame,live]
  intro old
  obtain ⟨decode,law⟩ := factor.mp old
  have eq : readings (stock (day 0) 1 present) (d.date 2) =
      readings (stock (day 0) 1 present) (d.date 3) := by
    funext j
    obtain ⟨a,was,eq⟩ := ((day 0).imageIff ground (power 0).1 _).mp j.property
    obtain rfl := (baseline a).mp was
    change present j.val _ = present j.val _
    rw [← eq]
    simp [present,frame,ideas,d,stage,live]
  have same := (law _).symm.trans ((congrArg decode eq).trans (law _))
  have bad := (traceIff _).mp (Eq.mp same ((traceIff _).mpr ⟨rfl,rfl⟩))
  cases bad.2

/-- The physical reading used in the new inference is itself
grounded in a registered encounter on the recall trial. -/
theorem rational : Reason (d.during 2) trace := by
  let feature := fun (w : World) (x : Nat) => account.exerts w x 6 ∧
    (x = 1 → account.exerts w 4 6) ∧ (x = 4 → account.exerts w 1 6)
  have same (w : World) (x : Nat) (inside : x = 1 ∨ x = 4) :
      feature w x ↔ trace w := by
    rw [traceIff]
    rcases w with ⟨b,s⟩
    rcases inside with rfl|rfl <;> cases s <;> simp [feature,account,acts,live,pattern]
  have common : Common frame (fun _ _ => False) (fun _ x => x = 1 ∨ x = 4) feature :=
    ⟨fun w x y _ hx _ hy => propext ((same _ _ hx).trans (same _ _ hy).symm),
      fun _ _ _ _ _ no => no.elim⟩
  let response : Response account 1 4 6 (fun _ _ => False) feature Prop :=
    ⟨1,4,.inl rfl,.inl rfl,And,fun _ => True,fun w yes => (eq_true
      (And.intro ((same w _ (.inl rfl)).mpr yes) ((same w _ (.inr rfl)).mpr yes))).symm⟩
  have meets : contact d.event account d.date 2 1 4 6 :=
    ⟨⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩,by decide,
      (traceIff _).mpr ⟨rfl,rfl⟩⟩
  have read := atObject d ground rfl rfl reg meets common
    (fun _ _ => ⟨.inl rfl,.inr rfl⟩) response (by
      intro a b eq
      change (a ∧ a) = (b ∧ b) at eq
      simpa using eq)
  have eq : (fun w => feature w 1) = trace := funext fun w => propext (same w 1 (.inl rfl))
  rw [← eq]
  let series : Trials (d.during 2) Nat := ⟨d.date,d.actual,d.fidelity,d.event⟩
  exact .internal (n := 2) (body := 1) (x := 4) (z := 6) (feature := feature)
    (r := account) series rfl ⟨read.subject,⟨read.encounter.hit,read.encounter.seen,
      read.encounter.source,read.encounter.included,read.encounter.image⟩,
      read.own,read.same,read.internal,read.external⟩

def key (k : Bool) := k = true

theorem data : ReasonEnd.Panel (d.during 2) scope history rule send id trace key where
  via := by
    rintro _ rfl
    exact ⟨14,⟨(partner (.inr rfl : group 14)).2.2,
      .edge (partner (.inl rfl : group 11)).2.2⟩,fun _ => rfl⟩
  rule := by
    rintro _ rfl
    have all (w) : GuidedLife.guides trace history rule 11 true w := by
      intro z l edge v eq
      have who : z = 14 := edge.2.1
      have whereKey : l = true := edge.2.2
      subst z l
      have read (u) : OriginOfAction.value history rule 14 true u = trace u := by
        rw [(OriginOfAction.readIff ground op u 14 true _).mp ⟨answer u 14,rfl,rfl⟩]
        change answer u 14 true = trace u
        simp [answer,group,traceIff]
      exact (read w).trans (eq.trans (read v).symm)
    exact (GuidedLife.uniformIff ground op (d.date 2)).mpr ⟨all _,fun w _ => all w⟩
  fromView _ _ := OwnLaws.sameCases (fun _ eq => eq)
  fromSelf _ _ := OwnLaws.sameCases (by
    intro v eq
    obtain ⟨ha,hb⟩ := (traceIff v).mp (Eq.mp eq ((traceIff _).mpr ⟨rfl,rfl⟩))
    exact Prod.ext ha.symm hb.symm)

def verdict (_ : Prop) (available : Bool → Prop) := available true
def comparison := CertainValue.appraisal history rule 11 14 verdict True (fun _ _ => False) false

theorem worth (w) : comparison w ↔ trace w := by
  have eq := (OriginOfAction.readIff ground op w 11 true _).mp ⟨answer w 11,rfl,rfl⟩
  change OriginOfAction.value history rule 11 true w = answer w 11 true at eq
  simp only [comparison,CertainValue.appraisal,verdict,eq]
  simp [ReasonEnd.without,rule,answer,
    other,group,traceIff]

/-- IV.27's own comparison is available only after expanding
the repertoire. The comparison tests withdrawal of input 14
from the return to 11, with the same end on both trials. -/
theorem valuation :
    From (stock (day 1) 1 present) comparison ∧ ¬ From (stock (day 0) 1 present) comparison := by
  have mono : ReasonEnd.monotone key verdict := fun _ _ _ more => more _ rfl
  refine ⟨CertainValue.derived ground op explanation.1 data mono (by intro bad; cases bad) 14 True,?_⟩
  rw [show comparison = trace from funext fun w => propext (worth w)]
  exact explanation.2

def book : EvidenceBook ideas World Unit where
  about w _ := if w.1 ∧ w.2 = Scene.recall then 6 else 5
  idea w _ := ideas.idea (if w.1 ∧ w.2 = Scene.recall then 6 else 5)

/-- Check the affirmative judgment in IV.27 with the rational
fact just obtained. The input is actually causal, understood
and contributes to a current exercise of the mind. -/
theorem credited :
    From (stock (day 1) 1 present) comparison ∧ ¬ From (stock (day 0) 1 present) comparison ∧
    (∀ (a : Form.Display (d.during 2)) n,
      a.knowsAgain (Certainty.right (d.during 2) trace comparison) n (d.date 2)) ∧
    SelfPreservation.effort scope history rule send 11 (d.date 2) true ∧
    frame.cause 14 11 ∧ OriginOfAction.clear (d.during 2) history rule 14 true := by
  let can := fun (_ : Unit → Prop) => True
  have fit : FullAccount.Fit book can (d.date 2) :=
    FullAccount.coded _ _ _ ((show CausalReading frame from fun _ _ edge => .edge edge).onTargets _)
      (fun _ => rfl)
  have read (v) (agree : book.agrees (d.date 2) v (fun _ => True)) :
      OriginOfAction.view (d.during 2) (d.date 2) = OriginOfAction.view (d.during 2) v := by
    have eq := agree () trivial
    change 6 = (if v.1 ∧ v.2 = Scene.recall then 6 else 5) at eq
    split at eq
    · rename_i yes
      exact Prod.ext yes.1.symm yes.2.symm
    contradiction
  have yes : trace (d.date 2) := (traceIff _).mpr ⟨rfl,rfl⟩
  have accepted : ¬ book.excluded can (fun w => comparison w = trace (d.date 2)) (d.date 2) := by
    rintro ⟨keys,use,deny⟩
    exact deny _ (FullAccount.consulted _ _ _ ground fit _ use) (propext (worth _))
  have derivation : From (fun _ : Unit => trace) trace := From.read (stock := fun _ : Unit => trace) ()
  have mono : ReasonEnd.monotone key verdict := fun _ _ _ larger => larger _ rfl
  obtain ⟨again,⟨_,rfl,_,_,_,work,cause,k,edge,known⟩,_⟩ :=
    IV.p27 (o := d.during 2) (q := scope) (z := 14) (e := True) (danger := fun _ _ => False) (adverse := false)
      ground op StrengthOfDesireTests.laws ⟨.inl rfl,rfl,.inl rfl⟩
      (fun _ => rational) derivation data mono (by intro bad; cases bad)
      fit (keys := fun _ => True) trivial read trace yes accepted
  have same : k = true := edge.2.2
  subst k
  exact ⟨valuation.1,valuation.2,again,work,cause,known⟩

end Ethica.Proofs.IV.WiderCapacityTests
