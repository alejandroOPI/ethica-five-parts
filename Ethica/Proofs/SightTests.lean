import Ethica.Proofs.Delivery
import Ethica.Proofs.GiftTests
import Ethica.Proofs.RestraintTests

namespace Ethica.Proofs.III.SightTests

open PartIII Affect ImitationTests EndeavourTests GiftTests StrivingTests RestraintTests

noncomputable section

open Classical in
def rise : Disposition Unit where
  State := Nat
  a := OutlookTests.expanding
  state input := if input () then 5 else 3
  fixed _ _ := rfl

def image : Rehearsal where
  toDisplay := { exhibit true true false with
    own := rise
    depicted := rise
    sameBody := fun _ => rfl }
  alike _ := ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  accurate := specific true true false
  openMarks _ _ := Bool.false_ne_true

theorem glad : 0 < image.observed.joy := by
  have yes : image.shown () := shown true true false ()
  change 0 < (rise.change image.shown).joy
  simp only [Disposition.change,rise,yes,ite_false,ite_true]
  exact (by decide : 0 < 9 - 7)

/-- The image of the giver can be recognized directly or known
only by a report that does not supply the original sign. -/
def reply (g : Gift Choice Bool Unit) (direct helps uncertain : Bool) :
    Requital g Nat Unit where
  image := image
  ascribed x := x = g.recipient
  signs := { Testimony.alone image (Ne.symm g.distinct) with
    now := g.now + 1
    direct _ := direct = true }
  later := Nat.lt_succ_self _
  benefit := by
    have yes : image.received () := by
      rw [(image.toDisplay.intact image.accurate).mpr image.openMarks]
      exact shown true true false ()
    refine ⟨5,?_,?_⟩
    · rw [Disposition.test]
      change 5 ≤ rise.number image.received
      simp only [Disposition.number,rise,yes,ite_true]
      exact Nat.le_refl _
    · rw [Disposition.test]
      change ¬ 5 ≤ rise.number (fun _ => False)
      simp only [Disposition.number,rise,ite_false]
      exact (by decide : ¬ (5 : Nat) ≤ 3)
  q := caseOf true helps uncertain
  subject := HEq.rfl
  giver := HEq.rfl
  external := by change (3 : Nat) ≠ 1; decide
  initial := by
    change 3 = rise.number (fun _ => False)
    simp only [Disposition.number,rise,ite_false]
    rfl
  final := by
    have yes : image.received () := by
      rw [(image.toDisplay.intact image.accurate).mpr image.openMarks]
      exact shown true true false ()
    change 5 = rise.number image.received
    simp only [Disposition.number,rise,yes,ite_true]
    rfl
  praises y u := y = g.recipient ∧ u = g.service

variable (g : Gift Choice Bool Unit) (direct helps uncertain : Bool)

theorem incoming : (reply g direct helps uncertain).welcome :=
  (withCausesIff _ _ _ true).mpr ⟨glad,rfl⟩

theorem free : (reply g direct helps uncertain).signs.unearned := by
  rintro _ _ ⟨_,_,no,_⟩
  exact no

theorem recognized : (reply g direct helps uncertain).warm ↔ direct = true := by
  let r := reply g direct helps uncertain
  constructor
  · intro warm
    obtain ⟨xs,_,b,_,win⟩ := ((withCausesIff _ _ _ true).mp warm).2
    apply Classical.byContradiction
    intro no
    have eq : r.signs.input (g.giver :: xs) = fun _ => False := by
      funext c
      apply propext
      refine ⟨?_,False.elim⟩
      rintro ⟨_,_,x,_,gave⟩
      rcases (r.signs.supplied x c).mp gave with h|⟨_,_,_,absurd,_⟩
      · exact no h.2.1
      · exact absurd
    rw [eq] at win
    cases b <;> exact Nat.lt_irrefl _ win
  · intro yes
    exact (r.reciprocity (incoming _ _ _ _) (fun _ _ => Or.inl yes) (free _ _ _ _)).1

theorem useful : (reply g direct helps uncertain).opportunity ↔ helps = true := by
  cases helps
  · refine ⟨fun h => ?_,fun h => (Bool.false_ne_true h).elim⟩
    have up := ((caseOf true false uncertain).effectIff true).mp h.2
      (caseOf true false uncertain).risk.here rfl
    change seeks ((body true).change (fun _ => false = true)) at up
    simp [Disposition.change,body,seeks] at up
  · exact ⟨fun _ => rfl,fun _ => ⟨way _ _ _,other _ _⟩⟩

theorem thanks :
    (reply gift direct helps uncertain).grateful ↔ direct = true ∧ helps = true := by
  rw [Requital.effort,recognized,useful,and_iff_right forLove.loves]

theorem loss : gift.scene.lostTest := by
  rw [Scene.lostTestIff]
  change 0 < 2
  decide

theorem silence :
    let r := reply gift true true false
    r.grateful ∧ r.q.holds ∧ ¬ r.arrives (fun _ => True) ∧
      ∃ u, r.q.act.begins true u := by
  intro r
  have effort := (thanks true true false).mpr ⟨rfl,rfl⟩
  have exactCase := r.silence effort (Or.inl rfl) damage (Or.inl rfl)
    (responses true id) laws (sensitive _ _ _) (sensitive _ _ _) (fun _ => True)
  have bigger : r.q.motiveSize true < r.q.cost := by change 2 < 3; decide
  exact ⟨effort,(defeated true).2.1,exactCase.mpr (Or.inl ⟨secure _ _,bigger⟩),
    (r.q.act.routeIff r.q.actBack true).mp (way _ _ _)⟩

/-- If the two possible ways to refrain each fail somewhere,
the attempt wins. A broken channel can still prevent arrival. -/
theorem interrupted :
    let r := reply gift true true true
    r.grateful ∧ r.arrives (fun _ => True) ∧ ¬ r.arrives (fun _ => False) := by
  intro r
  have effort := (thanks true true true).mpr ⟨rfl,rfl⟩
  have no := noCommonChoice true
  obtain ⟨u,starts⟩ := (r.q.act.routeIff r.q.actBack true).mp (way _ _ _)
  exact ⟨effort,⟨no.2.2.2.2.1,u,starts,trivial⟩,fun ⟨_,_,_,block⟩ => block⟩

def histories (w : Bool) := reply gift w true false

/-- The giver sees whether a return arrived. In case of silence
the giver guesses ingratitude. The two cases have the same signal. -/
def delivery : Notice histories Prop where
  signal w := (histories w).arrives (fun _ => True)
  verdict _ := False
  supported _ := ⟨false,rfl,propext ⟨False.elim,
    fun yes => Bool.false_ne_true ((thanks false true false).mp yes).1⟩⟩

def line (w : Bool) : Channel (histories w) Claim where
  openTo _ := True
  relief := Or.inl rfl
  damage := RestraintTests.damage
  restore := Or.inl rfl
  acts := responses true id
  production := I.Witness.production
  laws := StrivingTests.laws
  up := sensitive _ _ _
  down := sensitive _ _ _

theorem undetected :
    delivery.records line ∧ ¬ (∀ w, ¬ (histories w).arrives (line w).openTo → delivery.sees w) := by
  have exactReport : delivery.records line := fun _ _ eq => Iff.of_eq eq
  refine ⟨exactReport,?_⟩
  intro rule
  have safe := ((delivery.silenceIff line exactReport).mp rule true silence.1).1
  exact (by decide : ¬ 3 ≤ 2) (safe (secure _ _))

/-- In a second pair of cases the only proposed return can
benefit the giver exactly when the giver is recognized. The
risk has no uniformly safe escape and the channel is open. -/
def visible (w : Bool) := reply gift w w true

def clearLine (w : Bool) : Channel (visible w) Claim := { line w with }

theorem noDispatch : ¬ (visible false).arrives (clearLine false).openTo := by
  intro sent
  have aim : (visible false).q.aims true := sent.1.1
  have path := way true false true
  have helps := ((visible false).q.attempt true (prior _ _ _) (by simp) path).2.2.mp aim
  exact Bool.false_ne_true ((useful gift false false true).mp ⟨path,helps⟩)

def tracking : Notice visible Prop where
  signal w := (visible w).arrives (clearLine w).openTo
  verdict o := o
  supported w := by
    refine ⟨w,rfl,propext ?_⟩
    cases w
    · constructor
      · exact fun arrived => (noDispatch arrived).elim
      · intro yes
        exact (Bool.false_ne_true ((thanks _ _ _).mp yes).1).elim
    · exact ⟨fun _ => interrupted.1,fun _ => interrupted.2.1⟩

theorem informative :
    tracking.records clearLine ∧ ¬ tracking.signal false ∧ tracking.signal true ∧
    tracking.sees false ∧ tracking.hurt false .love := by
  have log : tracking.records clearLine := fun _ _ eq => Iff.of_eq eq
  have safe := (tracking.silenceIff _ log).mpr (by
    intro w yes
    have eq := ((thanks _ _ _).mp yes).1
    subst w
    have path := (visible true).q.act.routeIff (visible true).q.actBack true
    obtain ⟨u,start⟩ := path.mp (way _ _ _)
    exact ⟨fun danger => ((noCommonChoice true).2.2.1 danger.2).elim,u,start,trivial⟩)
  have missing : ¬ tracking.signal false := noDispatch
  have know := safe false missing
  have can : tracking.available false .love := by
    intro v _ warm
    exact (useful gift v v true).mpr ((recognized gift v v true).mp warm)
  have rule := (expectedReward gift .love praise forLove tracking false).2.2.2.1 know
  exact ⟨log,missing,interrupted.2.1,know,(rule.2.2.2 can (by simp)).mpr loss⟩

theorem mistaken :
    ¬ delivery.signal false ∧ delivery.signal false = delivery.signal true ∧
    II.Accurate delivery.judgment false ∧ ¬ II.Accurate delivery.judgment true ∧
    II.CanDoubt delivery.judgment false ∧ ¬ delivery.sees false ∧ ¬ delivery.sees true ∧
    ¬ delivery.hurt false .love ∧ ¬ delivery.hurt true .love := by
  have yes := silence.1
  have bad (w : Bool) : ¬ delivery.sees w :=
    fun h => (delivery.seesIff w).mp h true rfl yes
  have no : ¬ (histories false).grateful :=
    fun h => Bool.false_ne_true ((thanks _ _ _).mp h).1
  have remains (w : Bool) : ¬ delivery.hurt w .love :=
    fun h => ((expectedReward gift .love praise forLove delivery w).2.2.1.mp h).2 ⟨true,rfl,yes.2.1⟩
  exact ⟨silence.2.2.1,rfl,propext ⟨False.elim,no⟩,fun h => Eq.mpr h yes,
    ⟨_,⟨true,rfl,rfl⟩,fun eq => Eq.mp eq yes⟩,bad false,bad true,remains _,remains _⟩

/-- An independent report distinguishing the two receptions now
excludes just the hoped-for love. The act can still be praised. -/
theorem corrected :
    let clear := Notice.full histories
    delivery.robust false .love ∧ delivery.refines clear ∧
    clear.sees false ∧ clear.hurt false .love ∧ ¬ clear.hurt false .honor ∧
    ¬ clear.sees true ∧ ¬ clear.hurt true .love := by
  intro clear
  have robust : delivery.robust false .love := (delivery.loveIff false forLove loss).mpr
    (fun v _ _ => (useful gift v true false).mpr rfl)
  have more : delivery.refines clear := fun _ _ eq => congrArg delivery.signal eq
  have known : clear.sees false := by
    apply (clear.seesIff false).mpr
    intro v eq h
    exact Bool.false_ne_true (eq.trans ((thanks v _ _).mp h).1)
  have yes := silence.1
  have praiseStill : clear.survives false .honor :=
    ⟨false,rfl,gift.recipient,Ne.symm gift.distinct,rfl,rfl⟩
  exact ⟨robust,more,known,robust clear more false rfl known,
    fun h => ((expectedReward gift .honor praise forHonor clear false).2.2.1.mp h).2 praiseStill,
    fun h => (clear.certainty true h).1 yes,
    fun h => ((expectedReward gift .love praise forLove clear true).2.2.1.mp h).2 ⟨true,rfl,yes.2.1⟩⟩

/-- The person has a route to act and returns the affection, yet
the contemplated operation brings no benefit to the original giver. -/
theorem useless :
    let h := fun _ : Unit => reply gift true false false
    let clear := Notice.full h
    (h ()).warm ∧ (h ()).q.act.imagined true ∧ ¬ (h ()).q.alters true ∧
    clear.sees () ∧ ¬ clear.hurt () .love ∧ ¬ clear.robust () .love := by
  intro h clear
  have yes := (recognized gift true false false).mpr rfl
  have no : ¬ (h ()).opportunity :=
    fun act => Bool.false_ne_true ((useful _ _ _ _).mp act)
  have known : clear.sees () :=
    (clear.seesIff _).mpr fun _ _ effort => no (((h ()).effort.mp effort).2.2)
  have path : (h ()).q.act.imagined true := way _ _ _
  exact ⟨yes,path,fun help => no ⟨path,help⟩,known,
    fun pain => ((expectedReward gift .love praise forLove clear ()).2.2.1.mp pain).2 ⟨(),rfl,yes⟩,
    fun robust => no (((clear.loveIff () forLove loss).mp robust) () rfl yes)⟩

/-- Change only the giver's affection. The same service, forecast,
praise, warm response and return project remain available. -/
def vanity : Gift Choice Bool Unit := { gift with mine := visit false true }

theorem gloryAlone :
    let r := reply vanity true true false
    let clear := Notice.full (fun _ : Unit => r)
    vanity.motivated praise .honor ∧ ¬ vanity.mine.love vanity.now vanity.recipient ∧
    r.warm ∧ r.q.aims true ∧ r.intended ∧ ¬ r.grateful ∧ clear.sees () ∧ ¬ clear.unresponsive () ∧
    clear.available () .honor ∧ ¬ clear.personal () ∧ ¬ clear.hurt () .honor := by
  intro r clear
  have no : ¬ vanity.mine.love vanity.now vanity.recipient := by
    rintro ⟨_,_,credit,_⟩
    exact Bool.false_ne_true credit.1
  have none : ¬ r.grateful := fun h => no h.1
  have publicPraise : r.supports .honor :=
    ⟨vanity.recipient,Ne.symm vanity.distinct,rfl,rfl⟩
  have motive : vanity.motivated praise .honor := forHonor
  have intended := r.intendedIff.mpr ⟨incoming _ _ _ _,(recognized _ _ _ _).mpr rfl,
    (useful _ _ _ _).mpr rfl⟩
  have one := clear.oneSided () no
  exact ⟨motive,no,intended.2.1,intended.2.2,intended,none,
    one.1,one.2.mpr ⟨(),rfl,r.intendedIff.mp intended⟩,fun _ _ _ => (useful _ _ _ _).mpr rfl,
    fun link => no (link () rfl publicPraise).1,
    fun pain => ((expectedReward vanity .honor praise motive clear ()).2.2.1.mp pain).2
      ⟨(),rfl,publicPraise⟩⟩

/-- The same giver acts solely for praise in both cases. In one
the recipient sees the sign and praises the deed, in the other
neither happens. Initially the giver cannot distinguish them. -/
def sponsors (w : Bool) : Requital vanity Nat Unit := { reply vanity w true false with
  praises := fun y u => y = vanity.recipient ∧ u = vanity.service ∧ w = true }

def boxOffice : Notice sponsors Unit where
  signal _ := ()
  verdict _ := False
  supported _ := ⟨true,rfl,propext ⟨False.elim,fun h => gloryAlone.2.1 h.1⟩⟩

theorem intention :
    let clear := Notice.full sponsors
    boxOffice.fromRecipient false .honor ∧ ¬ boxOffice.robust false .honor ∧
    clear.unresponsive false ∧ clear.hurt false .honor ∧
    ¬ clear.unresponsive true ∧ clear.sees true ∧ ¬ clear.hurt true .honor := by
  intro clear
  have link : boxOffice.understood false := by
    rintro v _ ⟨_,_,_,_,yes⟩
    exact ⟨incoming vanity v true false,fun _ _ => Or.inl yes,free vanity v true false⟩
  have means : boxOffice.available false .honor :=
    fun v _ _ => (useful vanity v true false).mpr rfl
  have hope : (sponsors true).supports .honor :=
    ⟨vanity.recipient,Ne.symm vanity.distinct,rfl,rfl,rfl⟩
  have motive : vanity.motivated praise .honor := forHonor
  obtain ⟨response,strict⟩ := boxOffice.praiseIff false praise motive loss link means
  have absent : clear.unresponsive false := by
    intro v eq attempt
    change false = v at eq
    exact Bool.false_ne_true (eq.trans ((recognized vanity v true false).mp attempt.2.1))
  have present : (sponsors true).intended := gloryAlone.2.2.2.2.1
  exact ⟨response,fun robust => gloryAlone.2.1 (strict.mp robust ⟨true,rfl,hope⟩),
    absent,response clear (fun _ _ _ => rfl) false rfl absent,
    fun no => no true rfl present,(clear.oneSided true gloryAlone.2.1).1,
    fun hurt => ((expectedReward vanity .honor praise motive clear true).2.2.1.mp hurt).2
      ⟨true,rfl,hope⟩⟩

/-- Even perfect evidence of a reception without returned love
need not cost a capacity when a different project takes its place. -/
def compensated : Gift Choice Bool Unit := { gift with
  scene := replacement
  kept := replacement.sameActivity _
  external := by change (3 : Nat) ≠ 1; decide }

theorem substitute :
    let h := fun _ : Unit => reply compensated false true false
    let clear := Notice.full h
    compensated.FromLove ∧ clear.sees () ∧ clear.available () .love ∧
      ¬ clear.survives () .love ∧ ¬ compensated.scene.lostTest ∧
      ¬ clear.hurt () .love := by
  intro h clear
  have kind : compensated.FromLove := ⟨forLove.loves,forLove.ascribes,forLove.only⟩
  have cold : ¬ (h ()).warm := fun yes => Bool.false_ne_true ((recognized _ _ _ _).mp yes)
  have known : clear.sees () := (clear.seesIff ()).mpr fun _ _ yes => cold yes.2.1
  have able : clear.available () .love := fun _ _ _ => (useful _ _ _ _).mpr rfl
  have no : ¬ compensated.scene.lostTest := by
    rw [Scene.lostTestIff]
    change ¬ (2 : Nat) < 2
    decide
  have rule := expectedReward compensated .love praise kind clear ()
  exact ⟨kind,known,able,fun ⟨_,_,warm⟩ => cold warm,no,
    fun hurt => no (((rule.2.2.2.1 known).2.2.2 able (by simp)).mp hurt)⟩

end
end Ethica.Proofs.III.SightTests
