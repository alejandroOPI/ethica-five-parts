import Ethica.Proofs.ApprovalEffort
import Ethica.Proofs.SelfAppraisal
import Ethica.Proofs.FellowFeelingTests
import Ethica.Proofs.PromotingActionTests

namespace Ethica.Proofs.III.ApprovalEffortTests

open I II PartII PartIII Affect Imagery ImaginedAffection PowerVariation
open FellowFeeling ApprovalEffort FavouredBelief
open ApprovalEffort.Audience (reacts)
open FellowFeelingTests (build marks openAll picture)
open FavouredBeliefTests (claim)

noncomputable section

section
open DispositionTests (frame ground ideas account inputs)
open ImageTrials (d hit reg eventIff)
open ImageTests (quiet clear)

private theorem safe (up : Bool) : separate d 0 (build up) (marks 5) 4 := by
  intro k _ z ev _
  have eq : z = 6 := (eventIff 0 z).mp ev
  subst z
  have bounds : marks 5 k = 4 ∨ marks 5 k = 5 := by cases k <;> simp [marks]
  refine ⟨by omega,?_⟩
  intro v req away path
  simp [frame,inputs] at req
  cases path with
  | self => omega
  | @via _ z _ step rest =>
    have zero : z = 0 := by simp [frame,inputs] at step; omega
    subst z
    have root : Substance frame 0 := by
      refine ⟨.inl rfl,?_⟩
      intro a on
      simp [frame,inputs] at on
      exact on
    have := involvesSelf _ root rest
    omega

/-- In the audience scene, act 2 affects person 1 and observer
3 sees the effect 4. Use act 2 as the object of the subsequent
trial of doing or avoiding it. Only the act numbers are shared. -/
def audience (up : Bool) : Audience Bool (2 : Nat) where
  Y := Nat
  Attribute := Nat
  State := Option DispositionTests.Trial
  Report := Option DispositionTests.Trial
  frame := frame
  ideas := ideas
  observer := ImageTrials.observer
  trials := d
  account := account
  ground := ground
  registered := reg
  spectator := 1
  performance := 2
  names y := if y = 2 then some 2 else none
  refers := rfl
  distinct := by decide
  feeling := 4
  impact := 6
  start := 0
  date := 0
  excludes := quiet
  other := by
    obtain ⟨_,ev,ne,req,law,own,_,acts⟩ := DispositionTests.incoming (ImageTrials.setting 0)
    refine ⟨ev,by decide,req,law,own,?_,acts⟩
    rw [show req = inputs 4 from law]
    exact .inl ⟨by decide,by decide,.inr rfl⟩
  hit := hit 4 (.inl rfl)
  partner := by
    intro req law _ _ _
    rw [show req = inputs 6 from law]
    exact .inr (.inl ⟨by decide,by decide,.inl rfl⟩)
  later := Nat.le_refl _
  clear := clear 0 4
  unopposed := clear 0 1
  cover := fun lt => (Nat.lt_irrefl _ lt).elim
  detect := fun lt => (Nat.lt_irrefl _ lt).elim
  bodies _ := build up
  pictured := build up
  mark := marks 5
  inhibit := openAll
  like := by
    have same : (build up).simulates (build up) := ⟨id,fun _ _ eq => eq,
      fun _ _ _ rule => ⟨_,_,rule,fun _ => id,fun _ => id⟩⟩
    exact ⟨same,same⟩
  safe := safe up
  neutral _ _ _ := id

end

theorem regard (up : Bool) : reacts up (audience up).depicted := by
  cases up
  · exact FellowFeelingTests.mistaken.2.2.2.2
  exact (FellowFeelingTests.imaged true).2.2.2.2.2.2.1

theorem only (up : Bool) : ApprovalEffort.isolated (audience up).own (audience up).signs
    (2 : Nat) := by
  intro b ne pos neg law
  exact (ne law.1).elim

/-- Read the two signs directly. This calibration does not
use the direction of the change in either disposition. -/
private theorem switches (up) :
    ((audience up).own.body.available (fun _ => False) (2 : Nat) ↔ up = false) ∧
    ((audience up).own.body.available (audience up).signs (2 : Nat) ↔ up = true) := by
  have shown : FellowFeelingTests.read 5 false := by
    have seen := (ImageTrials.eventIff 0 6).mpr rfl
    exact ⟨id,6,seen,ImageTrials.d.represented DispositionTests.ground ImageTrials.reg _ _ seen,
      .via (.inr (.inr (.inl ⟨by decide,by decide,.inr (.inr (.inl rfl))⟩))) (.self 4)⟩
  have absent : ¬ FellowFeelingTests.read 5 true := by
    intro hit
    have bad := clean (safe true) true ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inr rfl⟩ hit
    change Involves DispositionTests.frame 4 5 at bad
    cases bad with
    | @via _ v _ h tail =>
      simp [DispositionTests.frame,DispositionTests.inputs] at h
      cases tail with
      | self => omega
      | @via _ z _ req rest =>
        have zero : z = 0 := by simp [DispositionTests.frame,DispositionTests.inputs] at req; omega
        subst z
        have root : Substance DispositionTests.frame 0 := by
          refine ⟨.inl rfl,?_⟩
          intro a on
          simp [DispositionTests.frame,DispositionTests.inputs] at on
          exact on
        exact (by decide : (5 : Nat) ≠ 0) (involvesSelf _ root rest)
  change ((build up).body.available (fun _ => False) (2 : Nat) ↔ _) ∧
    ((build up).body.available (FellowFeelingTests.read 5) (2 : Nat) ↔ _)
  erw [(build up).realizes,(build up).realizes]
  cases up <;> simp [build,FellowFeelingTests.pos,shown,absent]
  · constructor
    · exact ⟨_,⟨rfl,rfl⟩,fun h => Bool.false_ne_true h.1,fun h => Bool.false_ne_true h.1⟩
    rintro _ _ _ rfl rfl _
    rfl
  exact ⟨_,_,⟨rfl,rfl,rfl⟩,fun h => Bool.false_ne_true h.2.symm,Bool.false_ne_true⟩

open HelpfulImageTests

/-- The account used to act on the imagined response has only
unary and binary nonempty rules. No renaming can supply the three
distinct contributors to an audience impact in this account. -/
theorem binary : ¬ threeInputs account := by
  rintro ⟨w,e,req,law,_,a,b,c,ha,hb,hc,ab,ac,bc⟩
  change Rule e req at law
  cases law <;> grind [pair]

/-- The movement in the audience scene is calibrated only to
the second contributor 14, leaving the other rule for 16 open. -/
private theorem calibrated (up : Bool) :
    tracks (audience up) (2 : Nat) (claim up) 14 := by
  obtain ⟨a,b⟩ := switches up
  unfold tracks
  rw [a,b]
  cases up <;> simp [claim,account,acts,d,stage,ideas,live,pattern]

theorem path : ApprovalEffort.ready d account 6 14 2 := by
  refine ⟨_,Rule.freshIdea,.inl rfl,.inr rfl,?_⟩
  rintro z mem ne
  rw [mem.resolve_right ne]
  exact ⟨rfl,.inl rfl⟩

theorem sole (up : Bool) : ¬ bypass d account 6 14 (if up then (claim up).base else (claim up).date) := by
  rintro ⟨req,law,_,miss,acts⟩
  change Rule 16 req at law
  cases law with
  | oldIdea =>
    have yes := (acts 13 (.inr rfl)).1
    cases up <;> contradiction
  | freshIdea => exact miss (.inr rfl)
  | general _ _ _ _ _ ne => exact ne rfl

theorem moved (up) : (claim up).feels :=
  (feelsIff (audience up) (claim up) (regard up) (only up) (calibrated up) (.inr rfl)
    (by cases up <;> exact path)).mpr (sole up)

/-- Replace the initial silence by the original encounter. The
observer still copies the pleasure. Contributor 14 switches on
as before. On the old trial 13 already supplies the same thought. -/
def alternate : Occasion d account panel 2 6 true :=
  { claim true with
    base := 1
    negative := by intro eq; contradiction
    positive := by
      intro _
      obtain ⟨small,common,_,_,minimal⟩ := (claim true).positive rfl
      refine ⟨small,common,?_,?_,minimal⟩
      · intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        intro v ne yes
        change v ≠ 14 at ne
        change account.exerts (d.date 2) v 16 at yes
        rcases yes.2 with rfl|rfl|⟨rfl,_⟩
        · exact ⟨rfl,.inl rfl⟩
        · exact False.elim (by have := yes.1; contradiction)
        · contradiction
      intro y gain
      obtain ⟨b,check,eq⟩ := gain.1.1
      subst y
      apply False.elim
      apply gain.2
      exact (correspondence ground need (power 1) _).mpr
        ⟨b,(actionIff _ _).mpr ⟨check,by rcases check with rfl|rfl <;> simp [live,stage]⟩,rfl⟩ }

theorem alternateRoute :
    reacts true (audience true).response ∧ tracks (audience true) (2 : Nat) alternate 14 ∧
    bypass d account 6 14 1 ∧ ¬ alternate.feels := by
  have matchUp : tracks (audience true) (2 : Nat) alternate 14 := by
    obtain ⟨a,b⟩ := switches true
    unfold tracks
    rw [a,b]
    simp [alternate,claim,account,acts,d,stage,ideas,live,pattern]
  have other : bypass d account 6 14 1 := by
    refine ⟨_,Rule.oldIdea,.inl rfl,by simp [pair],?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨rfl,.inl rfl⟩
    exact ⟨rfl,.inr (.inl rfl)⟩
  exact ⟨(audience true).copy (regard true),matchUp,other,fun felt =>
    (feelsIff (audience true) alternate (regard true) (only true) matchUp
      (.inr rfl) path).mp felt other⟩


open PromotingAction (Starts Begins meansIff)
open PromotingActionTests (plan)

/-- Working through the same operation for booking or cancellation
as in III.28. The spectator's response now supplies the motive. -/
theorem performance (up : Bool) :
    reacts up (audience up).response ∧ (claim up).feels ∧ (claim up).aim ∧
    Begins (claim up) plan :=
  III.p29 (audience up) (claim up) plan ground reg (regard up) (only up)
    (calibrated up) (.inr rfl) (by cases up <;> exact path) (sole up)
    (PromotingActionTests.ready up)

/-- The observer is moved and issues the very same signal.
But this booking controls another performance, 3. -/
def other : PromotingAction.Plan Nat :=
  { plan with rule := fun x req => x = 3 ∧ req = pair 8 9 }

theorem wrongPerformance (up : Bool) :
    reacts up (audience up).response ∧ (claim up).feels ∧ (claim up).aim ∧
    Starts (claim up) other 4 ∧ other.turns 3 up 4 ∧ ¬ Begins (claim up) other := by
  obtain ⟨echo,feel,effort,u,start,_⟩ := performance up
  have eq : u = 4 := start.1
  subst u
  refine ⟨echo,feel,effort,start,(other.turnsIff _ _ up).mpr ?_,?_⟩
  · refine ⟨⟨_,⟨rfl,rfl⟩,?_⟩,?_⟩
    · intro z member diff
      exact member.resolve_left diff
    rintro _ ⟨_,rfl⟩ _
    exact .inl rfl
  intro attempt
  obtain ⟨_,_,⟨_,law,_⟩,_⟩ := (meansIff _ _).mp attempt
  exact (by decide : (2 : Nat) ≠ 3) law.1

end
end Ethica.Proofs.III.ApprovalEffortTests

namespace Ethica.Proofs.III.ApprovalEffortTests.Mediated

open I II PartII PartIII Affect Imagery ImaginedAffection BodilyDispositions
open FellowFeeling HelpfulImageTests
open FellowFeelingTests (build openAll)
open ApprovalEffort.Audience (reacts)

noncomputable section

/-- Register the same encounter on the other body too. The events
of observer 1 and all the causal rules of the action trial stay fixed. -/
def shared : Trials o Nat :=
  { d with event := fun n x e => d.event n x e ∨ (n = 1 ∧ x = 2 ∧ e = 3) }

theorem registered : shared.Registered account 1 := by
  refine ⟨?_,?_,fun no => (no rfl).elim⟩
  · intro n
    constructor
    · exact fun _ e _ _ => HelpfulImageTests.dated e
    · rintro _ e (rfl : _ = 1) (ev|⟨_,bad,_⟩)
      · exact (laws n).active 1 e rfl ev
      · contradiction
    · intro x e _ _ z active v same
      have eq : shared.date n = v := same
      exact eq ▸ active
  obtain ⟨t,e,ev,seen⟩ := reg.felt
  exact ⟨t,e,.inl ev,seen⟩

theorem other : contact shared.event account shared.date 1 2 1 3 := by
  obtain ⟨_,ne,req,law,left,right,acts⟩ := hit
  exact ⟨.inr ⟨rfl,rfl,rfl⟩,Ne.symm ne,req,law,right,left,acts⟩

theorem impact : contact shared.event account shared.date 1 1 3 6 := by
  refine ⟨.inl ⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inl rfl⟩,
    by decide,_,Rule.old,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact ⟨rfl,.inl rfl⟩
  exact ⟨rfl,.inr (.inl rfl)⟩

/-- In the action frame all non-root, two-step encounters reaching
body 1 originate in a joint contact of 1 and 2. This is independent
of the rules, and does not require the spectator to act directly
on the viewer's impression. -/
theorem onlyContact {r : CausalAccount frame}
    {ev : Nat → Nat → Nat → Prop} {date : Nat → HelpfulImageTests.World}
    {j x y u e : Nat}
    (other : contact ev r date j x y u)
    (impact : contact ev r date j 1 u e)
    (apart : x ≠ 1) (viewer : x ≠ 0) (act : y ≠ 0) :
    x = 2 ∧ y = 1 ∧ (u = 3 ∨ u = 4) ∧ e = 6 := by
  obtain ⟨_,diff,req,law,xin,yin,_⟩ := other
  obtain ⟨_,ne,row,rule,own,sign,_⟩ := impact
  have a := r.produces _ _ law _ xin
  have b := r.produces _ _ law _ yin
  have c := r.produces _ _ rule _ own
  have d := r.produces _ _ rule _ sign
  simp only [frame,edge] at a b c d
  grind (splits := 50)

/-- Performance 2 of the booking cannot be the stimulus in such
a contact. Both the spectator and the performance are modes. -/
theorem noBooking {r : CausalAccount frame}
    {ev : Nat → Nat → Nat → Prop} {date : Nat → HelpfulImageTests.World}
    {j x u e : Nat} (apart : x ≠ 1) (viewer : x ≠ 0)
    (seen : contact ev r date j x 2 u) (received : contact ev r date j 1 u e) : False :=
  (by decide : (2 : Nat) ≠ 1) (onlyContact seen received apart viewer (by decide)).2.1

def mark (k : Bool) := if k then 7 else 3

private theorem limited {v y : Nat} (dep : Involves frame v y) :
    v ≤ 4 → y = v ∨ y ≤ 2 := by
  induction dep with
  | self => exact fun _ => .inl rfl
  | @via x z t step _ ih =>
    intro small
    have lower : z ≤ 2 := by simp [frame,edge] at step; omega
    have := ih (by omega)
    omega

private theorem events {z : Nat} (ev : shared.event 1 o.subject z) :
    z = 3 ∨ z = 5 ∨ z = 6 := by
  rcases ev with ⟨_,rfl|rfl|rfl|key,live⟩|⟨_,bad,_⟩
  · exact .inl rfl
  · simp [HelpfulImageTests.live,stage,pattern] at live
  · contradiction
  · exact .inr key
  · contradiction

private theorem safe (b) : separate shared 1 (build b) mark 3 := by
  intro k _ z ev ne
  have zs := (events ev).resolve_left ne
  have bounds : mark k = 7 ∨ mark k = 3 := by cases k <;> simp [mark]
  refine ⟨by omega,?_⟩
  intro v step away path
  simp [frame,edge] at step
  have := limited path (by omega)
  omega

abbrev picture := shown frame mark 3
abbrev hear := received shared 1 mark openAll

private theorem matchesSelf (b) : (build b).alike (build b) := by
  have idMap : (build b).simulates (build b) :=
    ⟨id,fun _ _ eq => eq,fun _ _ _ law => ⟨_,_,law,fun _ => id,fun _ => id⟩⟩
  exact ⟨idMap,idMap⟩

private theorem signs (k : Bool) : picture k ↔ k = false := by
  cases k
  · exact iff_of_true (.self _) rfl
  refine iff_of_false ?_ (by decide)
  intro signed
  have : 7 = 3 ∨ 7 ≤ 2 := limited (v := 3) (y := 7) signed (by decide)
  omega

private theorem reactsToSign (b) : reacts b ((build b).body.change picture) := by
  have yes : picture false := (signs false).mpr rfl
  have no : ¬ picture true := mt (signs true).mp (by decide)
  have rise : FellowFeelingTests.ready true picture := ⟨yes,no⟩
  have rest : ¬ FellowFeelingTests.ready true (fun _ => False) := fun h => h.1
  have drop : ¬ FellowFeelingTests.ready false picture := fun h => h yes
  have was : FellowFeelingTests.ready false (fun _ => False) := id
  cases b <;> simp [reacts,build,FellowFeelingTests.player,Disposition.change,
    rise,rest,drop,was,seeks,avoids] <;> decide

/-- Both directions of imitation. The person is imaged through 3
and their feeling through 6. The latter involves the person indirectly
but neither presents them by itself nor uses them as a rule input. -/
theorem throughFeeling (b : Bool) :
    presents shared 1 (signature ideas) excludes 1 3 1 2 ∧
    presents shared 1 (signature ideas) excludes 1 6 1 3 ∧
    Actual shared account 1 1 6 ∧ Involves frame 6 2 ∧
    ¬ presents shared 1 (signature ideas) excludes 1 6 1 2 ∧
    ¬ IdeaEvents.input account (shared.date 1) 2 6 ∧
    reacts b ((build b).body.change picture) ∧ reacts b ((build b).body.change hear) ∧
    reacts b ((build b).body.change (onCarrier frame mark openAll 6)) := by
  have face : shared.event 1 1 3 := .inl hit.1
  obtain ⟨person,image,z,act,inc,external,_,_,copy,alone,_⟩ :=
    III.p27 (n := 1) (mark := mark) (inhibit := openAll) (excludes := excludes)
      ground registered other impact (.inr ⟨rfl,face⟩) (Nat.le_refl _)
      (by rintro ⟨_,_,bad⟩; exact bad) (by rintro ⟨_,_,bad⟩; exact bad)
      (fun lt => (Nat.lt_irrefl _ lt).elim) (fun lt => (Nat.lt_irrefl _ lt).elim)
      (fun _ => build b) (build b) (matchesSelf b) (safe b) (fun _ _ _ => id)
  have eq : z = 6 := by
    have zs := events act.event
    have key := inc.1
    simp [frame,edge] at key
    omega
  subst z
  have absent : ¬ edge 2 6 := by simp [edge]
  have source := reactsToSign b
  refine ⟨person,image,act,external (.inl 2) (.self 2),?_,?_,source,?_⟩
  · intro single
    exact absent (((personIff ground registered other impact.1 (Nat.le_refl _)).mp single).1)
  · rintro ⟨req,rule,uses,_⟩
    exact absent (account.produces _ _ rule _ uses)
  cases b
  · exact ⟨copy.2.1.mpr source,alone.2.1.mpr source⟩
  exact ⟨copy.1.mpr source,alone.1.mpr source⟩

open SelfAppraisal
open SupportForImagesTests (display)

/-- The earlier movement 5 is remembered. The observer can add it to
the actual pair of contributors in an imagined explanation of 3. -/
def back (w : HelpfulImageTests.World) : HelpfulImageTests.World := (w.1,.base)
abbrev mine := owns account display back (shared.date 1) 5
def scene (v : Nat) := live (shared.date 1) v
def explanation (extra : Bool) : Story Nat Bool :=
  fun k req => k = false ∧ req = fun z => pair 1 2 z ∨ (extra = true ∧ z = 5)

private theorem fits (extra k) : predicts (explanation extra) scene k ↔ picture k := by
  rw [signs]
  refine ⟨fun ⟨_,law,_⟩ => law.1,fun off => ⟨_,⟨off,rfl⟩,?_⟩⟩
  rintro z ((rfl|rfl)|⟨_,rfl⟩)
  · rfl
  · rfl
  exact ⟨rfl,by decide⟩

/-- Actual contact and the received signs stay fixed. The observer
credits an earlier deed only under the extra imagined requirement.
The physical rule works without it, and no causal path starts there. -/
theorem appraisal (b extra : Bool) :
    mine ∧ presents shared 1 (signature ideas) excludes 1 3 1 2 ∧
    (∀ k, predicts (explanation extra) scene k ↔ picture k) ∧
    (credits (reacts b) mine ((build b).body.change hear) (build b)
      (predicts (explanation extra) (omitAct scene 5)) ↔ extra = true) ∧
    ¬ Path frame.cause 5 3 ∧ ¬ knowsLink account display back (shared.date 1) 5 3 := by
  have deed : shared.event 0 1 5 :=
    .inl ⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩
  have face : shared.event 1 1 3 := .inl hit.1
  obtain ⟨own,person,up,down,_⟩ := III.p30 (n := 1) (mark := mark)
    (inhibit := openAll) (excludes := excludes) ground registered deed
    (by decide : 0 < 1) other impact (.inr ⟨rfl,face⟩) (Nat.le_refl _)
    (by rintro ⟨_,_,bad⟩; exact bad) (by rintro ⟨_,_,bad⟩; exact bad)
    (fun lt => (Nat.lt_irrefl _ lt).elim) (fun lt => (Nat.lt_irrefl _ lt).elim)
    (fun _ => build b) (build b) (matchesSelf b) (safe b) (fun _ _ _ => id)
    display (HelpfulImageTests.dated 1) back rfl
    (fun v same => congrArg (fun w => display.atLevel 1 (back w)) ((display.same 1 _ _).mp same))
    (explanation true) scene (fun k _ => fits true k)
    (by rintro _ _ _ _ ⟨_,rfl⟩ _; exact .inr ⟨rfl,rfl⟩)
  refine ⟨own,person,fits extra,?_,?_⟩
  · cases extra
    · have keep : predicts (explanation false) (omitAct scene 5) = picture := by
        funext k
        apply propext
        rw [← fits false]
        constructor
        · rintro ⟨req,rule,all⟩
          exact ⟨req,rule,fun z mem => (all z mem).1⟩
        rintro ⟨_,⟨eq,rfl⟩,all⟩
        refine ⟨_,⟨eq,rfl⟩,fun z mem => ⟨all z mem,?_⟩⟩
        simp [pair] at mem
        omega
      rw [keep]
      exact iff_of_false (fun credit => credit.2.2 (reactsToSign b)) (by decide)
    refine iff_of_true ?_ rfl
    cases b
    · exact down.mpr (reactsToSign false)
    exact up.mpr (reactsToSign true)
  have absent : ¬ Path frame.cause 5 3 := by
    have off (v) : ¬ frame.cause 5 v := by simp [frame,edge]
    intro path
    cases path with
    | edge step | step step _ => exact off _ step
  exact ⟨absent,mt (linkIff (n := 1) registered impact own).mp absent⟩

end
end Ethica.Proofs.III.ApprovalEffortTests.Mediated
