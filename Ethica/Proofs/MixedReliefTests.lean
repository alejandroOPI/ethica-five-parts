import Ethica.Proofs.MixedRelief
import Ethica.Proofs.OpposedTransitionTests
import Ethica.Proofs.ApprovalEffortTests

namespace Ethica.Proofs.III.MixedReliefTests

open I II PartII PartIII Affect FellowFeeling ApprovalEffort MixedRelief
open ApprovalEffortTests (audience)

noncomputable section

/-- In one constitution a single movement requires both marks
absent. In the other either absence suffices. Both constitutions
respond to the complete injury by losing the movement. -/
def stop (both j k : Bool) := both = false ∨ j = k
def ready (both : Bool) (input : Bool → Prop) :=
  ∃ j, ∀ k, stop both j k → ¬ input k

open Classical in
def player (both : Bool) : Disposition Bool where
  State := Bool
  a := CapacityTests.scales
  state input := if ready both input then true else false
  fixed s t := by cases s <;> cases t <;> rfl

def gate (both : Bool) : Constitution Bool where
  body := player both
  rule e pos neg := e = (2 : Nat) ∧ pos = (fun _ => False) ∧ ∃ j, neg = stop both j
  realizes := by
    intro input e
    have on : (player both).available input e ↔ e = (2 : Nat) ∧ ready both input := by
      by_cases ok : ready both input
      · simp only [Disposition.available,player,ok,ite_true,and_true]
        exact Iff.rfl
      simp only [Disposition.available,player,iff_false_intro ok,and_false,iff_false]
      exact fun h => h.1 rfl
    rw [on]
    constructor
    · rintro ⟨rfl,j,pass⟩
      exact ⟨_,_,⟨rfl,rfl,j,rfl⟩,fun _ bad => bad.elim,pass⟩
    rintro ⟨_,_,⟨rfl,rfl,j,rfl⟩,_,pass⟩
    exact ⟨rfl,j,pass⟩

def mark (k : Bool) := if k then 2 else 4

section
open DispositionTests (frame inputs)

/-- The observer distinguishes the reaction 4 from its stimulus 2.
Both occur in the reaction's content. Neither is supplied by a
different prerequisite of the observer's impression 6. -/
theorem clean (b) : separate ImageTrials.d 0 (gate b) mark 4 := by
  intro k _ z ev _
  have eq : z = 6 := (ImageTrials.eventIff 0 z).mp ev
  subst z
  have bounds : mark k = 2 ∨ mark k = 4 := by cases k <;> simp [mark]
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

def report (b : Bool) : Audience Bool (2 : Nat) :=
  { audience false with
    bodies := fun _ => gate b
    pictured := gate b
    mark := mark
    neutral := fun _ _ _ => id
    safe := clean b
    like := by
      have same : (gate b).simulates (gate b) :=
        ⟨id,fun _ _ eq => eq,fun _ _ _ row => ⟨_,_,row,fun _ => id,fun _ => id⟩⟩
      exact ⟨same,same⟩ }

theorem observed (k) : shown frame mark 4 k := by
  cases k
  · exact .self _
  exact .via (.inr (.inl ⟨by decide,by decide,.inr rfl⟩)) (.self 2)

theorem sizes (b) : start (report b) = 1 ∧ finish (report b) = 0 := by
  have old : ready b (fun _ => False) := ⟨false,fun _ _ => id⟩
  have new : ¬ ready b (shown frame mark 4) :=
    fun ⟨j,fit⟩ => fit j (.inr rfl) (observed j)
  change CapacityTests.scales.events ((player b).state (fun _ => False)) = 1 ∧
    CapacityTests.scales.events ((player b).state (shown frame mark 4)) = 0
  simp only [player,old,ite_true,ite_eq_right new]
  exact ⟨rfl,rfl⟩

end

theorem law (b) : negative (report b).pictured := by
  rintro _ _ _ ⟨_,rfl,_⟩ _ bad
  exact bad

def screen (k : Bool) := k = true

theorem part (b : Bool) : stopped (report b) screen ↔ b = false := by
  have old : (gate b).body.available (fun _ => False) (2 : Nat) := by
    apply ((gate b).realizes _ _).mpr
    exact ⟨_,_,⟨rfl,rfl,false,rfl⟩,fun _ bad => bad.elim,fun _ _ => id⟩
  constructor
  · rintro ⟨a,was,every⟩
    obtain ⟨_,_,⟨rfl,_,_⟩,_⟩ := ((gate b).realizes _ _).mp was
    obtain ⟨k,hit,_,visible⟩ := every _ _ ⟨rfl,rfl,true,rfl⟩
    exact hit.resolve_right (fun eq => visible eq.symm)
  intro one
  refine ⟨(2 : Nat),old,?_⟩
  rintro _ _ ⟨_,_,j,rfl⟩
  exact ⟨false,.inl one,observed false,Bool.false_ne_true⟩

open Imagery Coactivation PowerVariation HelpfulImage
open HelpfulImageTests HinderingImageTests SupportForImagesTests
open RecallRelief RecallReliefTests SoughtRelief SoughtReliefTests
open SharedTransition OpposedTransition
open OpposedTransitionTests (supported present wideLoss reliefSign priorHatred controls survivor coupling)

def identify (z : Nat) := if z = 3 then 1 else if z = 1 then 2 else 3
abbrev powerAt := score (fun l => thinking (atTime (run true) l) account panel) 16 3 [1]

/-- Pair the two observers and their opponents. The very same
loss, from one available movement to none, underlies the freeing
of thought 16 and the possible independent imitative pain. -/
theorem both (b) :
    (feeling (run true) (day 2) account panel 3).hate 2 () ∧
    powerAt 1 < powerAt 0 ∧
    avoids (report b).depicted ∧
    balances (report b) powerAt [1] ∧
    (0 < (copied (report b) screen).pain ↔ b = false) := by
  obtain ⟨_,hate,_,_,gain,price⟩ :=
    III.p47 (d := run true) (n := 3) (before := day 2) (u := 4) (a := 6)
      (x := 2) (e := 3) (j := 1) (news := reliefSign)
      ground (registered true) need wideLoss present priorHatred
      (power 3) (power 2) controls survivor.2.2 (contrasts true).2.1 coupling supported
      (report b) identify (by
        change ∀ z : Nat, identify z = 1 → z = 3
        unfold identify
        grind) rfl rfl [1] screen
  have up : powerAt 1 < powerAt 0 := by
    rw [← (sizes b).1,← (sizes b).2]
    apply gain.mpr
    rw [(sizes b).1,(sizes b).2]
    exact ⟨1,.head _,by decide,by decide⟩
  obtain ⟨hurt,balance,_,stop,_⟩ := price (by rw [(sizes b).1,(sizes b).2]; exact up)
  exact ⟨hate,up,hurt,balance,(stop (law b)).trans (part b)⟩

theorem mixed :
    powerAt 1 < powerAt 0 ∧ 0 < (copied (report false) screen).pain :=
  ⟨(both false).2.1,(both false).2.2.2.2.mpr rfl⟩

/-- A tested mark still gets through. Its alternative rule
keeps the movement possible. Initial constraint and relief
occur but neither an ongoing deficit nor copied pain remains. -/
theorem unmixed :
    (feeling (run true) (day 2) account panel 3).hate 2 () ∧
    powerAt 1 < powerAt 0 ∧
    (report true).pictured.tests false ∧ available (report true) screen false ∧
    (copied (report true) screen).pain = 0 ∧
    powerAt 0 - powerAt (finish (report true)) = 0 := by
  obtain ⟨hate,up,_,_,test⟩ := both true
  exact ⟨hate,up,⟨(2 : Nat),_,_,⟨rfl,rfl,false,rfl⟩,.inr (.inr rfl)⟩,
    ⟨observed false,Bool.false_ne_true⟩,Nat.eq_zero_of_not_pos (mt test.mp (by decide : true ≠ false)),
    by rw [(sizes true).2,Nat.sub_self]⟩

theorem contrast (b) :
    0 < (copied (report b) (fun _ => False)).pain ∧
    (copied (report b) (fun _ => True)).pain = 0 :=
  ⟨openLoss _ _ (by rw [(sizes b).1,(sizes b).2]; decide) (fun _ _ _ => id),
    shut _ _ (fun _ _ _ => trivial)⟩

/-- Suppose the stimulus mark requires the same resource as
thought 16. Releasing that thought then imposes precisely
the partial inhibition of the preceding tests. -/
def competition (k : Bool) (z : Nat) := k = true ∧ z = 16

abbrev before := occupied competition OpposedTransitionTests.inhibited
abbrev after := occupied competition (OpposedTransitionTests.restored true)

theorem interference (b) :
    powerAt 1 < powerAt 0 ∧ before = (fun _ => False) ∧ after = screen ∧
    0 < (copied (report b) before).pain ∧
    (0 < (copied (report b) after).pain ↔ b = false) := by
  obtain ⟨_,_,_,_,c,yes,no,key,_⟩ := OpposedTransitionTests.full
  have change := c.active
  rw [yes,no,key] at change
  obtain ⟨left,right⟩ := switches change competition (fun _ _ hit => hit.2)
  have eq : after = screen := right.trans (by
    funext k
    exact propext (and_iff_left rfl))
  exact ⟨mixed.1,left,eq,by rw [show before = _ from left]; exact (contrast b).1,
    by rw [eq]; exact (both b).2.2.2.2⟩

end
end Ethica.Proofs.III.MixedReliefTests
