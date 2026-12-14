import Ethica.Proofs.Reversal
import Ethica.Proofs.GiftTests
import Ethica.Proofs.ReciprocityTests

namespace Ethica.Proofs.III.ReversalTests

open PartIII Affect CapacityTests EndeavourTests ImitationTests GiftTests

noncomputable section

/-- The three repertoires have zero, one and two modifications.
On this subject's scale their mental levels are zero, one and three. -/
def levels : Measures Choice := { three with
  mental n := n + (n-1)
  mindScale := by intros; omega }

abbrev low : Choice := (false,false)
abbrev mid : Choice := (false,true)
abbrev high : Choice := (true,false)

def ordinary : Appraisal Choice where
  toMeasures := levels
  neutral := mid
  effort x := x = mid ∨ levels.mind mid < levels.mind x
  baseline := Or.inl rfl
  prefers := by
    rintro x y (rfl|up) lt
    · exact Or.inr lt
    · exact Or.inr (Nat.lt_trans up lt)

def fall : Scene Choice := { news with
  a := ordinary
  option b := if b then low else mid
  different := by decide }

def rise : Scene Choice := { news with
  a := ordinary
  option b := if b then high else mid
  different := by decide }

open Classical in
def oneToTwo : Disposition Unit where
  State := Choice
  a := levels
  state input := if input () then high else mid
  fixed := by rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> rfl

def welcome : Rehearsal where
  toDisplay := { exhibit true true false with
    own := oneToTwo
    depicted := oneToTwo
    sameBody := by rintro ⟨_|_,_|_⟩ <;> rfl }
  alike _ := ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  accurate := specific true true false
  openMarks _ _ := Bool.false_ne_true

theorem countsWelcome :
    welcome.start = 1 ∧ welcome.finish = 2 ∧ welcome.observed.joy = 2 ∧ welcome.response.joy = 2 := by
  have yes : welcome.shown () := shown true true false ()
  have finish : welcome.finish = 2 := by
    change oneToTwo.number welcome.shown = 2
    simp only [Disposition.number,oneToTwo,yes,ite_true]
    rfl
  have start : welcome.start = 1 := by
    change oneToTwo.number (fun _ => False) = 1
    simp only [Disposition.number,oneToTwo,ite_false]
    rfl
  rw [welcome.amounts.1,welcome.amounts.2,start,finish]
  exact ⟨rfl,rfl,rfl,rfl⟩

def meansFor (kind : Bool) : Means good where
  serves _ u := u = if kind then (2 : Nat) else (3 : Nat)

theorem routeFor (kind : Bool) : (meansFor kind).imagined true := by
  apply ((meansFor kind).routeIff (back.onTargets _) true).mpr
  refine ⟨if kind then (2 : Nat) else (3 : Nat),rfl,back 1 _ (Or.inr ?_)⟩
  cases kind <;> simp

def project (b : Bool) : Project Choice b where
  setting := reactions
  means := meansFor b
  back := back.onTargets _
  route := routeFor b
  expects := effect b
  openTo _ _ := ⟨_,rfl⟩
  effect := by
    rintro _ _ _ h
    rw [show _ = _ from h]
    cases b <;> exact Nat.zero_lt_one

def test (d : Rehearsal) (me : HEq d.viewer.body fall.viewer.body)
    (other : HEq d.other fall.object) (cue : Bool) : Exchange Choice Choice where
  c := fall
  d := d
  sameSelf := me
  sameOther := other
  who x := x = (1 : Nat)
  r := Testimony.alone d (by decide : (1 : Nat) ≠ 3)
  clear _ _ := Or.inl trivial
  unearned := Testimony.unprompted _
  harm := project false
  help := project true
  tests := [1]
  retreat := Or.inl rfl
  threat := body false
  targeted := by
    intro u _ a h
    rw [changeAt false _ trivial]
    exact h
  notices := by
    unfold Outlook.distinguishes
    simp only [Disposition.number,body,ite_true,ite_false]
    change (1 < 0 → _) ∧ (0 < 1 → crosses [1] 0 1)
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim,fun _ =>
      ⟨1,by simp,Nat.zero_lt_one,Nat.le_refl _⟩⟩
  hostile := registers _
  receptive _ := gain
  sensitivity := 1
  active := Nat.zero_lt_one
  episode t x := (t = 0 ∧ (x = (2 : Nat) ∨ x = (4 : Nat))) ∨ (t = 1 ∧ x = (4 : Nat) ∧ cue = true)
  exclude _ _ := True
  now := 1

abbrev warm (cue : Bool) := test welcome HEq.rfl HEq.rfl cue
abbrev equal := test (sample true) HEq.rfl HEq.rfl false
abbrev cold := test (sample false) HEq.rfl HEq.rfl false

theorem prior : (fall.attitude low).hate fall.object () :=
  (fall.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).2.mpr (by change 0 < 2; decide)

theorem quiet (d : Rehearsal) (me other) : ¬ (test d me other false).reminder := by
  rintro ⟨x,tr,_⟩
  change II.Trace _ _ 1 x at tr
  cases tr with
  | contact h => exact h.elim (fun bad => Nat.one_ne_zero bad.1) (fun bad => Bool.false_ne_true bad.2.2)
  | retained _ no => exact no trivial

theorem friendly (cue : Bool) : (warm cue).incoming true := by
  apply (withCausesIff _ _ _ true).mpr
  exact ⟨by change 0 < welcome.observed.joy; rw [countsWelcome.2.2.1]; decide,rfl⟩

theorem wins (cue : Bool) : (warm cue).old.pain < (warm cue).d.response.joy := by
  change 1 < welcome.response.joy
  rw [countsWelcome.2.2.2]
  decide

theorem reciprocalPain :
    properPart cold.former ((cold.recorded True).hate cold.c.object) ∧
    ¬ (cold.recorded False).hate cold.c.object false ∧
    (cold.old.add cold.d.response).pain = 2 := by
  have reply : cold.incoming false := by
    apply (withCausesIff _ _ _ false).mpr
    exact ⟨by change 0 < (sample false).observed.pain; rw [sampleObserved]; exact Nat.zero_lt_one,rfl⟩
  exact ⟨((rehearsedReply cold prior).1 reply).1,(cold.intensified prior reply).2.2.2,
    by change 1 + (sample false).response.pain = 2; rw [sampleResponse]; rfl⟩

theorem draw :
    equal.prevailing true ∧ ¬ equal.erased ∧ ¬ equal.reminder := by
  have reply : equal.incoming true := by
    apply (withCausesIff _ _ _ true).mpr
    exact ⟨by change 0 < (sample true).observed.joy; rw [sampleObserved]; exact Nat.zero_lt_one,rfl⟩
  obtain ⟨_,_,_,_,loss,act⟩ := (scaledExchange equal prior).2 reply
  have same : equal.d.response.joy = equal.old.pain := by
    change (sample true).response.joy = 1
    rw [sampleResponse]; rfl
  exact ⟨act.mpr (Nat.le_of_eq same.symm),fun gone =>
    Nat.ne_of_lt (loss.mp gone).1 same.symm,quiet _ _ _⟩

theorem memory :
    (warm true).prevailing true ∧ (warm true).after.love fall.object true ∧
    (warm true).after.hate fall.object false ∧ (warm false).erased := by
  have h := (warm true).reminded prior (friendly true) (cue := (4 : Nat)) (t := 0)
    Nat.zero_lt_one ⟨Or.inl ⟨rfl,Or.inr rfl⟩,Or.inl ⟨rfl,Or.inl rfl⟩⟩
    (.contact (Or.inr ⟨rfl,rfl,rfl⟩))
  exact ⟨((warm true).contest prior (friendly true)).2.2.2.2.mpr (Nat.le_of_lt (wins true)),
    h.1,h.2,((warm false).contest prior (friendly false)).2.2.2.1.mpr ⟨wins false,quiet _ _ _⟩⟩

abbrev peace := warm false

theorem fit : peace.matching high := ⟨countsWelcome.1.symm,countsWelcome.2.1.symm,rfl⟩

def love (x : Nat) := fall.directedChange high (peace.names (· = x)) true

/-- Same victory, same endpoint, same total gain. Credit for the
relief may go to the other person or to one's own coping. -/
theorem credit :
    peace.erased ∧ peace.after.love fall.object true ∧
    peace.d.response.joy = 2 ∧ (fall.transition low high).joy = 3 ∧
    love 3 = 3 ∧ love 1 = 2 := by
  have h (x : Nat) := matchedLove peace prior (friendly false) (wins false) (quiet _ _ _) rfl high fit (· = x)
  have other := h 3
  have own := h 1
  exact ⟨other.1,other.2.1,countsWelcome.2.2.2,rfl,
    other.2.2.2.2.2.2.1.mpr rfl,
    (own.2.2.2.2.2.2.2.1 (by change (3 : Nat) ≠ 1; decide)).trans countsWelcome.2.2.2⟩

theorem changedEndpoint :
    peace.erased ∧ seeks (fall.transition low mid) ∧
    ¬ peace.d.response.joy < (fall.transition low mid).joy := by
  have h := matchedLove peace prior (friendly false) (wins false) (quiet _ _ _) rfl high fit (· = (3 : Nat))
  exact ⟨h.1,Nat.zero_lt_one,fun more => (by decide : ¬ 3 - 1 < 1)
    ((h.2.2.2.2.2.2.2.2 mid).mp more)⟩

def preserve : Means rise where
  serves _ u := u = (2 : Nat)

theorem resentment :
    preserve.tries true ∧ (rise.transition mid low).pain = 1 ∧
    (rise.transition high low).pain = 3 ∧
    (rise.transition mid low).pain < rise.directedChange low (fun _ x => x = (3 : Nat)) false ∧
    ¬ (rise.transition mid low).pain < rise.directedChange low (fun b x => b = true ∧ x = (3 : Nat)) false := by
  have old := (rise.attitudeIff high (by change (3 : Nat) ≠ 1; decide)).1.mpr
    (by change 2 < 4; decide)
  have new := (rise.attitudeIff low (by change (3 : Nat) ≠ 1; decide)).2.mpr
    (by change 0 < 2; decide)
  have route : preserve.imagined true := by
    apply (preserve.routeIff (back.onTargets _) true).mpr
    exact ⟨(2 : Nat),rfl,back 1 2 (Or.inr (by decide))⟩
  have test := endpointLoss rise old preserve (back.onTargets _) route low new
  have both := test (fun _ x => x = (3 : Nat)) rfl
  have once := test (fun b x => b = true ∧ x = (3 : Nat)) ⟨rfl,rfl⟩
  exact ⟨both.2.1,rfl,rfl,both.2.2.2.2.2.1.mpr rfl,fun more =>
    Bool.false_ne_true (once.2.2.2.2.2.1.mp more).1⟩

end
end Ethica.Proofs.III.ReversalTests

namespace Ethica.Proofs.IV.OppositionTests

open PartIII Affect III.ReversalTests

theorem kindness :
    let p := plan true 2 0
    generous (negative 1) 2 (positive 2) ∧ p.aims ∧ (∀ level, p.protects level) ∧
    (warm false).erased ∧ ¬ (warm true).erased ∧ love 1 = 2 := by
  intro p
  have chosen := (selection (negative 1) (positive 2) 2).mpr rfl
  obtain ⟨_,intent,_,_,protect,result⟩ :=
    (helpfulChoice (negative 1) Nat.zero_lt_one (by decide : 0 < 2) p).2.1 _ chosen
  have image : welcome.response = positive 2 := by
    have gain : 0 < welcome.response.joy := by rw [countsWelcome.2.2.2]; decide
    have no : welcome.response.pain = 0 := Nat.eq_zero_of_not_pos fun pain =>
      Nat.lt_asymm ((welcome.own.direction welcome.received).2.2.1.mp gain)
        ((welcome.own.direction welcome.received).2.2.2.mp pain)
    exact Affect.mk.injEq .. |>.mpr ⟨countsWelcome.2.2.2,no⟩
  have h := result peace rfl prior (friendly false) image
  have gone := h.1.mpr ⟨by decide,quiet _ _ _⟩
  exact ⟨chosen,intent,protect,gone,fun cleared => cleared ⟨false,III.ReversalTests.memory.2.2.1⟩,credit.2.2.2.2.2⟩

end Ethica.Proofs.IV.OppositionTests
