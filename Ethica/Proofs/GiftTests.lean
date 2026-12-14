import Ethica.Proofs.Gratitude
import Ethica.Proofs.ConflictTests

namespace Ethica.Proofs.III.GiftTests

open I I.Witness V PartIII Affect CapacityTests EndeavourTests ImitationTests

noncomputable section

theorem twoItems {x y : Nat} (diff : x ≠ y) :
    Capacity (fun u => u = x ∨ u = y) 2 := by
  refine ⟨⟨fun i => if i.val = 0 then x else y,?_,?_⟩,?_⟩
  · intro i
    dsimp only
    split <;> simp
  · intro i j eq
    dsimp only at eq
    by_cases a : i.val = 0 <;> by_cases b : j.val = 0 <;> simp [a,b,diff,Ne.symm diff] at eq <;> omega
  · rintro k ⟨f,h,inj⟩
    by_cases big : 2 < k
    · let a : Fin k := ⟨0,by omega⟩
      let b : Fin k := ⟨1,by omega⟩
      let c : Fin k := ⟨2,big⟩
      have ab : f a ≠ f b := fun eq => Nat.zero_ne_one (congrArg Fin.val (inj eq))
      have ac : f a ≠ f c := fun eq => (by decide : 0 ≠ 2) (congrArg Fin.val (inj eq))
      have bc : f b ≠ f c := fun eq => (by decide : 1 ≠ 2) (congrArg Fin.val (inj eq))
      have := h a
      have := h b
      have := h c
      omega
    · omega

def double : II.Mind presentation := { observer with
  event := fun x e => (x = 1 ∧ (e = 2 ∨ e = 3)) ∨ (x ≠ 1 ∧ e = 1)
  sees := fun y => y = 9 ∨ y = 12
  localize := by
    rintro e (⟨_,rfl|rfl⟩|⟨bad,_⟩) _
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (bad rfl).elim
  occurrence := fun _ _ _ => Or.inr rfl
  discriminate := fun _ ne => ⟨1,Or.inr ⟨ne,rfl⟩,by change ¬ (6 = 9 ∨ 6 = 12); decide⟩ }

def three : Measures Choice := { counts with
  observer := fun x => if x.1 then double else scales.observer x.2
  reports := by
    rintro ⟨_|_,b⟩
    · exact scales.reports b
    · change ReportsOnly double
      rintro y (rfl|rfl)
      · exact ⟨Or.inl ⟨rfl,Or.inl rfl⟩,rfl⟩
      · exact ⟨Or.inl ⟨rfl,Or.inr rfl⟩,rfl⟩
  events := fun x => if x.1 then 2 else scales.events x.2
  thoughts := fun x => if x.1 then 2 else scales.thoughts x.2
  countBody := by
    rintro ⟨_|_,b⟩
    · exact scales.countBody b
    · change Capacity (fun e : Nat => (1 = 1 ∧ (e = 2 ∨ e = 3)) ∨ (1 ≠ 1 ∧ e = 1)) 2
      simpa using (twoItems (by decide : 2 ≠ 3))
  countMind := by
    rintro ⟨_|_,b⟩
    · exact scales.countMind b
    · exact twoItems (by decide : 9 ≠ 12) }

def news : Scene Choice := { good with
  a := {
    toMeasures := three
    neutral := (false,true)
    effort := fun _ => True
    prefers := fun _ _ _ _ => trivial
    baseline := trivial }
  sameBody := by rintro ⟨_|_,_|_⟩ <;> rfl }

theorem newsGain : news.gain := by change 2 < 4; decide

theorem fromOneState :
    news.affirms ∧ seeks (news.transition news.a.neutral (news.option true)) ∧
    avoids (news.transition news.a.neutral (news.option false)) ∧
    ¬ seeks (news.reaction true) := by
  have result := lovedOption news _ ((news.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).1.mpr newsGain)
    (news.sameActivity _)
  have contrast := (result.2.2.1 news.a.neutral).mpr
    ⟨by change 0 < 2; decide,newsGain⟩
  exact ⟨result.1,contrast.1,contrast.2,fun yes =>
    Nat.lt_irrefl _ ((news.transitionIff _ _).1.mp yes)⟩

def replacement : Scene Choice := { good with
  option := fun b => (true,!b)
  different := by decide }

theorem madeUp :
    replacement.gain ∧ replacement.affirms ∧
    ¬ replacement.seen false (replacement.time+1) ∧
    ¬ avoids (replacement.reaction false) ∧ ¬ replacement.noReplacement := by
  have result := lovedOption replacement _ ((replacement.attitudeIff (replacement.option true)
    (by change (3 : Nat) ≠ 1; decide)).1.mpr gain) (replacement.sameActivity _)
  have no : ¬ avoids (replacement.reaction false) :=
    fun pain => Nat.lt_irrefl 2 (((result.2.2.2.1 false).mp pain).2)
  exact ⟨gain,result.1,fun yes => Bool.false_ne_true ((replacement.appearances _).2.mp yes),
    no,fun localOnly => no ((result.2.2.2.2 localOnly false).2.mpr rfl)⟩

theorem relieved : bad.denies ∧ seeks (bad.reaction false) := by
  have result := hatedOption bad _ ((bad.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).2.mpr loss)
    (bad.sameActivity _) (Or.inl rfl)
  exact ⟨result.1,(result.2.2 false).mpr result.1.2.2⟩

open Classical in
def twoMoves : Disposition Unit where
  State := Choice
  a := three
  state input := (if input () then true else false,false)
  fixed := by rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> rfl

def strongerImage : Rehearsal where
  toDisplay := { exhibit true true false with
    own := twoMoves
    depicted := twoMoves
    sameBody := by rintro ⟨_|_,_|_⟩ <;> rfl }
  alike _ := ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  accurate := specific true true false
  openMarks _ _ := Bool.false_ne_true

theorem twice : strongerImage.observed.joy = 2 := by
  have yes : strongerImage.shown () := shown true true false ()
  change (twoMoves.change strongerImage.shown).joy = 2
  simp only [Disposition.change,twoMoves,yes,ite_true,ite_false]
  rfl

def gift : Gift Choice Bool Unit where
  scene := good
  external := by change (3 : Nat) ≠ 1; decide
  initial := good.option true
  kept := good.sameActivity _
  giver := true
  recipient := false
  distinct := Ne.symm Bool.false_ne_true
  now := 0
  mine := visit false false
  predicted := visit true true
  image := sample true
  service := (2 : Nat)
  performed := back 1 2 (Or.inr (by decide))
  analyzed := back.onTargets _
  sees := rfl
  felt := sampleObserved true
  pleasure := by rw [sampleObserved]; exact Nat.zero_lt_one
  source := true
  identifies _ _ h := h.1
  base := by
    change 0 = (body true).number (fun _ => False)
    simp only [Disposition.number,body,ite_false]
    rfl
  present := by
    have yes : (sample true).received () :=
      ((sample true).toDisplay.intact (sample true).accurate).mpr (sample true).openMarks |>.symm ▸
        (shown true true false ())
    change 1 = (body true).number (sample true).received
    simp only [Disposition.number,body,yes,ite_true]
    rfl

theorem forLove : gift.FromLove where
  loves := ⟨positive 1,Or.inl ⟨rfl,rfl⟩,⟨rfl,rfl⟩,Nat.zero_lt_one⟩
  ascribes := ⟨true,rfl,sampleObserved true⟩
  only _ h := h.1

theorem raisesEsteem :
    gift.aims ∧ seeks gift.esteem ∧ gift.esteem.joy < strongerImage.response.joy := by
  obtain ⟨aim,_,glad,more⟩ := forecastReturn gift forLove
  have increase : gift.image.observed.joy < strongerImage.observed.joy := by
    change (sample true).observed.joy < _
    rw [sampleObserved,twice]
    exact Nat.lt_succ_self _
  have base : gift.image.start = strongerImage.start := by
    change (body true).number (fun _ => False) = twoMoves.number (fun _ => False)
    simp only [Disposition.number,body,twoMoves,ite_false]
    rfl
  exact ⟨aim,glad,(more strongerImage ⟨base,rfl,rfl⟩).mp increase⟩

/-- The represented person's unit changes, while the viewer's
unit and both bodily repertoires stay fixed. -/
def rescaled : Rehearsal where
  toDisplay := { exhibit true true false with depicted := louder }
  alike := matchesBody true
  accurate := specific true true false
  openMarks _ _ := Bool.false_ne_true

theorem movingScale :
    gift.image.observed.joy < rescaled.observed.joy ∧
    gift.esteem.joy = rescaled.response.joy ∧ ¬ gift.image.comparable rescaled := by
  have high : rescaled.observed.joy = 2 := by
    have yes : rescaled.shown () := shown true true false ()
    change (louder.change rescaled.shown).joy = 2
    simp only [Disposition.change,louder,body,yes,ite_true,ite_false]
    rfl
  have more : gift.image.observed.joy < rescaled.observed.joy := by
    change (sample true).observed.joy < _
    rw [sampleObserved,high]
    exact Nat.lt_succ_self _
  exact ⟨more,rfl,fun ok => Nat.lt_irrefl 1 (by
    have h := (gift.image.stronger rescaled ok gift.pleasure).mp more
    change (sample true).response.joy < (sample true).response.joy at h
    rw [sampleResponse] at h
    exact h)⟩

/-- Another service to the very same loved person. In the forecast
they enjoy it but credit themselves, as with an anonymous gift. -/
def anonymous : Gift Choice Bool Unit := { gift with
  service := (3 : Nat)
  performed := back 1 3 (Or.inr (by decide))
  analyzed := back.onTargets _
  predicted := visit true false
  source := false
  sees := rfl
  felt := sampleObserved true
  identifies := fun _ _ h => h.1 }

theorem twoServices :
    gift.giver = anonymous.giver ∧ gift.recipient = anonymous.recipient ∧
    gift.service ≠ anonymous.service ∧
    gift.aims ∧ anonymous.mine.love anonymous.now anonymous.recipient ∧
    anonymous.means.tries true ∧ seeks anonymous.image.observed ∧
    ¬ anonymous.accepted ∧ ¬ anonymous.aims := by
  have love := (forecastReturn gift forLove).1
  have no : ¬ anonymous.accepted := fun yes => Bool.false_ne_true (anonymous.ownership yes)
  refine ⟨rfl,rfl,by change (2 : Nat) ≠ 3; decide,love,forLove.loves,
    ⟨love.1,anonymous.service,⟨rfl,rfl⟩,anonymous.performed⟩,anonymous.pleasure,no,?_⟩
  rintro ⟨_,_,_,⟨w,expected⟩,all⟩
  exact no (all w expected)

theorem background : gift.scene.noReplacement :=
  ⟨id,fun _ h => h,fun _ _ _ _ h => h⟩

def limitedChoice : RivalEfforts Choice :=
  ⟨reactions,limited,toolsFor true,back.onTargets _,back.onTargets _,uncertainLoss,
    fun _ h => (Bool.false_ne_true h.1.symm).elim,conflict.distinct⟩

def answer (names publicPraise can : Bool) (danger : Nat) : Receipt gift Choice where
  reaction := visit true names
  later := 1
  afterGift := Nat.zero_lt_one
  sees := rfl
  benefit := positive 1
  pleases := Nat.zero_lt_one
  felt := rfl
  praise u := u = gift.service ∧ publicPraise = true
  choices := if can then conflict else limitedChoice
  care := 1
  risk := danger
  cares _ := Nat.zero_lt_one
  responds _ _ := by cases can <;> exact gain
  expects _ a := a = positive 1
  possible _ _ := ⟨_,rfl⟩
  prospect _ _ _ h := h
  refrain _ := by cases can <;> exact credible

def certain (r : Receipt gift Choice) : Reception gift Choice Unit :=
  ⟨fun _ => True,⟨(),trivial⟩,fun _ => r⟩

def praise (u : gift.scene.a.Entity) := u = gift.service

theorem forHonor : gift.motivated praise .honor :=
  ⟨rfl,rfl,sampleObserved true⟩

def hurts (r : Reception gift Choice Unit) (why : Purpose) :=
  avoids (gift.scene.reaction (r.retains why))

theorem disappointed :
    let r := certain (answer false false true 0)
    r.ungrateful ∧ r.opportunity ∧ hurts r .love ∧ hurts r .honor := by
  intro r
  have lacks : ∀ w, ¬ (r.account w).credited :=
    fun _ h => Bool.false_ne_true h.1.symm
  have able : r.opportunity := fun _ _ _ => available false true
  have no := (r.absentCredit able).mpr (fun w _ => lacks w)
  exact ⟨no,able,(loveLoss gift forLove r background able).mpr no,
    (honorLoss gift praise forHonor r background able no).mpr
      (fun _ _ h => (Bool.false_ne_true h.2).elim)⟩

/-- The recipient acknowledges the benefit but lacks the means of
making a return. Even absence of an attempt leaves the original
source of joy present to the giver. -/
theorem unable :
    let r := certain (answer true false false 0)
    r.ungrateful ∧ ¬ r.opportunity ∧ ¬ hurts r .love := by
  intro r
  have credit : ∀ w, (r.account w).credited := fun _ => ⟨rfl,rfl⟩
  have cannot (w) : ¬ (r.account w).able := by
    rintro ⟨_,h,_⟩
    exact Bool.false_ne_true h.1.symm
  have precise := (recognitionLoss gift .love praise forLove r background).2.2.1
  exact ⟨fun w _ yes => cannot w ((r.account w).responseIff.2.1.mp yes).2,
    fun means => cannot () (means () trivial (credit ())),
    fun loss => precise.mp loss () trivial (credit ())⟩

theorem afraid :
    let r := certain (answer true false true 2)
    (r.account ()).grateful ∧ r.restrained ∧ ¬ hurts r .love := by
  intro r
  have credit : (r.account ()).credited := ⟨rfl,rfl⟩
  have unsafeCost (w) : ¬ (r.account w).safe := by change ¬ 2 ≤ 1 * 1; decide
  have none : r.restrained :=
    fun w _ h => unsafeCost w ((r.account w).responseIff.2.2.mp h).2
  have exactCase := (recognitionLoss gift .love praise forLove r background).2.2.2.2.2 none
  exact ⟨(r.account ()).responseIff.2.1.mpr ⟨credit,available false true⟩,none,
    exactCase.mpr ⟨(),trivial,credit,Or.inr (Or.inr (unsafeCost ()))⟩⟩

/-- The very same report defeats hope of affection but confirms
public praise of the deed. -/
theorem audience :
    let r := certain (answer false true true 0)
    r.ungrateful ∧ r.opportunity ∧ ¬ r.depends .honor ∧
      hurts r .love ∧ ¬ hurts r .honor := by
  intro r
  have lacks : ∀ w, ¬ (r.account w).credited :=
    fun _ h => Bool.false_ne_true h.1.symm
  have able : r.opportunity := fun _ _ _ => available false true
  have no := (r.absentCredit able).mpr (fun w _ => lacks w)
  have shown : r.supports .honor () := ⟨rfl,rfl⟩
  have love := recognitionLoss gift .love praise forLove r background
  have honor := recognitionLoss gift .honor praise forHonor r background
  exact ⟨no,able,fun only => lacks () (only () trivial shown),
    love.2.2.2.1 no r.affection able,fun loss => honor.2.2.1.mp loss () trivial shown⟩

/-- The report fails to distinguish an uncredited benefit from
one silently acknowledged by a recipient afraid to act. -/
def silence : Reception gift Choice Bool where
  possible _ := True
  live := ⟨false,trivial⟩
  account w := answer w false true 2

theorem uncertain :
    ¬ (silence.account false).grateful ∧ (silence.account true).grateful ∧
    silence.restrained ∧ silence.opportunity ∧ ¬ silence.ungrateful ∧
    ¬ avoids (gift.scene.reaction (silence.retains .love)) := by
  have able : silence.opportunity := fun _ _ _ => available false true
  have yes := (silence.account true).responseIff.2.1.mpr
    ⟨⟨rfl,rfl⟩,available false true⟩
  have absent : ¬ silence.ungrateful := fun no => no true trivial yes
  have high (w) : ¬ (silence.account w).safe := by change ¬ 2 ≤ 1 * 1; decide
  exact ⟨fun h => Bool.false_ne_true h.1.1.symm,yes,
    fun w _ act => high w ((silence.account w).responseIff.2.2.mp act).2,
    able,absent,fun pain => absent ((loveLoss gift forLove silence background able).mp pain)⟩

end
end Ethica.Proofs.III.GiftTests
