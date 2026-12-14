import Ethica.Proofs.MixedJoy
import Ethica.Proofs.EchoTests
import Ethica.Proofs.ImitationLimits

namespace Ethica.Proofs.III.MixedJoyTests

open PartIII Affect ImitationTests EndeavourTests
noncomputable section

/-- The enemy appears at times 0, 2 and 4. Each intervening
exclusion blocks the preceding trace. -/
abbrev enemyView (tests : List Nat) : Outlook Choice := ⟨bad,tests⟩

def story (tests : List Nat) (lost : Bool) : Recollection (enemyView tests) where
  record t x := (t = 0 ∨ t = 2 ∨ t = 4) ∧ x = bad.event
  exclude t _ := t = 1 ∨ t = 3
  report t := t = 0
  before := 2
  after := if lost then 0 else 1
  damage := by cases lost <;> decide

variable (qs : List Nat) (lost : Bool)

theorem seen {n : Nat} (time : n = 0 ∨ n = 2 ∨ n = 4) : (story qs lost).image n :=
  (II.appearanceReport bad.viewer bad.a.ground (record := (story qs lost).record)
    (excluded := (story qs lost).exclude) (start := n) ⟨time,rfl⟩
    bad.occurs bad.causes 0 (by
      intro j le
      change ¬ (n+j = 1 ∨ n+j = 3)
      omega)).1 0 (Nat.le_refl _)

theorem earlier : (story qs lost).linked 2 :=
  ⟨0,by decide,seen _ _ (Or.inl rfl),rfl⟩

theorem repeatJoy :
    let r := story [1,2] lost
    r.joy 0 = 0 ∧ 0 < r.joy 2 ∧ ¬ r.image 3 ∧
    r.onset 3 = 0 ∧ r.onset 4 = r.onset 2 ∧ r.joy 4 = r.joy 2 := by
  intro r
  have result := (residualJoy (enemyView [1,2]) dislike (Or.inl rfl)).2 r
  have first := Nat.eq_zero_of_not_pos (show ¬ 0 < r.joy 0 by
    intro gain
    obtain ⟨t,past,_⟩ := ((result 0).1.mp gain).2.1
    exact Nat.not_lt_zero _ past)
  have gain := (result 2).1.mpr ⟨seen _ _ (Or.inr (Or.inl rfl)),earlier _ _,
    2,by change 2 ∈ [1,2]; simp,by change (if lost then 0 else 1) < 2; cases lost <;> decide,
    Nat.le_refl _⟩
  have no : ¬ r.image 3 := by
    intro image
    exact (II.lastPresentation bad.viewer).mp image |>.1 (Or.inr rfl)
  have none : r.onset 3 = 0 := by simp [Recollection.onset,Recollection.initial,no]
  have later := ((result 2).2.2 gain).2.2.2 4 (by decide)
    ⟨Or.inr (Or.inr rfl),rfl⟩ (by change ¬ (4 = 1 ∨ 4 = 3); decide)
  exact ⟨first,gain,no,none,later.2.2⟩

/-- Full exclusion repeats the joy yet the final deficit is zero.
The scholium still supplies a genuine loss within each episode. -/
theorem destruction :
    let r := story [1,2] true
    0 < r.onset 2 ∧ 0 < r.joy 2 ∧ r.remaining 2 = 0 ∧
      r.joy 2 = r.onset 2 ∧ r.joy 4 = r.joy 2 := by
  intro r
  have result := (residualJoy (enemyView [1,2]) dislike (Or.inl rfl)).2 r 2
  have gain := (repeatJoy true).2.1
  have no := (result.2.2 gain).2.2.1 rfl
  have amount := result.2.1
  rw [no,Nat.add_zero] at amount
  exact ⟨(result.2.2 gain).1,gain,no,amount,(repeatJoy true).2.2.2.2.2⟩

/-- A partial injury can be experienced as full relief when only
the lost test is asked. Monitoring both tests leaves a deficit. -/
theorem resolution :
    let full := story [1,2] false
    let one := story [2] false
    0 < full.joy 2 ∧ 0 < one.joy 2 ∧ 0 < full.remaining 2 ∧ one.remaining 2 = 0 ∧
    full.joy 2 < full.onset 2 := by
  intro full one
  have a := (residualJoy (enemyView [1,2]) dislike (Or.inl rfl)).2 full 2
  have b := (residualJoy (enemyView [2]) dislike (Or.inl rfl)).2 one 2
  have gain := (repeatJoy false).2.1
  have other := b.1.mpr ⟨seen _ _ (Or.inr (Or.inl rfl)),earlier _ _,
    2,List.mem_singleton_self _,Nat.lt_succ_self _,Nat.le_refl _⟩
  have rest := (a.2.2 gain).2.1.mpr ⟨1,List.mem_cons_self,Nat.zero_lt_one,Nat.le_refl _⟩
  have no : one.remaining 2 = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro yes
    obtain ⟨k,mem,_,le⟩ := (b.2.2 other).2.1.mp yes
    change k ∈ [2] at mem
    change k ≤ 1 at le
    exact (by decide : ¬ 2 ≤ 1) ((List.mem_singleton.mp mem) ▸ le)
  have amount := a.2.1
  exact ⟨gain,other,rest,no,amount ▸ Nat.lt_add_of_pos_right rest⟩

/-- Both signs are shown but only the first comes through. In
one body exposure to either sign suffices. In the other the pair
is required. All available marks are copied alike within each case. -/
def response (either : Bool) : Disposition Bool where
  State := Bool
  a := CapacityTests.scales
  state s := (body false).state (fun _ => if either then s true ∨ s false else s true ∧ s false)
  fixed := (body false).fixed

def injury (either : Bool) : Display := { EchoTests.display false with
  own := response either
  depicted := response either
  inhibited c := c = false }

theorem partiallyBlocked (either : Bool) :
    let d := injury either
    (∃ c, d.shown c ∧ d.inhibited c) ∧ (∃ c, d.received c) ∧
    d.own.similar d.depicted ∧ avoids d.observed ∧
    0 < (adverse.reaction d.depicted d.shown).joy ∧ (0 < d.response.pain ↔ either = true) := by
  intro d
  have shown (c : Bool) : d.shown c := EchoTests.shownBoth false c
  have received : d.received true :=
    ⟨d.presentation.1,d.presentation.2 true (shown true),by change ¬ true = false; decide⟩
  have missing : ¬ d.received false := fun h => h.2.2 rfl
  have alike : d.own.similar d.depicted :=
    fun _ => ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  have result := (residualJoy adverse dislike (Or.inl rfl)).1 d ⟨HEq.rfl,HEq.rfl⟩ alike
    (fun c _ => shown c)
  have before : d.depicted.number (fun _ => False) = 1 := by
    change (response either).number (fun _ => False) = 1
    cases either <;> simp only [Disposition.number,response,body,false_or,false_and,
      Bool.false_eq_true,ite_true,ite_false] <;> rfl
  have after : d.depicted.number d.shown = 0 := by
    change (response either).number d.shown = 0
    simp only [Disposition.number,response,body,shown true,shown false,true_or,true_and,
      ite_self,ite_true]
    rfl
  have joy := result.1.mpr ⟨1,List.mem_singleton_self _,
    fun h => (by decide : ¬ 1 ≤ 0) (after ▸ (d.depicted.test _ _).mp h),
    (d.depicted.test _ _).mpr (before ▸ Nat.le_refl _)⟩
  refine ⟨⟨false,shown false,rfl⟩,⟨true,received⟩,alike,(result.2 joy).1,joy,?_⟩
  change 0 < (d.own.change d.received).pain ↔ _
  rw [(d.own.direction _).2.2.2,(d.own.direction _).2.1]
  change (response either).number d.received < (response either).number (fun _ => False) ↔ _
  simp only [Disposition.number,response,body,received,missing,or_false,and_false]
  cases either <;> decide

/-- The same enemy loses their sole remaining power. The viewer
receives no marks of sorrow but has already paired image and loss.
The image remains at time 5 without a further presentation. -/
theorem blockedRecall :
    let d := exhibit false false true
    let r : Recollection adverse := { story [1] true with before := 1, damage := Nat.zero_lt_one }
    d.response.pain = 0 ∧ 0 < r.onset 2 ∧ 0 < r.joy 2 ∧
      r.joy 2 = (adverse.reaction d.depicted d.shown).joy ∧
      ¬ II.Presents bad.viewer r.record 5 bad.object ∧
      r.remembers 5 ∧ r.onset 5 = r.onset 2 ∧ r.joy 5 = r.joy 2 := by
  intro d r
  have glad : 0 < (adverse.reaction d.depicted d.shown).joy := enemy.2.2.2.2.1
  have start : r.before = d.depicted.number (fun _ => False) := by
    change 1 = (body false).number (fun _ => False)
    simp only [Disposition.number,body,ite_false]
    rfl
  have finish : r.after = d.depicted.number d.shown := by
    change 0 = (body false).number d.shown
    have visible : d.shown () := shown false false true ()
    simp only [Disposition.number,body,visible,ite_true]
    rfl
  have matched := mixedRecall adverse dislike (Or.inl rfl) d ⟨HEq.rfl,HEq.rfl⟩
    (matchesBody false) (specific _ _ _) glad r 2 (seen [1] true (Or.inr (Or.inl rfl)))
    (earlier [1] true) start finish
  have gain : 0 < r.joy 2 := matched.1.symm ▸ glad
  have keeps := (r.retained (adverse.hates dislike (Or.inl rfl)).2 gain (m := 4) (by decide)
    ⟨Or.inr (Or.inr rfl),rfl⟩ 1 (by
      intro j le
      change ¬ (4+j = 1 ∨ 4+j = 3)
      omega)).1 1 (Nat.le_refl _)
  refine ⟨matched.2.2.1 (fun _ _ => rfl),matched.2.1,gain,matched.1,?_,keeps⟩
  rintro ⟨_,⟨whenSeen,_⟩,_⟩
  exact (by decide : ¬ (5 = 0 ∨ 5 = 2 ∨ 5 = 4)) whenSeen

end
end Ethica.Proofs.III.MixedJoyTests
