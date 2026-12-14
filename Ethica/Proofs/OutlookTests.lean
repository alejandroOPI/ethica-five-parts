import Ethica.Proofs.ImitationLimits
import Ethica.Proofs.ReversalTests

namespace Ethica.Proofs.III.OutlookTests

open PartIII Affect EndeavourTests ImitationTests ReversalTests

noncomputable section

open Classical in
/-- Two cues select zero, one, or two available modifications.
The other person's mental scale takes the values 0, 1, 3. -/
def subject (rise : Bool) : Disposition Bool where
  State := Choice
  a := levels
  state s := if s true then (if rise then high else low)
    else if s false then mid else (if rise then low else high)
  fixed := by rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> rfl

def slight (b : Bool) := b = false
def full (_ : Bool) := True

abbrev friend (questions : List Nat) : Outlook Choice := ⟨good,questions⟩
abbrev foe (questions : List Nat) : Outlook Choice := ⟨bad,questions⟩

theorem loves (qs : List Nat) : (friend qs).prior true :=
  (good.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).1.mpr gain

theorem hates (qs : List Nat) : (foe qs).prior false := dislike

theorem bounded (rise : Bool) (input : Bool → Prop) : (subject rise).number input ≤ 2 := by
  simp only [Disposition.number,subject]
  split <;> split
  · exact Nat.le_refl _
  · exact Nat.zero_le _
  · exact Nat.le_succ _
  · split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

theorem separates (v : Outlook Choice) (qs : v.tests = [1,2]) (rise : Bool) :
    v.resolves (subject rise) := by
  intro s t lt
  apply ((subject rise).newTest _ _ _).mp
  rw [qs]
  have bound := bounded rise t
  refine ⟨(subject rise).number t,?_,lt,Nat.le_refl _⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem allChanges (rise : Bool) :
    (friend [1,2]).follows (subject rise) true ∧ (foe [1,2]).follows (subject rise) false :=
  ⟨(outlookLove _ (loves _) (good.sameActivity _) _).2.2.2.mpr (separates _ rfl _),
   (outlookHate _ (hates _) (Or.inl rfl) _).2.2.2.mpr (separates _ rfl _)⟩

/-- A threefold increase in joy doubles the friend's response.
The enemy's sadness is also ordered correctly. -/
theorem nonlinear :
    let d := subject true
    let a := friend [1,2]
    let b := foe [1,2]
    a.follows d true ∧ b.follows d false ∧
    d.change slight = positive 1 ∧ d.change full = positive 3 ∧
    a.reaction d slight = positive 1 ∧ a.reaction d full = positive 2 ∧
    b.reaction d slight = negative 1 ∧ b.reaction d full = negative 2 ∧
    ¬ ∃ k, ∀ s, a.reaction d s = scale k (d.change s) := by
  intro d a b
  have small : d.change slight = positive 1 ∧ a.reaction d slight = positive 1 ∧
      b.reaction d slight = negative 1 := by
    simp only [d,Disposition.change,Outlook.reaction,Disposition.number,subject,slight,
      ite_false,Bool.true_eq_false,ite_true]
    exact ⟨rfl,rfl,rfl⟩
  have large : d.change full = positive 3 ∧ a.reaction d full = positive 2 ∧
      b.reaction d full = negative 2 := by
    simp only [d,Disposition.change,Outlook.reaction,Disposition.number,subject,full,
      ite_false,ite_true]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨(allChanges true).1,(allChanges true).2,small.1,large.1,small.2.1,large.2.1,
    small.2.2,large.2.2,?_⟩
  rintro ⟨k,rule⟩
  have x := congrArg Affect.joy (rule slight)
  have y := congrArg Affect.joy (rule full)
  rw [small.1,small.2.1] at x
  rw [large.1,large.2.1] at y
  simp only [scale,positive] at x y
  omega

/-- Both pieces of news change the image. Its original repertoire
is all that can be restored. The second gain outruns the tests. -/
theorem plateau :
    let d := subject true
    let a := friend [1]
    let b := foe [1]
    a.c.affirms ∧ b.c.denies ∧
    (d.change slight).joy < (d.change full).joy ∧
    a.reaction d slight = positive 1 ∧ a.reaction d full = positive 1 ∧
    b.reaction d slight = negative 1 ∧ b.reaction d full = negative 1 ∧
    ¬ a.follows d true ∧ ¬ b.follows d false := by
  intro d a b
  have x : d.number slight = 1 := by
    simp only [d,Disposition.number,subject,slight,ite_false,Bool.true_eq_false,ite_true]
    rfl
  have y : d.number full = 2 := by
    simp only [d,Disposition.number,subject,full,ite_true]
    rfl
  have z : d.number (fun _ => False) = 0 := by
    simp only [d,Disposition.number,subject,ite_false,ite_true]
    rfl
  have miss (v : Outlook Choice) (qs : v.tests = [1]) : ¬ v.resolves d := by
    intro test
    have hit := (d.newTest _ _ _).mpr (test slight full (by rw [x,y]; decide))
    simp [crosses,qs,x,y] at hit
  have left := outlookLove a (loves _) (good.sameActivity _) d
  have right := outlookHate b (hates _) (Or.inl rfl) d
  have larger : (d.change slight).joy < (d.change full).joy := by
    rw [nonlinear.2.2.1,nonlinear.2.2.2.1]
    exact (by decide : 1 < 3)
  refine ⟨left.1,right.1,larger,?_,?_,?_,?_,mt left.2.2.2.mp (miss a rfl),mt right.2.2.2.mp (miss b rfl)⟩ <;>
    simp only [Outlook.reaction,x,y,z] <;> rfl

/-- The smallest gain is invisible if the only question requires
two modifications. This defeats even the qualitative inference. -/
theorem unnoticed :
    let d := subject true
    seeks (d.change slight) ∧ (friend [2]).reaction d slight = ⟨0,0⟩ ∧
      (foe [2]).reaction d slight = ⟨0,0⟩ := by
  intro d
  refine ⟨?_,?_,?_⟩
  · rw [nonlinear.2.2.1]
    exact Nat.zero_lt_one
  all_goals
    simp only [d,Outlook.reaction,Disposition.number,subject,slight,ite_false,
      Bool.true_eq_false,ite_true]
    rfl

/-- Erasing the occasion index identifies two ways of recalling
one and the same movement. The second question then ceases to
contribute a distinct possibility, although both tests are present. -/
def merged (n : Nat) (u : good.a.Entity) := ∃ i, occasions good n [1,2] (i,u)

theorem overlap :
    (friend [1,2]).expands 1 2 ∧ merged 1 = merged 2 ∧
    ¬ ∃ k, ¬ Fits (merged 1) k ∧ Fits (merged 2) k := by
  have extra := (friend [1,2]).extra 1 2
  have same : merged 1 = merged 2 := by
    funext u
    apply propext
    constructor
    · rintro ⟨(_|(_|i)),h⟩
      · exact ⟨0,h⟩
      · exact ⟨0,(show False from
          (show good.activity (good.option false) u from h).1 rfl).elim⟩
      · exact (show False from h).elim
    · rintro ⟨(_|(_|i)),h⟩
      · exact ⟨0,h⟩
      · exact ⟨0,h⟩
      · exact (show False from h).elim
  refine ⟨extra.mp (by change 5 < 6; decide),same,?_⟩
  rw [same]
  exact fun ⟨_,no,yes⟩ => no yes

def fullUnit (_ : Unit) := True

/-- Comparing changes with distinct baselines also defeats the
intensity clause. Both pairs of endpoints remain distinguishable. -/
theorem movingStart :
    let a := friend [1,2]
    let x := subject true
    let y := oneToTwo
    (x.change slight).joy < (y.change fullUnit).joy ∧
    a.reaction x slight = a.reaction y fullUnit ∧
    a.distinguishes x slight ∧ a.distinguishes y fullUnit := by
  intro a x y
  have one : y.number (fun _ => False) = 1 := by
    simp only [y,oneToTwo,Disposition.number,ite_false]
    rfl
  have two : y.number fullUnit = 2 := by
    simp [y,oneToTwo,Disposition.number,fullUnit]
    rfl
  have larger : (y.change fullUnit).joy = 2 := by
    simp only [Disposition.change,Disposition.level,one,two]
    rfl
  have first := nonlinear.2.2.2.2.1
  refine ⟨?_,?_,a.localTest x slight (separates _ rfl true),?_⟩
  · rw [larger,nonlinear.2.2.1]
    exact (by decide : 1 < 2)
  · rw [first]
    simp only [Outlook.reaction,one,two]
    rfl
  · simp only [Outlook.distinguishes,one,two]
    exact ⟨fun _ => ⟨2,by simp [a],by decide,by decide⟩,fun h => (by decide : ¬ 2 < 1) h |>.elim⟩

/-- A second description of the same person can survive.
Two people can receive credit for one and the same change. -/
def story (dropBoth : Bool) : Explanation Bool where
  Thought := Bool × Bool
  occurs _ := True
  names p x := p.1 = x
  omitted p := p.1 = false ∧ (p.2 = false ∨ dropBoth = true)

theorem seen (b x : Bool) : (story b).pictured x := ⟨(x,false),trivial,rfl⟩

theorem gone : (story true).lost false := fun _ _ who => ⟨who,Or.inr rfl⟩

theorem stays (x : Bool) : ¬ (story false).lost x :=
  fun all => (all (x,true) trivial rfl).2.elim (fun h => Bool.false_ne_true h.symm) Bool.false_ne_true

theorem blame :
    let d := subject true
    let a := (friend [1,2]).reaction d full
    let b := (foe [1,2]).reaction d full
    (∀ x, ((story false).accompanies a).love x () ∧ ((story false).accompanies b).hate x ()) ∧
    (story true).pictured false ∧ 0 < a.joy ∧ 0 < b.pain ∧
    ¬ ((story true).accompanies a).love false () ∧
    ¬ ((story true).accompanies b).hate false () ∧
    ((story true).accompanies a).love true () := by
  intro d a b
  have left (f x) := outlookCredit _ (loves [1,2]) (good.sameActivity _) d full
    (Outlook.localTest _ _ _ (separates _ rfl true)) _ x (seen f x)
  have right (f x) := outlookBlame _ (hates [1,2]) (Or.inl rfl) d full
    (Outlook.localTest _ _ _ (separates _ rfl true)) _ x (seen f x)
  have rise : 0 < (d.change full).joy := by rw [nonlinear.2.2.2.1]; exact (by decide : 0 < 3)
  have yes (x) := (left false x).1.mpr ⟨rise,stays x⟩
  have no (x) := (right false x).1.mpr ⟨rise,stays x⟩
  exact ⟨fun x => ⟨yes x,no x⟩,seen _ _,(yes true).1,(no true).1,
    fun h => ((left true false).1.mp h).2 gone,fun h => ((right true false).1.mp h).2 gone,
    (left true true).1.mpr ⟨rise,fun all => Bool.false_ne_true (all (true,true) trivial rfl).1.symm⟩⟩

theorem efforts :
    let d := subject false
    reactions.favors (d.change full) ∧ reactions.opposes (d.change full) ∧
    bad.denies ∧ good.affirms := by
  intro d
  have left := (outlookAffirm _ (loves [1,2]) (good.sameActivity _) d full
    (Outlook.localTest _ _ _ (separates _ rfl false)) (positive 1) reactions reactions
    (registers _) (registers _)).2
  have right := outlookDeny _ (hates [1,2]) (Or.inl rfl) d full
    (Outlook.localTest _ _ _ (separates _ rfl false)) reactions (registers _)
  have pain : 0 < (d.change full).pain := by
    simp [d,Disposition.change,subject,full]
    exact (by decide : 0 < 3)
  exact ⟨left,right,left.2 pain,right.1 pain⟩

theorem hostileRelay :
    let v := friend [1]
    let d := sample false
    let r := Testimony.alone d Nat.zero_ne_one
    let felt := v.reaction d.own d.received
    0 < felt.pain ∧
    ((r.relay (fun _ => True)).accompanies felt).hate 1 () ∧
    ¬ ((r.relay (· = 0)).accompanies felt).hate 1 () := by
  intro v d r felt
  have notice : v.distinguishes d.own d.received := by
    have eq := (d.toDisplay.intact d.accurate).mpr d.openMarks
    rw [eq]
    exact singleDrop false
  have test (like : Nat → Prop) := filteredRelay v (loves _) (good.sameActivity _) 0 1 like d _
    (aimed false) r (fun _ _ => Or.inl trivial) (Testimony.unprompted _) notice
  exact ⟨(test (fun _ => True)).2.1,(test (fun _ => True)).2.2.mpr ⟨trivial,trivial⟩,
    fun h => Nat.zero_ne_one ((test (· = 0)).2.2.mp h).2.symm⟩

end
end Ethica.Proofs.III.OutlookTests
