import Ethica.Proofs.ResistedBelief
import Ethica.Proofs.OpposedTransitionTests

namespace Ethica.Proofs.III.ResistedBeliefTests

open I II PartII Imagery Coactivation PowerVariation HelpfulImage
open HelpfulImageTests HinderingImageTests SupportForImagesTests
open RecallRelief RecallReliefTests SoughtRelief SoughtReliefTests
open SharedTransition OpposedTransition OpposedTransitionTests ResistedBelief

private theorem capacity (s : Fin 3) : Capacity (pictured s) s.val := by
  apply (listCapacity _ _).mp
  exact ⟨Fin.val,fun _ _ eq => Fin.ext eq,fun x =>
    ⟨fun ok => ⟨⟨x,ok⟩,rfl⟩,fun ⟨j,eq⟩ => eq ▸ j.isLt⟩⟩

private theorem graded (tests : List Nat) (s : Fin 3) : Graded seen 3 4 tests (pictured s) (read s) := by
  have off : ¬ seen 4 := OpposedTransitionTests.absent
  constructor
  · intro k _
    unfold OpposedTransitionTests.read
    split <;> simp
  intro k _
  rw [fitsIffCount (capacity s)]
  by_cases yes : k ≤ s.val
  · simp [OpposedTransitionTests.read,yes,present]
  simp [OpposedTransitionTests.read,yes,off]

abbrev mind (n : Nat) := thinking (atTime (run true) n) account panel
abbrev positive := supports (run true) account scope history rule send reliefSign 4 2 6 4

private theorem compareHigher {options : Nat → Prop}
    (higher : Graded seen 3 4 [1,2] options (read 2)) (two : Fits options 2) :
    account.exerts (next true) 4 6 ∧
    exercised mind 16 [1,2] (read 2) < exercised mind 16 [1,2] (read 1) ∧
    (feeling (run true) (day 3) account panel 4).joy () ∧
    (feeling (run true) (day 2) account panel 3).sadness () ∧
    positive ∧ asks ∧ tries := by
  have within (j) (sel : j = 3 ∨ j = 3+1) (v)
      (same : display.atLevel 1 ((run true).date j) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : (run true).date j = v := (display.same _ _ _).mp same
    subst v
    rcases sel with rfl|rfl
    · exact ⟨.inl rfl,rfl,.inr rfl⟩
    · exact ⟨.inl rfl,rfl,.inl rfl⟩
  have opposed (w) : frame.holds w 4 → ¬ frame.holds w 2 := by
    simp [frame,live,pattern]
    grind
  have distinguish : ∃ k ∈ [1,2], ¬ Fits (pictured 1) k ∧ Fits options k :=
    ⟨2,by simp,mt (fitsIffCount (capacity 1) 2).mp (by decide),two⟩
  obtain ⟨act,gain,⟨_,_,_,_,lo,hi,up,down⟩,yes,request,no⟩ := III.p26 (d := run true) (before := day 2)
    (n := 3) (x := 2) (a := 6) (u := 4) (e := 3) (start := 1)
    (news := reliefSign) (keys := keys) (arch := memory) (j := 2) (y := 4)
    ground op (registered true) need wideLoss present priorHatred
    (power 3) (power 2) controls survivor.2.2 coupling supported
    (graded [1,2] 1) higher distinguish
    display (HelpfulImageTests.dated _) SupportForImagesTests.laws within
    ⟨(partner (z := 14) (.inr rfl)).2.2,minimal _ (.inr rfl),
    ⟨(),rfl,fun _ => rfl,monitor⟩⟩ (by decide) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    (fun _ _ => Nat.le_refl _),(fun _ _ _ _ _ => id)⟩ opposed
  rw [lo,hi] at up down
  exact ⟨act,gain,up,down,yes,request,no⟩

/-- Reports of two movements versus one. The viewer can exercise
thought 16 on the lower report and seeks the sign which excludes
the higher. The same supplier is involved on both days. -/
theorem bothEfforts :
    (feeling (run true) (day 2) account panel 3).hate 2 () ∧
    exercised mind 16 [1,2] (read 2) < exercised mind 16 [1,2] (read 1) ∧
    positive ∧ asks ∧ tries := by
  obtain ⟨_,gain,_,_,yes,request,no⟩ := compareHigher (graded [1,2] 2)
    ((fitsIffCount (capacity 2) 2).mpr (by decide))
  exact ⟨priorHatred,gain,yes,request,no⟩

/-- The very same answers at one and two are compatible with a
higher report admitting every finite family. The efforts and
both opposed transitions still follow. -/
theorem unbounded :
    let options := fun _ : Nat => True
    (∀ k, Fits options k) ∧ (¬ ∃ k, Capacity options k) ∧
    Graded seen 3 4 [1,2] options (read 2) ∧
    account.exerts (next true) 4 6 ∧
    exercised mind 16 [1,2] (read 2) < exercised mind 16 [1,2] (read 1) ∧
    (feeling (run true) (day 3) account panel 4).joy () ∧
    (feeling (run true) (day 2) account panel 3).sadness () ∧
    positive ∧ asks ∧ tries := by
  intro options
  have every (k) : Fits options k := ⟨Fin.val,fun _ => trivial,fun _ _ eq => Fin.ext eq⟩
  have answers : Graded seen 3 4 [1,2] options (read 2) := by
    refine ⟨(graded [1,2] 2).pair,?_⟩
    intro k test
    have bound : k ≤ 2 := by simp at test; omega
    exact iff_of_true ((graded [1,2] 2).reads k test |>.mpr
      ((fitsIffCount (capacity 2) k).mpr bound)) (every k)
  refine ⟨every,?_,answers,compareHigher answers (every 2)⟩
  rintro ⟨k,cap⟩
  exact Nat.not_succ_le_self k (cap.2 _ (every _))

theorem missingKey :
    exercised mind 16 [1,2] (read 2) < exercised mind 16 [1,2] (read 1) ∧
    positive ∧ ¬ Attempt scope history rule send (fun _ => none) 11 (d.date 3) memory 3 2 :=
  ⟨bothEfforts.2.1,bothEfforts.2.2.1,disconnected⟩

theorem missesSecond :
    exercised mind 16 [1] (read 2) = exercised mind 16 [1] (read 1) ∧
    ∀ k ∈ [1], (mind (read 2 k) 16 ↔ mind (read 1 k) 16) := by
  obtain ⟨_,_,_,_,c,yes,no,token,_⟩ := OpposedTransitionTests.full
  have act := c.active
  rw [yes,no,token] at act
  apply blind (mind := mind) present (show ¬ seen 4 from OpposedTransitionTests.absent) act
    (capacity 1) (capacity 2) (graded [1] 1) (graded [1] 2) (by decide)
  rintro ⟨k,mem,lt,_⟩
  have eq : k = 1 := by simpa using mem
  change 1 < k at lt
  omega

/-- An unresolved report leaves three estimates possible. -/
def verdict (estimate : Fin 3) : Judgment (Fin 3) Unit Nat where
  signal _ := ()
  reality s := s.val
  interpret _ := estimate.val
  supported _ := ⟨estimate,rfl,rfl⟩

noncomputable abbrev channel := OpposedTransitionTests.response

theorem belittling :
    adopts (verdict 0) 2 (channel.reverseResponse [1,2]) ∧
    channel.reverseResponse [1,2] 2 < channel.reverseResponse [1,2] 0 ∧
    ¬ ClearAt (verdict 0) 2 := by
  have pick : adopts (verdict 0) 2 (channel.reverseResponse [1,2]) := by
    apply (enemyIff _ _ _ _).mpr
    exact fun _ _ => ⟨fun h _ _ => Nat.le_trans h (Nat.zero_le _),fun all => all 0 rfl⟩
  obtain ⟨iff,harm⟩ := disparagement _ _ _ _ pick
  have gain := iff.mpr ⟨0,rfl,2,by simp,by decide,by decide⟩
  exact ⟨pick,gain,(harm gain).2⟩

/-- Without the policy for adopting an opinion the efforts
are compatible with an accurate estimate. -/
theorem independent :
    positive ∧ tries ∧ Accurate (verdict 2) 2 ∧
    ¬ adopts (verdict 2) 2 (channel.reverseResponse [1,2]) :=
  ⟨bothEfforts.2.2.1,bothEfforts.2.2.2.2,rfl,fun pick =>
    Nat.not_lt_of_ge (pick 0 rfl) belittling.2.1⟩

/-- Even with the policy, a single test at two permits an
overestimate of an enemy who cannot do either movement. -/
theorem overestimate :
    adopts (verdict 1) 0 (channel.reverseResponse [2]) ∧
    (verdict 1).reality 0 < (verdict 1).interpret () ∧
    ¬ adopts (verdict 1) 0 (channel.reverseResponse [1,2]) := by
  refine ⟨(enemyIff _ _ _ _).mpr ?_,by decide,?_⟩
  · intro k mem
    have eq : k = 2 := by simpa using mem
    subst k
    exact ⟨fun h => False.elim ((by decide : ¬ 2 ≤ 1) h),
      fun all => False.elim ((by decide : ¬ 2 ≤ 0) (all 0 rfl))⟩
  intro pick
  exact (by decide : ¬ 1 ≤ 0)
    (((enemyIff _ _ _ _).mp pick 1 (by simp)).mp (by decide) 0 rfl)

end Ethica.Proofs.III.ResistedBeliefTests
