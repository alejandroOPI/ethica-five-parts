import Ethica.Proofs.ConsequenceTests
import Ethica.Proofs.UnderstandingTests
import Ethica.Proofs.ReflectionTests

namespace Ethica.Proofs.IV.SelfTests

open PartIII Affect III.StrivingTests III.EndeavourTests V

theorem truthfulLoss :
    let limit := unable alone III.blank (fun _ (b : Bool) => b = true)
    III.judged III.blank true limit ∧ ¬ III.activeAffect id III.blank true limit := by
  have plan : III.Motivated play observer.mind alone :=
    ⟨_,(III.strivingProfile play laws _ _).mpr rfl,.attempt none⟩
  have result := p53 play laws observer.mind alone plan (fun _ => id)
    id III.blank true (fun _ t => t = true) (fun _ _ _ _ same => Eq.symm same)
    (fun yes => Bool.false_ne_true (yes false rfl)) (fun _ _ => rfl)
  exact ⟨result.2.1,result.2.2.2.1⟩

open III.ConsequenceTests in
/-- Two exercises, only one of which depends on the missing answer.
Even the most permissive choice identifying virtue with activity
excludes the second exercise. -/
theorem sameSource :
    let r := run id split
    let s : Pair := (true,true)
    let q := fun t : Pair => t.2 = true
    III.judged Prod.fst s (unable alone Prod.fst (fun _ => q)) ∧
    r.acts Prod.fst 9 12 ∧ r.suffers Prod.fst 9 15 ∧ ¬ r.acts Prod.fst 9 15 := by
  intro r s q
  have plan : III.Motivated play observer.mind alone :=
    ⟨_,(III.strivingProfile play laws _ _).mpr rfl,.attempt none⟩
  have answer (t : Pair) (same : r.effect 9 15 s = r.effect 9 15 t) : s.2 = t.2 :=
    by
      have eq := congrArg Prod.snd ((sameAnswer id split (y := 15) (Or.inr rfl) s t).mp same)
      exact eq
  have result := humility r 9 15 play laws observer.mind alone plan (fun _ => id)
    id Prod.fst s (fun _ => q) (fun _ _ _ t eq => (congrArg Prod.snd eq).symm)
    (fun yes => Bool.false_ne_true (yes (true,false) rfl)) (fun _ eq => congrArg Prod.fst eq)
    ((made id split 15).mpr (Or.inr rfl)) (fun _ _ _ t _ eq _ => (answer t eq).symm)
    (r.acts Prod.fst 9) (fun yes => yes)
  exact ⟨result.1,III.ConsequenceTests.divided.2.2.2.2.2.1,result.2.2⟩

theorem comparison :
    let old := fun _ : Bool => false
    let power := fun b : Bool => if b then 2 else 1
    adds old id ∧ III.activeAffect old id true (fun b => 1 < power b) := by
  intro old power
  have r := recognizingLimit old id true (fun _ => 1) power
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ eq => congrArg power eq)
    (by decide) ⟨false,rfl,by decide⟩
  exact ⟨r.1,r.2.2⟩

def boast : II.Judgment Nat Unit Nat := ⟨fun _ => (),id,fun _ => 2,fun _ => ⟨2,rfl,rfl⟩⟩

/-- Hold the person fixed and change what they say. Then repeat
the same encounters without assigning them credit for the change. -/
theorem critic :
    let warm := testimony 1 2 1 1 2
    let cold := testimony 1 2 1 1 1
    III.Passive boast ∧ good.affirms ∧ bad.denies ∧
    (visit 3 warm True).love 0 3 ∧ (visit 3 cold True).hate 0 3 ∧
    ¬ (visit 3 warm False).love 0 3 ∧ ¬ (visit 3 cold False).hate 0 3 := by
  have result (credit : Prop) := audienceResponse boast 1 1 1 (by decide) Nat.zero_lt_one Nat.zero_lt_one
    reactions reactions credit credit (registers _) (registers _)
  obtain ⟨passive,keep,avoid,likes,hates⟩ := result True
  have no := (result False).2.2.2
  exact ⟨passive,keep,avoid,likes.mpr trivial,hates.mpr trivial,no.1.mp,no.2.mp⟩

theorem familiar : ¬ seeks (testimony 1 2 4 0 2) ∧ ¬ avoids (testimony 1 2 0 4 1) :=
  ⟨fun h => Nat.lt_irrefl _ ((contrast 1 2 4 0 (by decide)).1.mp h),
   fun h => Nat.lt_irrefl _ ((contrast 1 2 0 4 (by decide)).2.mp h)⟩

open ReasonTests

/-- The student may already have received independent confirmation
of the fact. The teacher knows the fact but cannot see that receipt. -/
def receipt (s : TestCase) := s.1 && s.2
def teaching : Exchange good left receipt where
  means := lesson.means
  back := lesson.back
  route := lesson.route
  reacts _ := gain
  Situations := lesson.Situations
  exp := lesson.exp
  image := lesson.image
  actual := lesson.actual
  represented := lesson.represented
  Outcome := Unit
  expects _ _ := True
  possible _ _ := ⟨(),trivial⟩
  receives _ := pool left receipt
  transmission _ _ _ _ _ _ eq := by
    have same := congrArg Prod.fst eq
    exact same

open III.ImitationTests in
theorem honored :
    let view := pool left receipt
    let s := (true,false)
    wantsForOthers teaching ∧ III.growth receipt view s ∧ III.growth left view s ∧
      III.activeAffect left view s (recognized (sample true) 1 1 1 receipt view first true) ∧
      ¬ recognized (sample true) 1 1 1 receipt view first false s ∧
      ¬ recognized (sample true) 1 2 1 receipt view first true s ∧
      ¬ recognized (sample true) 1 1 1 receipt view first true (true,true) := by
  intro view s
  have pleased : seeks (sample true).observed := by rw [sampleObserved]; exact Nat.zero_lt_one
  have already : III.knows receipt (true,true) first := by
    rintro ⟨a,b⟩ eq
    cases a <;> cases b <;> first | rfl | cases eq
  have needs : ¬ III.knows receipt s first := fun knows =>
    Bool.false_ne_true (knows (false,false) rfl)
  obtain ⟨aim,_,_,_,_,_,student,teacher,_,active⟩ := p58 teaching first tradeoff.1
    s rfl needs ⟨(true,true),rfl,already⟩
    (fun _ _ _ _ _ _ eq => congrArg Prod.snd eq) (sample true) pleased 1 Nat.zero_lt_one
  exact ⟨aim,student,teacher,active,
    fun h => Bool.false_ne_true ((recognizedIff _ pleased _ _ Nat.zero_lt_one _ _ _ _ _).mp h).2.1,
    fun h => (by decide : 2 ≠ 1) ((recognizedIff _ pleased _ _ Nat.zero_lt_one _ _ _ _ _).mp h).1,
    fun h => ((recognizedIff _ pleased _ _ Nat.zero_lt_one _ _ _ _ _).mp h).2.2.2 already⟩

end Ethica.Proofs.IV.SelfTests
