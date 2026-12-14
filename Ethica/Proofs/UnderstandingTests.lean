import Ethica.Proofs.AgencyTests
import Ethica.Proofs.ReferenceTests

namespace Ethica.Proofs.IV.ReasonTests

open I I.Witness II.Tests III.StrivingTests III.EndeavourTests V

def left (s : TestCase) := s.1
def right (s : TestCase) := s.2
def silent (_ : TestCase) := false
def first (s : TestCase) := s.1 = true

theorem learns : adds silent left := by
  apply (rationalQuestions _ _).2.2.2.mpr
  exact ⟨fun _ _ _ => rfl,fun all => Bool.false_ne_true (all (false,false) (true,false) rfl)⟩

theorem tradeoff :
    Run left first ∧ ¬ Run right first ∧ ¬ adds left right ∧ ¬ adds right left := by
  have knows : Run left first := .read (fun b => b = true)
  have missing : ¬ Run right first := fun run => Bool.false_ne_true
    (Eq.mpr ((executable _ _).mp run (false,false) (true,false) rfl) rfl)
  exact ⟨knows,missing,fun change => missing (change.1 first knows),fun change =>
    Bool.false_ne_true (((rationalQuestions _ _).2.2.2.mp change).1 (false,false) (false,true) rfl)⟩

def task (act : Claim) (s : TestCase) := left s = act.2.isSome

theorem rationalPlan :
    let plans := fun q => ∃ n c, III.Striving play 1 n ∧ q = task (play.response n c)
    Aims plans (exercises left) ∧ plans first ∧
    ∃ n c s, III.Continues play 1 n s ∧ ¬ living.alive 2 s ∧ first = task (play.response n c) := by
  intro plans
  have program (w : Bool) (rule : Nat) (_ : order.acts w 1 rule) (c : Option Nat) :
      Run left (task (play.perform rule c)) := .read (fun b => b = c.isSome)
  have aims := (rationalQuestions silent left).2.1 play laws 1 task program
  have chosen : plans first :=
    ⟨1,some 2,(III.strivingProfile play laws 1 _).mpr rfl,rfl⟩
  exact ⟨aims.1,chosen,aims.2 first chosen (living.alive 2) ⟨1,rfl,(by decide : 1 ≠ 2)⟩⟩

/-- For a uniform benefit the forecast misses which question will
be learned. Without uniformity the same forecast can be mistaken. -/
def trial (uniform : Bool) : II.Judgment Bool Unit ((TestCase → Bool) × (TestCase → Bool)) where
  signal _ := ()
  reality t := if t then (silent,left) else if uniform then (silent,right) else (left,silent)
  interpret _ := (silent,left)
  supported _ := ⟨true,rfl,rfl⟩

theorem verdictOnly :
    II.CanDoubt (trial true) false ∧ ¬ II.CanDoubt (appraisal (trial true) true) false ∧
    improves silent right ∧ (∀ n, II.Reflects (appraisal (trial true) true) n false) := by
  have benefitRight : adds silent right := by
    apply (rationalQuestions _ _).2.2.2.mpr
    exact ⟨fun _ _ _ => rfl,fun all => Bool.false_ne_true (all (false,false) (false,true) rfl)⟩
  have certain : ¬ II.CanDoubt (appraisal (trial true) true) false := by
    rintro ⟨_,⟨u,_,rfl⟩,ne⟩
    apply ne
    apply propext
    refine ⟨fun _ => learns,fun _ => ?_⟩
    cases u
    · exact benefitRight
    · exact learns
  have result := certainComparison (trial true) false true certain learns
  refine ⟨⟨_,⟨false,rfl,rfl⟩,fun eq => ?_⟩,certain,result.2 false rfl,result.1⟩
  exact Bool.false_ne_true (congrFun (congrArg Prod.snd eq) (true,false))

theorem doubtful :
    (appraisal (trial false) true).interpret () ∧
    II.CanDoubt (appraisal (trial false) true) false ∧ ¬ improves left silent ∧
    improves silent left := by
  have loss : ¬ adds left silent := fun more =>
    ((rationalQuestions _ _).2.2.2.mp learns).2 (((rationalQuestions _ _).2.2.2.mp more).1)
  exact ⟨learns,⟨_,⟨false,rfl,rfl⟩,fun eq => loss (Eq.mpr eq learns)⟩,
    fun gain => loss ((rationalQuestions _ _).2.2.1.mpr gain),(rationalQuestions _ _).2.2.1.mp learns⟩

def singleReport (s : TestCase) (y : Nat) := y = 0 ∧ first s

theorem indispensable :
    Highest frame 0 ∧ ¬ Highest frame 1 ∧
    dependsOn frame singleReport 0 first ∧ ¬ dependsOn frame singleReport 1 first ∧
    ¬ PartII.Determines singleReport right := by
  obtain ⟨g,r,_,_,highest,unique⟩ := highestProfile ground presentation
  rw [only r.1.1.1] at highest unique
  have known : PartII.Determines singleReport first := fun _ _ same => by
    simpa only [singleReport,true_and] using congrFun same 0
  have all : ∀ s t, omitConcept frame singleReport 0 s = omitConcept frame singleReport 0 t := by
    intro s t
    funext y
    have need : requiresConcept frame y 0 := Or.inr (Or.inl rfl)
    simp [omitConcept,need]
  have free : ¬ requiresConcept frame 0 1 := by simp [requiresConcept,frame]
  refine ⟨highest,fun h => Nat.one_ne_zero (unique _ h),⟨known,fun old => ?_⟩,
    fun loss => loss.2 ?_, fun knows => Bool.false_ne_true (knows (false,false) (false,true) rfl)⟩
  · exact Bool.false_ne_true (Eq.mpr (old (false,false) (true,false) (all _ _)) rfl)
  · intro s t same
    simpa only [omitConcept,singleReport,true_and,and_iff_left free] using congrFun same 0

def one : Student presentation :=
  ⟨Bool,observer,contact,agreement,contactLaw,eraseSource _ (contact.own 2 rfl),2,rfl⟩

def two : Student presentation :=
  ⟨TestCase,observer,experience,corresponds,localEvidence,canRemove,2,rfl⟩

theorem common :
    one.enjoys 0 ∧ two.enjoys 0 ∧ one.grasps 0 = two.grasps 0 ∧
    ¬ PartII.Determines reflected right ∧ ¬ III.growth reflected reflected experience.here := by
  obtain ⟨g,r,_,_,joy,_,equal⟩ :=
    commonStudent ground production presentation (fun b : Bool => if b then one else two)
  rw [only r.1.1.1] at joy equal
  refine ⟨joy true,joy false,equal true false,
    fun knows => Bool.false_ne_true (knows (true,false) (true,true) rfl),?_⟩
  rintro ⟨_,_,yes,no⟩
  exact no yes

def lesson : Exchange good left right where
  means := toolsFor false
  back := back.onTargets _
  route := available false true
  reacts _ := gain
  Situations := TestCase
  exp := experience
  image := AgencyTests.apparent false
  actual := rfl
  represented _ _ _ := rfl
  Outcome := Unit
  expects _ _ := True
  possible _ _ := ⟨(),trivial⟩
  receives _ := pool left right
  transmission _ _ _ _ _ _ eq := congrArg Prod.fst eq

theorem complementary : ¬ PartII.Determines left right :=
  fun same => Bool.false_ne_true (same (false,false) (false,true) rfl)

theorem cooperation :
    wantsForOthers lesson ∧ (toolsFor false).tries true ∧
    ¬ lesson.means.aims true lesson.expects (fun _ => exercises right first) := by
  refine ⟨(educationalExchange lesson complementary).1,attempts.1,?_⟩
  rintro ⟨_,_,_,⟨w,yes⟩,goal⟩
  exact tradeoff.2.1 ((exerciseIff _ _).mp (goal w yes))

end Ethica.Proofs.IV.ReasonTests
