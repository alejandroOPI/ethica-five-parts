import Ethica.Proofs.Devotion
import Ethica.Proofs.UnderstandingTests

namespace Ethica.Proofs.V.DevotionTests

open I I.Witness II.Tests III.StrivingTests III.EndeavourTests IV.ReasonTests ReferenceTests
open PartIII Affect

theorem fixedProfile :
    ∀ w v, ¬ gains (expressed frame 0) w v ∧ ¬ gains (expressed frame 0) v w := by
  obtain ⟨g,r,_,no,_⟩ := p17 ground presentation
  rwa [only r.1.1.1] at no

/-- The reflection still identifies the cause when the earlier view
also distinguished a second bit which reflection now discards. -/
theorem lostDetail :
    ¬ resents two 0 III.blank ∧ resents two 0 id ∧
    ¬ PartII.Determines two.exp.signal (id : two.Situations → two.Situations) := by
  obtain ⟨_,active,no⟩ := p18 two ground production basic III.blank (fun _ _ _ => rfl)
  have here := ((III.activeAffectIff _ _ _ _).mp active).1
  refine ⟨no,⟨((III.judgedIff _ _ _).mp here).1,?_,?_⟩,?_⟩
  · exact III.preserves (fun _ _ eq => congrArg reflected eq) _
  · exact ⟨fun t : TestCase => t.2 = false,fun _ eq => congrArg Prod.snd (Eq.symm eq),
      fun earlier => Bool.false_ne_true (earlier (true,true) rfl).symm⟩
  · intro keeps
    have same := keeps (true,false) (true,true) rfl
    exact Bool.false_ne_true (congrArg Prod.snd same)

def predicts (_ : Nat) (w : Bool × Nat) := w = (true,1)

theorem mistakenReturn :
    ¬ (toolsFor false).aims true predicts (returned (expressed frame 0) false 1) ∧
    (toolsFor false).aims true predicts (returned (fun w (_ : Unit) => w = true) false 1) :=
  ⟨p19 ground presentation basic _ _ _ _,
    (toolsFor false).aimsAt attempts.1 predicts _ (fun _ _ => ⟨_,rfl⟩)
      (by rintro _ _ _ rfl; exact ⟨⟨(),rfl,Bool.false_ne_true⟩,rfl⟩)⟩

def classmate (b : Bool) := if b then one else two

def exchange : IV.Exchange good reflected right where
  means := toolsFor false
  back := back.onTargets _
  route := III.EndeavourTests.available false true
  reacts _ := gain
  Situations := TestCase
  exp := experience
  image := IV.AgencyTests.apparent false
  actual := rfl
  represented _ _ _ := rfl
  Outcome := Unit
  expects _ _ := True
  possible _ _ := ⟨(),trivial⟩
  receives _ := IV.pool reflected right
  transmission _ _ _ _ _ _ eq := congrArg Prod.fst eq

theorem shared :
    exchange.means.aims true exchange.expects
      (fun w => IV.exercises (exchange.receives w) (two.recognizes 0 2)) ∧
    company classmate 0 1 (devotion two 0) [true] = positive 2 ∧
    company classmate 0 0 (devotion two 0) [true] = devotion two 0 ∧
    ¬ III.envies (III.triangle 0 1 1 (III.frustration (toolsFor false) 1 1 1 0)
        (fun x : Nat => x = 0) True) 1 1 1 := by
  obtain ⟨g,r,_,share,safe,count,_⟩ := weightedCompany classmate ground production false Nat.zero_lt_one
  rw [only r.1.1.1] at share safe count
  refine ⟨share false exchange common.2.2.2.1 2 rfl,count [true],?_,
    (safe (toolsFor false) 1 (fun x => x = 0) True 0 (fun h => (Nat.lt_irrefl 0 h).elim)).2⟩
  simp [company,add,III.scale]

theorem rank :
    one.grasps 0 = two.grasps 0 ∧ ¬ valuesKnowledge two 0 1 ∧
    let e := III.triangle 0 1 1 (III.frustration (toolsFor false) 1 1 1 1)
      (fun x : Nat => x = 0) True
    e.love 0 0 ∧ e.hate 1 0 ∧ III.envies e 1 1 1 := by
  obtain ⟨love,_,hate,envy⟩ :=
    III.weightedJealousy Nat.zero_lt_one Nat.zero_lt_one (Nat.le_refl 1) Nat.zero_lt_one
      (toolsFor false) (back.onTargets _) (fun _ => gain) (III.EndeavourTests.available false true) 0 1
      (fun x : Nat => x = 0) ⟨0,rfl⟩ (fun _ eq => Or.inl eq) Nat.one_ne_zero True trivial
  have understands := (two.access ground production basic).1
  refine ⟨common.2.2.1,?_,love,hate,envy⟩
  intro contrary
  obtain ⟨a,_,missing⟩ := contrary Nat.zero_lt_one
  exact missing (understands a)

end Ethica.Proofs.V.DevotionTests
