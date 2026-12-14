import Ethica.Proofs.SelfKnowledgeTests

namespace Ethica.Proofs.IV.SelfTests

open III.StrivingTests

/-- The first bit is a visible cue, the second a fact the agent
guesses, and the third a condition neither report reveals. -/
abbrev Situation := Bool × Bool × Bool
def guess : II.Judgment Situation Bool Bool where
  signal := Prod.fst
  reality s := s.2.1
  interpret _ := true
  supported s := ⟨(s.1,true,s.2.2),rfl,rfl⟩

def here : Situation := (true,false,true)
def hidden : Situation := (true,false,false)

theorem mistaken : III.Passive guess :=
  ⟨here,(true,true,true),rfl,Bool.false_ne_true⟩

def invite (b : Bool) : Option Nat := if b then some 2 else none
def opportunity (_ : Option Nat) (s : Situation) := s.1 = true
def uncertain (_ : Option Nat) (s : Situation) := s.2.2 = true
def ready (_ : Situation) := 1
def cue (s : Situation) := s.1 = true
def motor (_ : Claim) (q : Situation → Prop) := q = cue

theorem able (a : Claim) : controls motor (initialView guess) a := by
  rintro _ rfl
  exact .read (fun p : Bool × Option Bool => p.1 = true)

theorem sameSituation :
    ¬ sameReason guess (fun v => play.response 1 (invite v)) here ∧
    rationalRoute play 1 ready opportunity motor (informed guess) here (some 2) (1,some 2) ∧
    ¬ rationalRoute play 1 ready opportunity motor (informed guess)
      (false,false,true) (some 2) (1,some 2) := by
  have result := p59 play 1 laws guess mistaken ready (fun _ => rfl)
    opportunity motor (fun _ _ _ signal _ yes => Eq.mp (congrArg (fun b => b = true) signal) yes)
  refine ⟨fun same => ?_,result.2 invite here rfl (able _),?_⟩
  · have eq := (sameReasonIff _ _ _).mp same
    exact (by decide : (none : Option Nat) ≠ some 2) (congrArg Prod.snd eq)
  · rintro ⟨_,_,_,_,_,_,_,_,act,when⟩
    exact Bool.false_ne_true (((when _).mp act).1)

/-- The very same movement remains physically available. The
corrected assessment still cannot tell whether the occasion is open. -/
theorem obscured :
    uncertain (some 2) here ∧ controls motor (informed guess) (1,some 2) ∧
    ¬ rationalRoute play 1 ready uncertain motor (informed guess) here (some 2) (1,some 2) := by
  have result := routeIff play 1 laws guess mistaken ready (fun _ => rfl)
    uncertain motor invite
  refine ⟨rfl,fun q task => result.1.1 q (able _ q task),fun route => ?_⟩
  have known := (executable _ _).mp ((result.2 here rfl (able _)).mp route)
  exact Bool.false_ne_true (Eq.mp (known here hidden rfl) rfl)

/-- A motive-specific control problem can add a test of a third
fact, even when the physical opportunity is visible. -/
theorem extraCost :
    controls motor (initialView guess) (1,some 2) ∧
    ¬ controls (fun _ q => motor (1,some 2) q ∨ q = uncertain (some 2))
      (informed guess) ((1,some 2) : Claim) ∧
    ¬ (∀ needs : Claim → (Situation → Prop) → Prop, controls needs (initialView guess) (1,some 2) →
      controls needs (fun _ => ((false,none) : Bool × Option Bool)) (1,some 2)) := by
  refine ⟨able _,fun extra => ?_,fun all => ?_⟩
  · have known := (executable _ _).mp (extra _ (Or.inr rfl))
    exact Bool.false_ne_true (Eq.mp (known here hidden rfl) rfl)
  · have refines := (transferIff _ _ _).mp all
    exact Bool.false_ne_true (congrArg Prod.fst (refines (false,false,true) here rfl))

end Ethica.Proofs.IV.SelfTests
