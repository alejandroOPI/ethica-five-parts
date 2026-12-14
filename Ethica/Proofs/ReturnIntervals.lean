import Ethica.Proofs.ReturnedJoy

namespace Ethica.Proofs.III.ReturnIntervals

open ReturnedJoy ApprovalEffort

variable {f g : Nat → Nat}

/-- Compare gains on any two rising reports within the given bound.
The two scales need not agree on the size of a gain. -/
def preserves (f g : Nat → Nat) (n : Nat) :=
  ∀ a b c d, a < b → c < d → b ≤ n → d ≤ n →
    (f b - f a < f d - f c ↔ g b - g a < g d - g c)

/-- It suffices to test reports with no shared step. The two
orders of a pair are both tested, so ties matter. -/
def apart (f g : Nat → Nat) (n : Nat) :=
  ∀ a b c d, a < b → c < d → b ≤ n → d ≤ n → b ≤ c ∨ d ≤ a →
    (f b - f a < f d - f c ↔ g b - g a < g d - g c)

/-- A nested pair is already ordered. For a crossing pair,
cancel the intersection and compare the two remaining ends. -/
theorem cancellation (left : ∀ a b, a < b → f a < f b)
    (right : ∀ a b, a < b → g a < g b) (n : Nat) :
    preserves f g n ↔ apart f g n := by
  refine ⟨fun all a b c d ab cd bn dn _ => all a b c d ab cd bn dn, ?_⟩
  intro test a b c d ab cd bn dn
  by_cases disjoint : b ≤ c ∨ d ≤ a
  · exact test a b c d ab cd bn dn disjoint
  have ac := scaleComparison left a c
  have bd := scaleComparison left b d
  have ca := scaleComparison left c a
  have db := scaleComparison left d b
  have ac' := scaleComparison right a c
  have bd' := scaleComparison right b d
  have ca' := scaleComparison right c a
  have db' := scaleComparison right d b
  have fab := left a b ab
  have gab := right a b ab
  have fcd := left c d cd
  have gcd := right c d cd
  by_cases forward : a < c ∧ b < d
  · have ends := test a c b d forward.1 forward.2 (by omega) dn (.inl (by omega))
    omega
  by_cases backward : c < a ∧ d < b
  · have ends := test d b c a backward.2 backward.1 bn (by omega) (.inr (by omega))
    omega
  omega

/-- Compare two returns to the same effort once each report
credits the agent. Differing starting points are now allowed. -/
theorem transfer {X F G : Type} {x : X} {u : Audience F x}
    (s t : Report G u) (plan : PromotingAction.Plan X) (n : Nat)
    (op : X)
    (mine : s.pleased plan op) (also : t.pleased plan op)
    (first : s.start < s.finish) (second : t.start < t.finish)
    (low : s.finish ≤ n) (high : t.finish ≤ n)
    (pictured : s.heard.pictured.body.a.mental = t.heard.pictured.body.a.mental)
    (own : s.heard.own.body.a.mental = t.heard.own.body.a.mental)
    (test : apart s.heard.pictured.body.a.mental s.heard.own.body.a.mental n) :
    s.heard.depicted.joy < t.heard.depicted.joy ↔ s.glory plan op < t.glory plan op := by
  simp only [Report.glory,mine,also,ite_true,s.amounts.1,s.amounts.2,t.amounts.1,t.amounts.2,
    ← pictured,← own]
  exact (cancellation s.heard.pictured.body.a.mindScale s.heard.own.body.a.mindScale n).mpr
    test s.start s.finish t.start t.finish first second low high

end Ethica.Proofs.III.ReturnIntervals
