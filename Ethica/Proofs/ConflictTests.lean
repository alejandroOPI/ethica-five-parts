import Ethica.Proofs.EndeavourTests
import Ethica.Proofs.Conflict

namespace Ethica.Proofs.III.EndeavourTests

open PartIII Affect ImitationTests

def effect (love : Bool) (_ : Nat) (a : Affect) :=
  a = if love then positive 1 else negative 1

/-- Acting may cause a loss. Waiting keeps the subject at the
original level in either world, even before a report settles it. -/
def uncertainLoss : Peril bad where
  World := Bool
  Report := Unit
  j := ⟨fun _ => (),id,fun _ => false,fun _ => ⟨false,rfl,rfl⟩⟩
  here := true
  cue := (2 : Nat)
  date := 1
  now := 1
  record t item := t = 0 ∧ (item = .inl (2 : Nat) ∨
    item = .inr (1,bad.transition bad.a.neutral (bad.option true)))
  instead _ _ := bad.a.neutral

def conflict : RivalEfforts Choice :=
  ⟨reactions, toolsFor false, toolsFor true, back.onTargets _, back.onTargets _,uncertainLoss,
    by rintro _ rfl; exact HEq.rfl,by rintro _ rfl; change (3 : Nat) ≠ 2; decide⟩

theorem credible : uncertainLoss.preventable (toolsFor true) := by
  refine ⟨Or.inl rfl,uncertainLoss.fearIff.mpr
    ⟨by change (0 : Int) < 1; decide,loss,⟨0,Nat.zero_lt_one,⟨rfl,Or.inl rfl⟩,
      rfl,Or.inr rfl⟩,true,⟨true,rfl,rfl⟩,Ne.symm Bool.false_ne_true⟩,?_⟩
  obtain ⟨u,route⟩ := available true false
  exact ⟨u,route,fun _ _ => Nat.le_refl _⟩

theorem comparison (love : Bool) (risk : Nat) :
    let force := strength love 1 1 risk 1
    conflict.act.aims true (effect love) (approves love) ∧
    (conflict.prevails force true ↔ risk ≤ 1) ∧ (conflict.prevails force false ↔ 1 ≤ risk) :=
  scaledConflict conflict love Nat.zero_lt_one Nat.zero_lt_one risk Nat.zero_lt_one
    (fun _ => gain) (available false true) (effect love) (fun _ _ => ⟨_,rfl⟩)
    (fun _ _ _ h => h) (fun _ => credible)

theorem tie (love : Bool) :
    (∀ b, conflict.prevails (strength love 1 1 1 1) b) ∧
    ¬ (∀ b, conflict.prevails (strength love 1 1 1 1) b → b = true) := by
  have both := comparison love 1
  have hold := both.2.2.mpr (Nat.le_refl _)
  refine ⟨?_, fun unique => Bool.false_ne_true (unique false hold)⟩
  rintro (_ | _)
  · exact hold
  · exact both.2.1.mpr (Nat.le_refl _)

theorem restraint :
    conflict.engaged true ∧ conflict.prevails (strength false 1 1 2 1) false ∧
    ¬ conflict.prevails (strength false 1 1 2 1) true :=
  ⟨attempts.1, (comparison false 2).2.2.mpr (by decide),
    fun wins => (by decide : ¬ 2 ≤ 1) ((comparison false 2).2.1.mp wins)⟩

/-- The report rules out the explanation in which the recipient
gave the sender a reason. The candidate for the remaining case
can still be varied. -/
def account {X : Type} (self credited : X) : Account X where
  Case := Bool
  compatible w := w = false
  possible := ⟨false,rfl⟩
  source w := if w then self else credited
  gaveReason w := w = true

theorem noDeed {X : Type} (self credited : X) : (account self credited).unearned := by
  rintro _ rfl
  exact Bool.false_ne_true

theorem link {X : Type} {self credited : X} (diff : self ≠ credited) :
    (account self credited).traced self := by
  rintro _ rfl eq
  exact (diff eq.symm).elim

theorem between {X : Type} (self credited : X) :
    (account self credited).between self credited := by
  rintro _ rfl
  exact Or.inr rfl

/-- Both people remain similar to the observer. The initiator is
a suspected cause in both cases. Only self-blame varies. -/
theorem selfBlame :
    let shared := fun _ : Bool => True
    let d := sample false
    avoids d.observed ∧
    avoids (reflectedHostility false true (account false true).names shared 1 d) ∧
    avoids d.response ∧
    ¬ avoids (directed shared true d.response) ∧
    ¬ avoids (reflectedHostility false true shared shared 1 d) := by
  intro shared d
  have hurt : avoids d.observed := by rw [sampleObserved]; exact Nat.zero_lt_one
  have hated := (withCausesIff d.observed (· = false) false false).mpr
    ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hurt,rfl⟩
  have passed := soleBlame Nat.zero_lt_one false true shared trivial trivial
    d _ hated (account false true) (noDeed _ _) (link Bool.false_ne_true) (between _ _)
  have no : ¬ soleSource shared true := fun h => Bool.false_ne_true (h.2 false trivial)
  exact ⟨hurt, passed.2.2, (imitationDisplay d.toDisplay d.alike d.accurate d.openMarks).2.1.mpr hurt,
    fun h => no ((directedIff _ _ _).mp h).1,
    fun h => no ((transmissionIff Nat.zero_lt_one _ _ _ _ _).mp h).2.2.1⟩

end Ethica.Proofs.III.EndeavourTests
