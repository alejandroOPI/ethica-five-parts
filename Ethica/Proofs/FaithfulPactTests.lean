import Ethica.Proofs.FaithfulPact
import Ethica.Proofs.RationalFavorTests
import Ethica.Proofs.SameMovementTests

namespace Ethica.Proofs.IV.FaithfulPactTests

open I II III II.ConsequentIdeas III.OriginOfAction III.ActualEssence III.AwareEffort
open III.HelpfulImageTests III.SupportForImagesTests
open GuidedLife MutualReason AgreeingPower FaithfulPact

abbrev facts := RationalFavorTests.full
abbrev agent := d.during 2
def teams (g : Nat → Prop) := g = group
def help (a : Nat) := a = 14
def commonCase (_ : Nat) := d.date 2
def exceptionAt (a : Nat) := if a = 11 then d.date 2 else d.date 3
abbrev policy (context : Nat → HelpfulImageTests.World) (word : Prop) :=
  intends history rule 11 () context word

theorem organizedPair : organized scope teams := by
  rintro g (rfl : g = group)
  exact ⟨laws.supply,minimal⟩

theorem offered : ∃ g, teams g ∧ g 11 := ⟨group,rfl,.inl rfl⟩

theorem source : Reason agent facts := (RationalFavorTests.lessonTest false facts).1
theorem present : scope.present 11 agent.now 0 := ⟨.inl rfl,rfl,.inl rfl⟩

theorem routeTo : route scope send 11 14 () :=
  ⟨⟨(partner (z:=14) (.inr rfl)).2.2,.edge (partner (z:=11) (.inl rfl)).2.2⟩,fun _ => rfl⟩

theorem responseAt (z) (w : HelpfulImageTests.World) :
    value history rule z () w = response w z :=
  (readIff ground op w z () _).mp ⟨_,rfl,rfl⟩

/-- One interpretation of the common mark accounts for the
entire answer at every reading, including the role of 14. -/
theorem ruleForAll : uniform facts history rule 11 () := by
  have each (w) : guides facts history rule 11 () w := by
    intro z k _ v same
    cases k
    rw [responseAt,responseAt]
    exact propext (and_congr_right fun _ => same.to_iff)
  exact (uniformIff ground op agent.now).mpr ⟨each _,fun w _ => each w⟩

theorem yes : value history rule 11 () (d.date 2) = True := by
  rw [responseAt]
  exact eq_true ⟨.inl rfl,rfl,rfl⟩

/-- A promise to send the signal. Both parties are subject to
the same relevant conditions. Even a threat to life cannot be
escaped by exploiting a difference between their responses. -/
theorem honored (danger : Prop) :
    action agent history rule 11 () ∧
    SelfPreservation.effort scope history rule send 11 agent.now () ∧
    striving scope history rule send 11 agent.now 14 () True ∧
    policy commonCase True 11 ∧ policy commonCase True 14 := by
  have all : policy commonCase True = fun _ => True := by
    funext a
    exact eq_true yes
  have fair : ¬ prefer scope teams 11 danger help (policy commonCase True) (fun _ => True) := by
    rw [all]
    exact fun strict => strict.elim (fun h => h.2 h.1)
      (fun h => by obtain ⟨_,ok,no⟩ := h.2.2; exact no ok)
  obtain ⟨act,work,emit,kept,others,_⟩ := faithfulPact ground op agent facts source
    laws present routeTo ((uniformIff ground op _).mp ruleForAll).1
    organizedPair offered commonCase rfl True danger help (fun _ _ => rfl) fair
  exact ⟨act,work trivial,emit,kept,others _ rfl⟩

/-- Both promise silence. If both are in the circumstances
where the rule says send, the compact fails for both. -/
theorem collapsed :
    (∀ x, group x → ¬ available scope teams x (policy commonCase False) group) ∧
    prefer scope teams 11 True help (policy commonCase False) (fun _ => True) := by
  have no (z) : ¬ policy commonCase False z := by
    intro bad
    exact (yes.symm.trans bad).mp trivial
  refine ⟨fun x _ on => no 11 (((availableIff organizedPair _ _ _).mp on).2.2 _ (.inl rfl)),?_⟩
  apply Classical.byContradiction
  intro none
  obtain ⟨_,z,_,trust⟩ := (exceptionIff organizedPair offered True help _ (no 11)).mp none
  exact no z trust

/-- Keep the promise of silence and the decision rule. Give
14 a different operating condition. The other party's compliance
can now make the unilateral escape possible. -/
theorem rescue :
    uniform facts history rule 11 () ∧ action agent history rule 11 () ∧
    SelfPreservation.effort scope history rule send 11 agent.now () ∧
    (∀ x, group x → scope.present x (exceptionAt x) 0) ∧
    ¬ policy exceptionAt False 11 ∧ policy exceptionAt False 14 ∧
    ¬ available scope teams 14 (policy exceptionAt False) group ∧
    prefer scope teams 11 True help (fun _ => True) (policy exceptionAt False) ∧
    ¬ prefer scope teams 11 True help (policy exceptionAt False) (fun _ => True) ∧
    facts (exceptionAt 11) ≠ facts (exceptionAt 14) := by
  have no : ¬ policy exceptionAt False 11 := fun bad => (yes.symm.trans bad).mp trivial
  have trust : policy exceptionAt False 14 := by
    change value history rule 11 () (d.date 3) = False
    simp [responseAt,response,d,stage]
  have survivesHere : survives True help 11 (policy exceptionAt False) :=
    .inr ⟨no,14,rfl,trust⟩
  have ordinary := honored True
  refine ⟨ruleForAll,ordinary.1,ordinary.2.1,?_,no,trust,
    fun on => no (((availableIff organizedPair _ _ _).mp on).2.2 _ (.inl rfl)),
    .inl ⟨survivesHere,fun h => h.elim (fun bad => bad trivial) (fun bad => bad.1 trivial)⟩,
    (exceptionIff organizedPair offered _ _ _ no).mpr ⟨trivial,14,rfl,trust⟩,
    fun eq => no ((sameAdvice ruleForAll exceptionAt False eq).mpr trust)⟩
  rintro x (rfl|rfl)
  · exact present
  exact ⟨.inr rfl,rfl,.inr rfl⟩

/-- The policy test applies one agent's rule to two cases.
This particular copying mechanism cannot physically implement
unequal simultaneous settings of 11 and 14. -/
theorem synchronized (w : HelpfulImageTests.World) :
    value history rule 11 () w = value history rule 14 () w := by
  rw [responseAt,responseAt]
  exact propext (and_congr (iff_of_true (.inl rfl) (.inr rfl)) Iff.rfl)

end Ethica.Proofs.IV.FaithfulPactTests

namespace Ethica.Proofs.IV.FaithfulPactTests.Concurrent

open I II III III.OriginOfAction III.ActiveLimitTests II.ConsequentIdeas II.CommonFeatures
open III.HelpfulImageTests (World Scene ground frame)
open III.StrengthOfDesireTests (scope)
open III.SupportForImagesTests (group)
open FaithfulPact GuidedLife SameMovementTests

def roles (z : Nat) := if z = 11 then d.date 1 else d.date 0
abbrev keep := intends history rule 11 true roles True

/-- A physical reading of the scene at the calibrated contact
in IV.59. The calibration identifies idle recall here. -/
theorem sourceAt : Reason better (@Prod.snd Bool Scene) := by
  let response : Response calibration 1 0 4 (fun _ _ => False) (fun w _ => w.2) Scene :=
    ⟨1,0,.inl rfl,.inl rfl,fun x _ => x,fun _ => Scene.idle,by
      rintro w ⟨_,_,one,zero,on⟩
      exact ((on _ zero).2 rfl rfl (on _ one).1.1.1).symm⟩
  have common : Common frame (fun _ _ => False) (fun _ _ => True) (fun w _ => w.2) :=
    ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have yes := atObject inspect ground rfl rfl SameMovementTests.registered together common
    (fun _ _ => ⟨trivial,trivial⟩) response (fun _ _ eq => eq)
  exact .internal (feature := fun w _ => w.2) inspect rfl yes

theorem result (w z k) : value history rule z k w = answer w z k :=
  (readIff ground op w z k _).mp ⟨_,rfl,rfl⟩

theorem advice : uniform Prod.snd history rule 11 true := by
  have law (w : World) : guides Prod.snd history rule 11 true w := by
    intro z k _ v eq
    rw [result,result]
    simp only [answer,eq]
  exact (uniformIff ground op better.now).mpr ⟨law _,fun w _ => law w⟩

theorem goodPair : MutualReason.organized scope teams := by
  rintro g (rfl : g = group)
  exact ⟨StrengthOfDesireTests.laws.supply,SupportForImagesTests.minimal⟩

/-- A participant with an inhibitor and a participant without it
can send different answers at the same time. Applying 11's rule
in the two forecast roles correctly predicts both current answers.
Only 11's own deliberation is tested for a rational origin. -/
theorem realized :
    uniform Prod.snd history rule 11 true ∧
    Reason better (OriginOfAction.account history rule 11 true) ∧
    (∀ z, group z → scope.present z better.now 0 ∧
      value history rule z true better.now = value history rule 11 true (roles z)) ∧
    ¬ keep 11 ∧ keep 14 ∧
    ¬ available scope teams 14 keep group ∧
    prefer scope teams 11 True help (fun _ => True) keep ∧
    ¬ prefer scope teams 11 True help keep (fun _ => True) := by
  have no : ¬ keep 11 := by
    change value history rule 11 true (d.date 1) ≠ True
    simp [result,answer,d,group]
  have trust : keep 14 := by
    change value history rule 11 true (d.date 0) = True
    simp [result,answer,d,group]
  refine ⟨advice,GuidedLife.infer sourceAt advice,?_,no,trust,
    fun ok => no (((availableIff goodPair _ _ _).mp ok).2.2 _ (.inl rfl)),
    .inl ⟨.inr ⟨no,14,rfl,trust⟩,fun h => h.elim (fun bad => bad trivial) (fun bad => bad.1 trivial)⟩,
    (exceptionIff goodPair offered _ _ _ no).mpr ⟨trivial,14,rfl,trust⟩⟩
  intro z mem
  refine ⟨⟨mem,rfl,.inr (.inl rfl)⟩,?_⟩
  rcases mem with rfl|rfl
  · rfl
  exact (show value history rule 14 true better.now = True by
    rw [result]
    exact eq_true ⟨.inr rfl,.inr ⟨rfl,rfl⟩⟩).trans (Eq.symm trust)

end Ethica.Proofs.IV.FaithfulPactTests.Concurrent
