import Ethica.Proofs.SelfPreservation
import Ethica.Proofs.ActualEssenceTests
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.IV.SelfPreservationTests

open I II III PartII PartIII III.ActualEssence III.AwareEffort III.ExternalDestruction
open II.DurationKnowledgeTests II.ExternalDurationTests III.ExternalDestructionTests
open III.SustainingTests III.ActualEssenceTests SelfPreservation

theorem laws (showMore : Bool) : AwareEffort.Laws assisted profile world (send showMore) 3 pair where
  dates := schedule
  live := liveAt
  attack := attack
  supply := together.1
  needed := together.2
  own := .inl rfl
  register := registers showMore
  mode := ExternalDestructionTests.mode
  step := by
    intro w _ z edge on
    have old : Link marked z 3 :=
      ⟨edge.1,edge.2.1,edge.2.2.1.resolve_right (fun bad => by cases bad.2),edge.2.2.2⟩
    exact renewsHere w z old on
  earlier := by
    intro v n j le here
    obtain ⟨yes,time⟩ := here.resolve_left (by decide)
    exact .inr ⟨yes,Nat.le_trans le time⟩

theorem alive (n : Nat) : assisted.present 3 (true,n) 0 := .inr ⟨rfl,Nat.zero_le _⟩

theorem back (k : Nat) : returnsOn assisted (send true) 3 k :=
  ⟨4,feedback,by simp [send]⟩

theorem records (k : Nat) : RecordsLife assisted history mechanism 3 k k True := by
  intro v
  change clock.present 3 v k ↔ Readout history mechanism v 3 k True
  simp [Readout,actIff,mechanism]

theorem succeeds (n k : Nat) :
    effort assisted history mechanism (send true) 3 (true,n) k ↔ k ≤ n :=
  (output (back k)).trans (((records k) _).symm.trans (budget (alive n) k))

theorem fixed (n k : Nat) :
    SelfPreservation.controls assisted history mechanism 3 (reserve 3) (true,n) k := by
  intro v here same
  have eq : (true,n) = v := Prod.ext (on here).symm same
  subst v
  exact fun _ _ _ _ => Iff.rfl

theorem rich (n k : Nat) :
    own assisted history mechanism 3 (reserve 3) (true,n) k ↔ k ≤ n :=
  ⟨fun yes => (succeeds n k).mp
      ((ownIff ground operation (laws true) _ (back k)).mp yes _ (alive n) rfl),
    fun le => supported ground operation _ (back k) ((succeeds _ _).mpr le) (fixed n k)⟩

theorem thin (n k : Nat) :
    own assisted history mechanism 3 (profile 3) (true,n) k ↔ k = 0 := by
  rw [ownIff ground operation (laws true) _ (back k)]
  constructor
  · intro yes
    exact Nat.eq_zero_of_le_zero ((succeeds 0 k).mp (yes _ (alive 0) rfl))
  rintro rfl v here _
  exact (output (back 0)).mpr ((records 0 v).mp here)

abbrev work := effort assisted history mechanism (send true) 3
abbrev credit := own (T := Nat) assisted history mechanism 3

theorem initial : Capacity (credit (reserve 3) start) 1 :=
  CapacityTests.single 0 ((rich 0 0).mpr (Nat.le_refl _))
    (fun k yes => Nat.eq_zero_of_le_zero ((rich 0 k).mp yes))

theorem retain (k : Nat) (yes : work start k) : work (true,1) k :=
  (succeeds 1 k).mpr (Nat.le_trans ((succeeds 0 k).mp yes) (by decide))

theorem additionalWork : moreWays (work start) (work (true,1)) := by
  have only : Capacity (work start) 1 :=
    CapacityTests.single 0 ((succeeds 0 0).mpr (Nat.le_refl _))
      (fun k yes => Nat.eq_zero_of_le_zero ((succeeds 0 k).mp yes))
  exact ⟨2,adjoinMovement only.1 retain ((succeeds 1 1).mpr (by decide))
    (mt (succeeds 0 1).mp (by decide)),fun fit => (by decide : ¬ 2 ≤ 1) (only.2 _ fit)⟩

/-- The richer specification is independently recovered from the
return profile. In this small family it fixes the entire live world. -/
theorem strict :
    moreWays (credit (reserve 3) start) (credit (reserve 3) (true,1)) ∧
    ∀ u v, assisted.present 3 u 0 → assisted.present 3 v 0 →
      (striving assisted history mechanism (send true) 3 u =
       striving assisted history mechanism (send true) 3 v ↔ reserve 3 u = reserve 3 v) := by
  have claim := p20 ground operation (laws true) (reserve 3)
    (alive 0) (alive 1) back retain (fun k _ => fixed 1 k) initial
  exact ⟨claim.2.2.2.1 additionalWork,recover⟩

/-- Use only what III.4 holds fixed in testing whether the loss
comes from the subject. Longer survival and strictly more effort
then coexist with no new response creditable on this description. -/
theorem aid :
    moreWays (work start) (work (true,1)) ∧
    Loss assisted 3 start 0 1 ∧ assisted.present 3 (true,1) 1 ∧
    credit (profile 3) start = credit (profile 3) (true,1) ∧
    ¬ SelfPreservation.controls assisted history mechanism 3 (profile 3) (true,1) 1 := by
  have hit := (succeeds 1 1).mpr (Nat.le_refl _)
  exact ⟨additionalWork,later,.inr ⟨rfl,Nat.le_refl _⟩,
    funext fun k => propext ((thin 0 k).trans (thin 1 k).symm),
    fun ok => Nat.one_ne_zero ((thin 1 1).mp (supported ground operation _ (back 1) hit ok))⟩

/-- An actual external explanation, with a different reserve at 5.
The nearer supplier 4 and the subject 3 retain their basic natures. -/
theorem outside :
    AccountsFor assisted profile 3 start 0 1 (· = 5) ∧ work start 0 ∧
    ¬ credit (profile 3) start 1 ∧
    ∃ u, profile 3 start = profile 3 u ∧ profile 4 start = profile 4 u ∧
      profile 5 start ≠ profile 5 u ∧ work u 1 ∧ ¬ credit (profile 3) u 1 := by
  have account : AccountsFor assisted profile 3 start 0 1 (· = 5) := by
    intro u _ _ same yes
    have zero : 0 = u.2 := same 5 rfl
    have positive : 1 ≤ u.2 := (yes.resolve_left (by decide)).2
    omega
  have no := mt (succeeds 0 1).mp (by decide)
  obtain ⟨_,lack,_,_,u,_,_,_,same,_,live,hit,gap⟩ :=
    omitted ground operation (laws true) (alive 0) (back 1) (records 1) no
  obtain ⟨_,rfl,_,diff⟩ := gap _ account
  exact ⟨account,(succeeds 0 0).mpr (Nat.le_refl _),lack,u,same,rfl,diff,hit,
    fun yes => no ((ownIff ground operation (laws true) _ (back 1)).mp yes _ (alive 0) same.symm)⟩

/-- Removing just the additional return channels leaves all
life tests accurate. Silence at one test need not be incapacity. -/
theorem silent :
    assisted.present 3 (true,1) 1 ∧ credit (reserve 3) (true,1) 1 ∧
    RecordsLife assisted history mechanism 3 1 1 True ∧
    ¬ effort assisted history mechanism (send false) 3 (true,1) 1 := by
  refine ⟨.inr ⟨rfl,Nat.le_refl _⟩,(rich 1 1).mpr (Nat.le_refl _),records 1,?_⟩
  rintro ⟨y,_,rfl,_,sent,_⟩
  simp [send] at sent

end Ethica.Proofs.IV.SelfPreservationTests
