import Ethica.Proofs.LimitedPleasure
import Ethica.Proofs.DirectValueTests
import Ethica.Proofs.CounteringAffectTests

namespace Ethica.Proofs.IV.LimitedPleasureTests

open I II III HelpfulImageTests StrengthOfDesire StrengthOfDesire.Circuit
open StrengthOfDesireTests (circuit good at2 at3 at4 more32)
open LimitedPleasure PassionStrength WiderCapacity PersistentPassion
open CounteringAffectTests (pressure)
open DirectValueTests (present keep)

theorem delight : force circuit 3 2 true 6 := by
  rw [readings circuit (good 3 (by decide)) (good 2 (by decide))]
  exact ⟨(at2 _).mpr (.inr rfl),fun yes => (by decide : 6 ≠ 5) ((at3 _).mp yes)⟩

def repeated : Series circuit 3 true Unit where
  source _ := 2
  mark _ := 3
  atDate _ := 1
  contact _ := hit
  date _ _ := 2
  following _ _ := by decide
  initial := good 3 (by decide)
  tested _ _ := good 2 (by decide)

theorem persistent (h : Nat) :
    ∃ u, repeated.lasting h u 6 ∧ ∀ t, t ≤ h → ¬ d.event (repeated.date u t) 1 7 := by
  apply locked repeated _ _ (pressure 6 (.inr rfl))
  · rintro ⟨⟩ ⟨⟩
    exact ⟨(),fun _ _ _ yes => yes.elim id id⟩
  intro t _
  exact ⟨(),(congrFun (repeated.result () t) _).mp delight⟩

def u : HelpfulImageTests.World := (false,.idle)
def v : HelpfulImageTests.World := (false,.fatigue)

theorem fixed (x) (yes : d.event 2 1 x) : frame.holds u x ↔ frame.holds v x := by
  obtain ⟨_,rfl|rfl|rfl|rfl|rfl,on⟩ := yes
  all_goals simp_all [frame,u,v,live,pattern,stage]

theorem different : ¬ (frame.holds u 7 ↔ frame.holds v 7) := by
  simp [frame,u,v,live]

theorem option : d.event 4 1 7 := ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩

def wider (m : Nat) := increase (day 2) (menu d 2 4 (readyFor circuit m 6 5)) 1 present

theorem criterion (m) (ok : 2 ≤ m) :
    wider m ↔ force circuit 2 m false 6 ∧ ¬ force circuit 2 m false 5 :=
  (opens circuit (good 2 (by decide)) (good m ok) ((at2 6).mpr (.inr rfl))
    ((at2 5).mpr (.inl rfl)) option (pressure 6 (.inr rfl)) u v fixed different).2

theorem restoration :
    increase (day 3) (day 2) 1 present ∧ ¬ increase (day 2) (day 3) 1 present ∧
    ¬ d.event 2 1 7 ∧ force circuit 2 3 false 6 ∧ wider 3 := by
  obtain ⟨rise,_,fall,_,blocked,iff⟩ := p43 circuit (good 3 (by decide))
    (good 2 (by decide)) (good 3 (by decide)) more32 more32 keep keep delight
    ((at3 5).mpr rfl) ((at2 _).mpr (.inl rfl)) option (pressure 6 (.inr rfl)) u v fixed different
  have gain : wider 3 := by
    apply iff.mpr
    rw [readings circuit (good 3 (by decide)) (good 3 (by decide)),
      readings circuit (good 2 (by decide)) (good 3 (by decide))]
    exact ⟨fun yes => yes.2 yes.1,fun yes => yes.2 ((at3 _).mpr rfl)⟩
  exact ⟨rise,fall,blocked,((criterion 3 (by decide)).mp gain).1,gain⟩

theorem tooMuch : force circuit 2 4 false 6 ∧ force circuit 2 4 false 5 ∧
    moreWays (force circuit 2 3 false) (force circuit 2 4 false) ∧ ¬ wider 4 := by
  have both (e) (yes : panel e) : force circuit 2 4 false e := by
    rw [readings circuit (good 2 (by decide)) (good 4 (by decide))]
    exact ⟨(at2 e).mpr yes,at4 e⟩
  have first := both 5 (.inl rfl)
  have eq : force circuit 4 2 true = force circuit 2 4 false :=
    CounteringAffectTests.tie.2.2.2.2.1
  exact ⟨both 6 (.inr rfl),first,eq ▸ CounteringAffectTests.partialCheck.2.2.2.2.1,
    fun gain => ((criterion 4 (by decide)).mp gain).2 first⟩

/-- The sign on the affected part remains available under
the stronger interruption, despite the arrival of 7. -/
theorem specific :
    DirectValue.improves (day 4) (day 2) panel ∧
    ¬ DirectValue.worsens (day 4) (day 2) panel := by
  have stop : ¬ force circuit 3 4 true 6 := by
    rw [readings circuit (good 3 (by decide)) (good 4 (by decide))]
    exact fun hit => at4 6 hit.1
  exact (direct circuit (good 3 (by decide)) (good 2 (by decide))
    (good 4 (by decide)) delight stop).2

/-- Even a strictly increasing unbounded scale can miss every
restorative option. Suppose zero units leave the activity alone,
one checks just 6, and two or more also check 5. -/
def intervene : Nat → Nat
  | 0 => 2
  | 1 => 3
  | _ => 4

def order : PowerOrder Nat := ⟨(· < ·),Nat.lt_irrefl,Nat.lt_trans⟩
def singular (n : Nat) := ∃ j, n = 2*j

theorem jumps :
    (∃ seq, Ascent order singular 0 seq) ∧
    wider (intervene 1) ∧ ∀ n, singular n → ¬ wider (intervene n) := by
  have climb : Stronger order singular := by
    rintro _ ⟨j,rfl⟩
    exact ⟨2*(j+1),⟨j+1,rfl⟩,show 2*j < 2*(j+1) by omega⟩
  refine ⟨(IV.p3 order singular climb 0 ⟨0,rfl⟩).2.1,restoration.2.2.2.2,?_⟩
  rintro _ ⟨j,rfl⟩
  cases j with
  | zero =>
    intro gain
    have bad := ((criterion 2 (by decide)).mp gain).1
    rw [readings circuit (good 2 (by decide)) (good 2 (by decide))] at bad
    exact bad.2 bad.1
  | succ j =>
    rw [show 2*(j+1) = 2*j+2 by omega]
    exact tooMuch.2.2.2

end Ethica.Proofs.IV.LimitedPleasureTests
