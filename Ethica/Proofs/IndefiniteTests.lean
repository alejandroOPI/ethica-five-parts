import Ethica.Proofs.Indefinite
import Ethica.Proofs.Witness

namespace Ethica.Proofs.III.IndefiniteTests

open I II

/-- The program of an external clock (2) can call for the end of
the subject (1) just after tick w. With a stop switch, setting 0
disables the clock. The subject's nature never changes. -/
def frame : Frame Nat Nat Nat := { Witness.frame with holds := fun w x => x = 0 ∨ w ≠ 0 }

def enabled (switch : Bool) (w : Nat) := switch = false ∨ w ≠ 0

def life (switch : Bool) : Scope frame Nat where
  present x w n := x = 1 → enabled switch w → n ≤ w
  direct _ _ := False
  via _ _ := False

def program (y w : Nat) := if y = 2 then w else 0
def inputs (switch : Bool) (w n y : Nat) := y = 1 ∨ (y = 2 ∧ enabled switch w ∧ n = w)

theorem duration (switch : Bool) : DurationLaws (life switch) program 1 where
  earlier _ _ _ le later eq run := Nat.le_trans le (later eq run)
  step n _ _ self :=
    self (n+1) (fun _ _ => Nat.le_succ n) rfl (fun _ used => used.elim)
      (fun _ _ => Nat.le_refl _)

theorem cause (switch : Bool) : Determination (life switch) program 1 (inputs switch) (· = 1) where
  sufficient := by
    intro w n loss v _ _ facts yes
    have on : enabled switch w := Classical.byContradiction fun off =>
      loss.2 (fun _ run => (off run).elim)
    have eq : n = w := Nat.le_antisymm (loss.1 rfl on)
      (Nat.le_of_not_lt fun lt => loss.2 (fun _ _ => lt))
    have same : w = v := facts 2 (Or.inr ⟨rfl,on,eq⟩)
    exact loss.2 (same.symm ▸ yes)
  intrinsic := by rintro y rfl _ _ same; exact same
  cause := by
    rintro w n y (rfl | ⟨rfl,_⟩) out
    · exact (out rfl).elim
    exact Or.inr ⟨Nat.one_ne_zero,Or.inl rfl⟩

theorem born (switch : Bool) (w : Nat) : (life switch).present 1 w 0 :=
  fun _ _ => Nat.zero_le _

/-- No one life spans every date, although all finite horizons are
possible. There really is a varying external cause at each last step. -/
theorem finiteLives :
    (∀ k, ∃ v, program 1 0 = program 1 v ∧ ∀ t, t ≤ k → (life false).present 1 v t) ∧
    (¬ ∃ v, ∀ k, (life false).present 1 v k) ∧
    ∀ w, ∃ v, (life false).present 1 v (w+1) ∧ frame.cause 2 1 ∧ program 2 w ≠ program 2 v := by
  refine ⟨fun k => by simpa using beyond _ _ _ (duration false) (born false 0) k,?_,?_⟩
  · rintro ⟨v,always⟩
    exact Nat.not_succ_le_self v (always (v+1) rfl (Or.inl rfl))
  · intro w
    have gone : ¬ (life false).present 1 w (w+1) :=
      fun yes => Nat.not_succ_le_self w (yes rfl (Or.inl rfl))
    obtain ⟨n,_,_,v,y,_,longer,used,outside,_,edge,diff⟩ :=
      lastStep _ _ _ (duration false) (cause false) (born false w) gone
    obtain ⟨rfl,_,rfl⟩ := used.resolve_left outside
    exact ⟨v,longer,edge,diff⟩

theorem switchedOff : ∀ k, (life true).present 1 0 k := by
  apply unimpeded _ _ _ (duration true) (cause true) (born true 0)
  rintro n y (rfl | ⟨_,on,_⟩) out
  · exact (out rfl).elim
  · simp [enabled] at on

/-- Omitting the clock from the description of the inputs breaks
sufficiency even though the local extension property still holds. -/
theorem missingClock :
    DurationLaws (life false) program 1 ∧
    ¬ Determination (life false) program 1 (fun _ _ y => y = 1) (· = 1) := by
  refine ⟨duration false,fun how => ?_⟩
  have gone : ¬ (life false).present 1 0 1 :=
    fun yes => Nat.not_succ_le_self _ (yes rfl (Or.inl rfl))
  exact gone (unimpeded _ _ _ (duration false) how (born false 0)
    (fun _ _ used out => (out used).elim) 1)

end Ethica.Proofs.III.IndefiniteTests
