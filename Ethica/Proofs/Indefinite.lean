import Ethica.Proofs.Destruction

namespace Ethica.Proofs.III

open I II

variable {X A W N : Type} {f : Frame X A W}
  (q : Scope f Nat) (nature : X → W → N) (x : X)

/-- Start the clock at birth. A later presence belongs to the same
unbroken life. At any one step, the subject's nature alone does not
suffice to explain its loss. No longer interval is assumed. -/
structure DurationLaws : Prop where
  earlier : ∀ w i j, i ≤ j → q.present x w j → q.present x w i
  step : ∀ n w, Loss q x w n (n+1) →
    ¬ AccountsFor q nature x w n (n+1) (fun _ => False)

/-- III.8, first clause. At any finite horizon there is an unbroken
continuation with the original nature. The case may depend on the horizon. -/
theorem beyond (laws : DurationLaws q nature x) {w : W} {now : Nat}
    (alive : q.present x w now) (horizon : Nat) :
    ∃ v, nature x w = nature x v ∧ ∀ t, t ≤ now+horizon → q.present x v t := by
  induction horizon with
  | zero => exact ⟨w,rfl,fun t le => laws.earlier w t now le alive⟩
  | succ n ih =>
    obtain ⟨u,same,through⟩ := ih
    obtain ⟨v,again,_,late⟩ :=
      (ownAccountIff q nature x _ _).mpr (laws.step (now+n)) u (through _ (Nat.le_refl _))
    exact ⟨v,same.trans again,fun t le => laws.earlier v t _ le late⟩

theorem noDeadline (laws : DurationLaws q nature x) (i j : Nat) :
    OpenDuration q nature x i j := by
  intro w here
  obtain ⟨v,same,through⟩ := beyond q nature x laws here j
  exact ⟨v,same,through i (by omega),through j (by omega)⟩

/-- A loss has a sufficient set of inputs from this step. An
intrinsic input is fixed by the subject's nature. The other inputs
are actual causes in the frame, independently of the outcome. -/
structure Determination (inputs : W → Nat → X → Prop) (inside : X → Prop) : Prop where
  sufficient : ∀ w n, Loss q x w n (n+1) → AccountsFor q nature x w n (n+1) (inputs w n)
  intrinsic : ∀ y, inside y → ∀ w v, nature x w = nature x v → nature y w = nature y v
  cause : ∀ w n y, inputs w n y → ¬ inside y → f.cause y x

variable {inputs : W → Nat → X → Prop} {inside : X → Prop}

/-- Identify the last live stage and a changing outside cause
there. Earlier changes in the surroundings need not be destructive. -/
theorem lastStep (laws : DurationLaws q nature x) (how : Determination q nature x inputs inside)
    {w : W} (start : q.present x w 0) {k : Nat} (gone : ¬ q.present x w k) :
    ∃ n, n < k ∧ Loss q x w n (n+1) ∧
      ∃ v y, nature x w = nature x v ∧ q.present x v (n+1) ∧
        inputs w n y ∧ ¬ inside y ∧ y ≠ x ∧ f.cause y x ∧ nature y w ≠ nature y v := by
  induction k with
  | zero => exact (gone start).elim
  | succ k ih =>
    by_cases here : q.present x w k
    · have loss : Loss q x w k (k+1) := ⟨here,gone⟩
      obtain ⟨v,same,_,late,all⟩ := lossReport q nature loss ((ownAccountIff q nature x _ _).mpr (laws.step k))
      obtain ⟨y,used,ne,diff⟩ := all _ (how.sufficient _ _ loss)
      have outside := fun own => diff (how.intrinsic y own w v same)
      exact ⟨k,Nat.lt_succ_self _,loss,v,y,same,late,used,outside,ne,how.cause _ _ _ used outside,diff⟩
    · obtain ⟨n,lt,result⟩ := ih here
      exact ⟨n,Nat.lt_succ_of_lt lt,result⟩

/-- III.8, second clause. Keep the case fixed. An unchanged
external input is harmless for this comparison, even if present. -/
theorem unimpeded (laws : DurationLaws q nature x) (how : Determination q nature x inputs inside)
    {w : W} (start : q.present x w 0)
    (quiet : ∀ n y, inputs w n y → ¬ inside y → ∀ v,
      nature x w = nature x v → nature y w = nature y v) :
    ∀ k, q.present x w k := by
  intro k
  apply Classical.byContradiction
  intro gone
  obtain ⟨n,_,_,v,y,same,_,used,outside,_,_,diff⟩ := lastStep q nature x laws how start gone
  exact diff (quiet n y used outside v same)

end Ethica.Proofs.III
