import Ethica.Proofs.Sympathy

namespace Ethica.Proofs.III

variable {X F : Type}

namespace Outlook

theorem ceiling (tests : List Nat) : ∃ m, ∀ k ∈ tests, k ≤ m := by
  induction tests with
  | nil => exact ⟨0,by simp⟩
  | cons k ks ih =>
    obtain ⟨n,bound⟩ := ih
    refine ⟨max k n,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl|inside
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (bound i inside) (Nat.le_max_right _ _)

/-- The obstruction concerns a common set of tests. A single
change always admits a finite witness. -/
theorem boundedIff (c : Scene X) (d : Disposition F) :
    (∃ tests, (Outlook.mk c tests).resolves d) ↔ ∃ m, ∀ s, d.number s ≤ m := by
  constructor
  · rintro ⟨tests,separate⟩
    obtain ⟨m,limit⟩ := ceiling tests
    by_cases high : ∃ s, m < d.number s
    · obtain ⟨s,above⟩ := high
      refine ⟨d.number s,fun t => Nat.le_of_not_gt fun more => ?_⟩
      obtain ⟨k,mem,lt,_⟩ := (d.newTest s t tests).mpr (separate s t more)
      exact Nat.not_lt_of_ge (limit k mem) (Nat.lt_trans above lt)
    · exact ⟨m,fun t => Nat.le_of_not_gt fun above => high ⟨t,above⟩⟩
  · rintro ⟨m,bound⟩
    refine ⟨List.range (m+1),fun s t better => ?_⟩
    apply (d.newTest s t _).mp
    exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (bound t)),better,Nat.le_refl _⟩

theorem finiteReports (c : Scene X) (d : Disposition F) (reports : List (F → Prop)) :
    ∃ tests, (∀ s ∈ reports, (Outlook.mk c tests).distinguishes d s) ∧
      ∀ s t, t ∈ reports → d.number s < d.number t → crosses tests (d.number s) (d.number t) := by
  let base := fun _ : F => False
  refine ⟨d.number base :: reports.map d.number,?_,?_⟩
  · exact fun s mem =>
    ⟨fun up => ⟨d.number s,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩),up,Nat.le_refl _⟩,
     fun down => ⟨d.number base,List.mem_cons_self,down,Nat.le_refl _⟩⟩
  · exact fun s t mem up => ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩),up,Nat.le_refl _⟩

theorem boundedLove (c : Scene X) (love : (c.attitude (c.option true)).love c.object ())
    (fixed : c.noReplacement) (d : Disposition F) :
    (∃ tests, (Outlook.mk c tests).follows d true) ↔ ∃ m, ∀ s, d.number s ≤ m := by
  rw [← boundedIff c d]
  exact exists_congr fun qs => (outlookLove ⟨c,qs⟩ love fixed d).2.2.2

theorem boundedHate (c : Scene X) (hate : (c.attitude (c.option true)).hate c.object ())
    (restored : c.restores) (d : Disposition F) :
    (∃ tests, (Outlook.mk c tests).follows d false) ↔ ∃ m, ∀ s, d.number s ≤ m := by
  rw [← boundedIff c d]
  exact exists_congr fun qs => (outlookHate ⟨c,qs⟩ hate restored d).2.2.2

/-- Even allowing arbitrary evidence, strictly reversing every
comparison on a natural-number scale requires a bound. -/
theorem reverseBound (d : Disposition F) :
    (∃ power : (F → Prop) → Nat, ∀ s t, power t < power s ↔ d.number s < d.number t) ↔
    ∃ m, ∀ s, d.number s ≤ m := by
  constructor
  · rintro ⟨power,order⟩
    suffices ∀ n s, power s ≤ n → ∃ m, ∀ t, d.number t ≤ m by
      exact this _ (fun _ => False) (Nat.le_refl _)
    intro n
    induction n with
    | zero =>
      intro s none
      exact ⟨_,fun t => Nat.le_of_not_gt fun more =>
        Nat.not_lt_zero _ (Nat.lt_of_lt_of_le ((order s t).mpr more) none)⟩
    | succ n ih =>
      intro s room
      by_cases top : ∃ t, d.number s < d.number t
      · obtain ⟨t,h⟩ := top
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ((order s t).mpr h) room))
      · exact ⟨_,fun t => Nat.le_of_not_gt fun more => top ⟨t,more⟩⟩
  · rintro ⟨m,bound⟩
    refine ⟨fun s => m - d.number s,fun s t => ?_⟩
    have := bound s
    have := bound t
    dsimp only
    omega

/-- A positive, arbitrarily fine scale has no analogous lower
step size. Access to the exact number of modifications remains
an assumption of this alternative order model. -/
def reciprocalLevel (n : Nat) : Rat := 1 / ((n+1 : Nat) : Rat)

theorem reciprocalOrder (a b : Nat) :
    0 < reciprocalLevel a ∧ (reciprocalLevel b < reciprocalLevel a ↔ a < b) := by
  have positive (n : Nat) : 0 < ((n+1 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  unfold reciprocalLevel
  constructor
  · rw [Rat.div_def,Rat.one_mul]
    exact Rat.inv_pos.mpr (positive a)
  · rw [Rat.lt_div_iff (positive a),Rat.div_def,Rat.one_mul,Rat.mul_comm,← Rat.div_def,
      Rat.div_lt_iff (positive b),Rat.one_mul,Rat.natCast_lt_natCast]
    omega

theorem finerScale (d : Disposition F) :
    ∃ power : (F → Prop) → Rat, (∀ s, 0 < power s) ∧
      ∀ s t, power t < power s ↔ d.a.mind (d.state s) < d.a.mind (d.state t) :=
  ⟨fun s => reciprocalLevel (d.number s),fun s => (reciprocalOrder (d.number s) 0).1,
    fun s t => (reciprocalOrder _ _).2.trans (direction d s t).symm⟩

end Outlook
end Ethica.Proofs.III
