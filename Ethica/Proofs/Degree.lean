import Ethica.Proofs.BodilyKinds

namespace Ethica.Proofs.III.Encounters

variable {B X T V : Type}

/-- A reading of "as much as" on a finite family of tests.
Choose any positive weight for each entry. Repetitions count. -/
noncomputable def distance (weight : T → Nat) (left right : T → V) : List T → Nat :=
  open Classical in
  fun ts => (ts.map fun t => if left t = right t then 0 else weight t + 1).sum

variable (e : Encounters B X T) (x : X) (b c : B)

theorem differenceAt (t : T) :
    e.feeling b x t ≠ e.feeling c x t ↔ e.mark x t ∧ e.power b t ≠ e.power c t := by
  constructor
  · intro ne
    by_cases yes : e.mark x t
    · exact ⟨yes,fun eq => ne (funext fun u => propext (by rw [e.sign,e.sign,eq]))⟩
    · exact (ne (funext fun u => propext (by simp only [e.sign,yes,false_and]))).elim
  · rintro ⟨yes,diff⟩ eq
    apply diff
    funext u
    have h := congrFun eq u
    simpa only [e.sign,yes,true_and] using h

/-- Every missing unit of distance comes from a difference
of power on a mark the object does not present. -/
theorem degree (weight : T → Nat) (ts : List T) :
    let felt := distance weight (e.feeling b x) (e.feeling c x) ts
    let power := distance weight (e.power b) (e.power c) ts
    felt ≤ power ∧ (felt = power ↔
      ∀ t ∈ ts, e.power b t ≠ e.power c t → e.mark x t) := by
  classical
  induction ts with
  | nil => simp [distance]
  | cons t ts ih =>
    let u := distance weight (e.feeling b x) (e.feeling c x) ts
    let v := distance weight (e.power b) (e.power c) ts
    have le : u ≤ v := ih.1
    have eq : u = v ↔ ∀ i ∈ ts, e.power b i ≠ e.power c i → e.mark x i := ih.2
    have step (p q : T → Bool → Prop) :
        distance weight p q (t :: ts) =
          (if p t = q t then 0 else weight t + 1) + distance weight p q ts := by
      simp [distance]
    simp only [step,List.forall_mem_cons,← eq]
    by_cases same : e.power b t = e.power c t
    · have agree := Classical.byContradiction fun ne =>
        ((e.differenceAt x b c t).mp ne).2 same
      simp [agree,same]
      exact ⟨le,Iff.rfl⟩
    · by_cases mark : e.mark x t
      · have ne := (e.differenceAt x b c t).mpr ⟨mark,same⟩
        simp [ne,same,mark]
        exact ⟨le,Iff.rfl⟩
      · have agree := Classical.byContradiction fun ne =>
          mark ((e.differenceAt x b c t).mp ne).1
        simp [agree,same,mark]
        unfold u v at le
        omega

end Ethica.Proofs.III.Encounters
