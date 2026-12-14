import Ethica.Proofs.Conflict

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y : Type} {c : Scene X} {k ours theirs bonus : Nat}

/-- The existing bond can retain its absolute strength while
ceasing to be the uniquely closest one. -/
def standing (ours theirs bonus : Nat) :=
  if theirs < ours then ours + bonus else ours

def glory (k ours theirs bonus : Nat) :=
  ((positive 0).add (share k true (positive (standing ours theirs bonus)))).joy

theorem lostStanding (care : 0 < k) (prior : 0 < ours) (theirs bonus : Nat) :
    glory k ours theirs bonus < glory k ours 0 bonus ↔
      ours ≤ theirs ∧ 0 < bonus := by
  unfold glory standing
  rw [ite_eq_left prior]
  by_cases less : theirs < ours
  · simp [less, Nat.not_le_of_gt less]
  · rw [ite_eq_right less]
    refine ⟨fun strict => ⟨by omega, ?_⟩, fun h =>
      scaledEsteem care _ (Nat.lt_add_of_pos_right h.2)⟩
    apply Classical.byContradiction
    intro absent
    have zero : bonus = 0 := by omega
    rw [zero, Nat.add_zero] at strict
    exact Nat.lt_irrefl _ strict

noncomputable def frustration (r : Means c) (k ours theirs bonus : Nat) : Affect := by
  classical
  exact negative (if r.tries true then glory k ours 0 bonus - glory k ours theirs bonus else 0)

theorem frustrationIff (r : Means c) (care : 0 < k) (prior : 0 < ours) (theirs bonus : Nat) :
    0 < (frustration r k ours theirs bonus).pain ↔
      r.tries true ∧ ours ≤ theirs ∧ 0 < bonus := by
  classical
  by_cases act : r.tries true
  · simp only [frustration, negative, act, ite_true, true_and]
    rw [← lostStanding care prior]
    omega
  · simp [frustration, negative, act]

/-- At time zero the beloved is associated with joy. At time one the
new relationship presents the two people together. At time two the
rival is imagined alone. Direct and associative credit can differ. -/
def triangle (beloved rival : Y) (initial : Nat) (hurt : Affect)
    (suspects : Y → Prop) (project : Prop) : Encounter Y Y where
  seen t y := (t = 0 ∧ y = beloved) ∨ (t = 1 ∧ (y = beloved ∨ y = rival))
  feature y f := y = f
  felt t a := (t = 0 ∧ a = positive initial) ∨ (t = 1 ∧ a = hurt)
  credits t y a := (t = 0 ∧ y = beloved ∧ a = positive initial) ∨
    (t = 1 ∧ soleSource suspects y ∧ a = hurt) ∨ (t = 2 ∧ project ∧ y = rival)

theorem attitudes (beloved rival : Y) (initial : Nat) (hurt : Affect)
    (suspects : Y → Prop) (project : Prop) :
    let e := triangle beloved rival initial hurt suspects project
    (e.hate 1 beloved ↔ soleSource suspects beloved ∧ 0 < hurt.pain) ∧
    (e.hate 2 rival ↔ project ∧ 0 < hurt.pain) := by
  intro e
  have recalled : e.evokes 2 rival hurt :=
    (e.evokesIff 2 rival hurt).mpr ⟨rival, rival, 1, by decide,
      Or.inr ⟨rfl,Or.inr rfl⟩, Or.inr ⟨rfl,rfl⟩, rfl, rfl⟩
  constructor
  · constructor
    · rintro ⟨a, _, credited, pain⟩
      rcases credited with ⟨eq,_⟩ | ⟨_, source, rfl⟩ | ⟨eq,_⟩
      · cases eq
      · exact ⟨source, pain⟩
      · cases eq
    · rintro ⟨source, pain⟩
      exact ⟨hurt, Or.inl ⟨Or.inr ⟨rfl,Or.inl rfl⟩, Or.inr ⟨rfl,rfl⟩⟩,
        Or.inr (Or.inl ⟨rfl,source,rfl⟩), pain⟩
  · constructor
    · rintro ⟨a, response, credited, pain⟩
      have projects : project := by
        rcases credited with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨_,yes,_⟩
        · cases eq
        · cases eq
        · exact yes
      have earlier : ∃ t, e.felt t a := by
        rcases response with direct | recalledA
        · exact ⟨_,direct.2⟩
        · obtain ⟨_, _, t, _, _, felt, _⟩ := (e.evokesIff _ _ _).mp recalledA
          exact ⟨t,felt⟩
      obtain ⟨_, ⟨_,rfl⟩ | ⟨_,rfl⟩⟩ := earlier
      · exact (Nat.lt_irrefl 0 pain).elim
      · exact ⟨projects, pain⟩
    · rintro ⟨projects,pain⟩
      exact ⟨hurt, Or.inr recalled, Or.inr (Or.inr ⟨rfl,projects,rfl⟩), pain⟩

def envies (e : Encounter Y Y) (rival : Y) (k theirs : Nat) :=
  e.hate 2 rival ∧ 0 < (share k false (positive theirs)).pain

theorem jealousyIff (r : Means c) (care : 0 < k) (prior : 0 < ours)
    (theirs bonus : Nat) (beloved rival : Y) (suspects : Y → Prop) (project : Prop) :
    let hurt := frustration r k ours theirs bonus
    let e := triangle beloved rival ours hurt suspects project
    (e.hate 1 beloved ∧ envies e rival k theirs) ↔
      r.tries true ∧ ours ≤ theirs ∧ 0 < bonus ∧ soleSource suspects beloved ∧ project := by
  intro hurt e
  have result := attitudes beloved rival ours hurt suspects project
  have loss := frustrationIff r care prior theirs bonus
  constructor
  · rintro ⟨hate, resentment, _⟩
    obtain ⟨unique, pain⟩ := result.1.mp hate
    obtain ⟨tried, matched, valued⟩ := loss.mp pain
    exact ⟨tried, matched, valued, unique, (result.2.mp resentment).1⟩
  · rintro ⟨tried, matched, valued, unique, credit⟩
    have pain := loss.mpr ⟨tried,matched,valued⟩
    have delight := Nat.lt_of_lt_of_le prior matched
    have responds := (weightedOpposition care ⟨0,0⟩ (positive theirs)).2.mpr delight
    exact ⟨result.1.mpr ⟨unique,pain⟩, result.2.mpr ⟨credit,pain⟩,
      Nat.lt_of_le_of_lt (Nat.zero_le _) responds⟩

theorem weightedJealousy (care : 0 < k) (prior : 0 < ours) (matchOrCloser : ours ≤ theirs)
    (values : 0 < bonus) (r : Means c) (back : r.analyzed)
    (register : seeks ((positive ours).add (scale k (positive theirs))) → c.gain)
    (route : r.imagined true) (beloved rival : Y)
    (suspects : Y → Prop) (source : ∃ y, suspects y)
    (pair : ∀ y, suspects y → y = beloved ∨ y = rival) (innocent : ¬ suspects rival)
    (project : Prop) (associates : project) :
    let hurt := frustration r k ours theirs bonus
    let e := triangle beloved rival ours hurt suspects project
    e.love 0 beloved ∧ r.tries true ∧ e.hate 1 beloved ∧ envies e rival k theirs := by
  intro hurt e
  have delight := Nat.lt_of_lt_of_le prior matchOrCloser
  have reinforced := (weightedAgreement care (positive ours) (positive theirs) prior delight).1
  have attempt := (representedMeans r back true (register reinforced) route).2
  have only (y) (yes : suspects y) : y = beloved :=
    (pair y yes).resolve_right (fun eq => innocent (eq ▸ yes))
  obtain ⟨y, yes⟩ := source
  have unique : soleSource suspects beloved := ⟨only y yes ▸ yes, only⟩
  have result := jealousyIff r care prior theirs bonus beloved rival suspects project
  exact ⟨⟨positive ours, Or.inl ⟨Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩,
    Or.inl ⟨rfl,rfl,rfl⟩, prior⟩, attempt,
    result.mpr ⟨attempt, matchOrCloser, values, unique, associates⟩⟩

end Ethica.Proofs.III
