import Ethica.Proofs.AgencyTests

namespace Ethica.Proofs.IV.ComparativeTests

open AgencyTests III.StrivingTests I.Witness V PartIII

def individuals (x : Nat) := x ≠ 0

/-- Rate n by n/(n+1), so every rating is strictly below one.
Compare by cross multiplication of positive denominators. -/
theorem fractions (i j : Nat) :
    i * (j+1) < j * (i+1) ↔ i < j := by
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_comm j i]
  omega

def scale : PowerOrder Nat where
  less i j := i * (j+1) < j * (i+1)
  irrefl _ := Nat.lt_irrefl _
  trans := by
    intro i j k a b
    exact (fractions _ _).mpr (Nat.lt_trans ((fractions i j).mp a) ((fractions j k).mp b))

/-- Each thing can displace just its immediate predecessor. -/
def neighbor : World Nat := { contest with canDestroy := fun y x => y = x+1 }

theorem adjacent : Destructive scale individuals neighbor.canDestroy :=
  fun x _ => ⟨x+1,Nat.succ_ne_zero _,(fractions _ _).mpr (Nat.lt_succ_self _),rfl⟩

theorem bounded :
    (∃ a, Ascent scale individuals 1 a ∧ ∀ n, neighbor.canDestroy (a (n+1)) (a n)) ∧
    (∀ n : Nat, n < n+1) ∧
    (¬ ∃ n : Nat, 2 * 1 * (n+1) < n * (1+1)) ∧
    (∀ y, neighbor.canDestroy y 1 → y = 2) ∧
    (∀ xs : List Nat, ∃ y, individuals y ∧ scale.less 1 y ∧ y ∉ xs) := by
  have more := strongerOfDestructive _ _ adjacent
  have one : individuals 1 := Nat.succ_ne_zero _
  exact ⟨(p3 _ _ more _ one).2.2 _ adjacent,Nat.lt_succ_self,
    by rintro ⟨n,h⟩; omega,fun _ h => h,escapes _ _ more _ one⟩

/-- A pairwise winner relation on three competitors can cycle.
Each has a distinct superior in that contest, but the relation
fails transitivity and no sequence is strictly increasing. -/
def beats (x y : Nat) := y % 3 = (x+1) % 3

theorem cycle :
    (∀ x, x < 3 → ∃ y, y < 3 ∧ y ≠ x ∧ beats x y) ∧
    (∀ x, ¬ beats x x) ∧ (∀ x y, beats x y → ¬ beats y x) ∧
    ¬ ∃ a : Nat → Nat, ∀ i j, i < j → beats (a i) (a j) := by
  refine ⟨fun x _ => ⟨(x+1)%3,by omega,by omega,by simp [beats]⟩,
    fun x => by unfold beats; omega,fun x y => by unfold beats; omega,?_⟩
  rintro ⟨a,up⟩
  have a01 := up 0 1 (by decide)
  have a12 := up 1 2 (by decide)
  have a02 := up 0 2 (by decide)
  unfold beats at *
  omega

/-- Insulation satisfies the ordering sentence alone. -/
theorem firstOnly :
    Stronger scale individuals ∧ ¬ Destructive scale individuals insulated.canDestroy := by
  refine ⟨strongerOfDestructive _ _ adjacent,fun ax => ?_⟩
  obtain ⟨_,_,_,dead⟩ := ax 1 (Nat.succ_ne_zero _)
  exact dead

/-- Even with the full axiom there need not be a stronger
destructive move at *each* live state. A false flag protects the
current occupant from all challengers. -/
def sheltered : III.Life neighbor (Nat × Bool) Nat where
  alive x s := s.1 = x
  internal := Eq
  step s a := if s.2 && a == s.1+1 then (a,false) else s
  preserves := by
    rintro x ⟨s,w⟩ a live own
    change s = x at live
    change x = a at own
    subst s a
    simp
  source := Eq
  inclusion _ _ _ same origin := same.symm.trans origin
  destruction := by
    intro y x threat
    change y = x+1 at threat
    subst y
    exact ⟨(x,true),x+1,rfl,rfl,by simp⟩

theorem sometimes :
    (∃ s a, sheltered.alive observer.body s ∧ ¬ sheltered.alive observer.body (sheltered.step s a) ∧
      III.Passive (survival sheltered observer.body s 1) ∧
      ¬ III.Active (survival sheltered observer.body s 1)) ∧
    (∃ t, sheltered.alive observer.body t ∧
      ∀ a, sheltered.alive observer.body (sheltered.step t a)) := by
  obtain ⟨_,_,s,a,_,_,_,_,_,live,_,_,_,dies,passive,no⟩ :=
    possibleEnd observer ground sheltered scale individuals (Nat.succ_ne_zero _) adjacent 1 rfl
  exact ⟨⟨s,a,live,dies,passive,no⟩,⟨(1,false),rfl,fun _ => rfl⟩⟩

end Ethica.Proofs.IV.ComparativeTests
