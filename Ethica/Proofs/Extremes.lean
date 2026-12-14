import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.IV

/-- An ordering of levels of a single matter of self-appraisal.
There need be no unit, endpoints, or finite number of levels.
Levels that count alike need not have the same name. -/
structure Ranking (V : Type) where
  le : V → V → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  total : ∀ x y, le x y ∨ le y x

namespace Ranking

variable {V : Type} (r : Ranking V)

def below (a b : V) := r.le a b ∧ ¬ r.le b a

/-- A separation is as large as possible if one can move neither
end farther out on the scale. Compare levels, not just observed cases. -/
def widest (low high : V) :=
  (¬ ∃ v, r.below v low) ∧ ¬ ∃ v, r.below high v

/-- A question of the form "at least this good?" No cutoff
or unit of appraisal has to be named. -/
def test (q : V → Prop) :=
  (∀ x y, r.le x y → q x → q y) ∧ (∃ x, q x) ∧ ∃ y, ¬ q y

/-- A cause is part of the definition of the emotion. A bare
overestimate or underestimate does not supply one. -/
def pride (due opinion : V) (fromSelfLove : Prop) :=
  fromSelfLove ∧ r.below due opinion

def dejection (due opinion : V) (fromSadness : Prop) :=
  fromSadness ∧ r.below opinion due

def extreme (due opinion : V) (fromSelfLove fromSadness : Prop) :=
  (r.pride due opinion fromSelfLove ∧ r.widest due opinion) ∨
  (r.dejection due opinion fromSadness ∧ r.widest opinion due)

def mistaken (due opinion : V) (q : V → Prop) :=
  ¬ (q opinion ↔ q due)

theorem ends (a b : V) :
    r.widest a b ↔ ∀ z, r.le a z ∧ r.le z b := by
  constructor
  · rintro ⟨low,high⟩ z
    refine ⟨?_,?_⟩
    · exact Classical.byContradiction fun no =>
        low ⟨z,(r.total a z).resolve_left no,no⟩
    · exact Classical.byContradiction fun no =>
        high ⟨z,(r.total z b).resolve_left no,no⟩
  · intro all
    exact ⟨fun ⟨z,_,no⟩ => no (all z).1,fun ⟨z,_,no⟩ => no (all z).2⟩

/-- If either endpoint can move farther, an increasing test
with a correct answer survives. -/
theorem separates (a b : V) :
    r.widest a b ↔ ∀ q, r.test q → ¬ q a ∧ q b := by
  constructor
  · rintro full q ⟨up,⟨x,yes⟩,y,no⟩
    have all := (r.ends a b).mp full
    exact ⟨fun hit => no (up a y (all y).1 hit),up x b (all x).2 yes⟩
  · intro tests
    constructor
    · rintro ⟨v,_,lt⟩
      have test : r.test (r.le a) :=
        ⟨fun _ _ xy ax => r.trans ax xy,⟨a,r.refl a⟩,v,lt⟩
      exact (tests _ test).1 (r.refl _)
    · rintro ⟨v,_,lt⟩
      have test : r.test (r.le v) :=
        ⟨fun _ _ xy vx => r.trans vx xy,⟨v,r.refl v⟩,b,lt⟩
      exact lt (tests _ test).2

end Ranking

variable {V S O : Type}

/-- IV.55, Definitions of the Affects XXVIII–XXIX. Within these
two affects, greatest possible excess or deficiency is equivalent
to being wrong on every informative increasing self-assessment. -/
theorem Ranking.severity (r : Ranking V) (due opinion : V) (fromSelfLove fromSadness : Prop) :
    r.extreme due opinion fromSelfLove fromSadness ↔
      (r.pride due opinion fromSelfLove ∨ r.dejection due opinion fromSadness) ∧
      ∀ q, r.test q → Ranking.mistaken due opinion q := by
  constructor
  · rintro (⟨proud,wide⟩|⟨low,wide⟩)
    · refine ⟨Or.inl proud,fun q test eq => ?_⟩
      obtain ⟨no,yes⟩ := (r.separates _ _).mp wide q test
      exact no (eq.mp yes)
    · refine ⟨Or.inr low,fun q test eq => ?_⟩
      obtain ⟨no,yes⟩ := (r.separates _ _).mp wide q test
      exact no (eq.mpr yes)
  · rintro ⟨proud|low,wrong⟩
    · refine Or.inl ⟨proud,(r.separates _ _).mpr fun q test => ?_⟩
      have no : ¬ q due := fun yes =>
        wrong q test (iff_of_true (test.1 _ _ proud.2.1 yes) yes)
      exact ⟨no,Classical.byContradiction fun miss => wrong q test (iff_of_false miss no)⟩
    · refine Or.inr ⟨low,(r.separates _ _).mpr fun q test => ?_⟩
      have no : ¬ q opinion := fun yes =>
        wrong q test (iff_of_true yes (test.1 _ _ low.2.1 yes))
      exact ⟨no,Classical.byContradiction fun miss => wrong q test (iff_of_false no miss)⟩

namespace Ranking

variable (j : II.Judgment S O V) (s : S)

def unresolved (q : V → Prop) :=
  ∃ t, j.signal s = j.signal t ∧ ¬ (q (j.reality t) ↔ q (j.reality s))

end Ranking

/-- IV.55. The supported judgment supplies one and the same alternative
for every missed question. Existence of a proper test also follows
from the strict difference in the definitions. -/
theorem p55 (r : Ranking V) (j : II.Judgment S O V) (s : S) {love sadness : Prop}
    (h : r.extreme (j.reality s) (j.interpret (j.signal s)) love sadness) :
    (∃ q, r.test q) ∧
    (∃ t, j.signal s = j.signal t ∧ ∀ q, r.test q → ¬ (q (j.reality t) ↔ q (j.reality s))) ∧
    (∀ q, r.test q → Ranking.unresolved j s q) ∧
    ¬ II.ClearAt j s ∧ II.CanDoubt j s := by
  obtain ⟨affect,wrong⟩ := (r.severity _ _ _ _).mp h
  have someTest : ∃ q, r.test q := by
    have make {a b} (lt : r.below a b) : ∃ q, r.test q :=
      ⟨r.le b,fun _ _ xy bx => r.trans bx xy,⟨b,r.refl _⟩,a,lt.2⟩
    exact affect.elim (fun up => make up.2) (fun down => make down.2)
  obtain ⟨t,same,value⟩ := j.supported s
  have all (q) (test : r.test q) : Ranking.unresolved j s q :=
    ⟨t,same,by rw [← value]; exact wrong q test⟩
  have neq : j.reality s ≠ j.interpret (j.signal s) := by
    obtain ⟨q,test⟩ := someTest
    exact fun eq => wrong q test (by rw [eq])
  have doubt : II.CanDoubt j s := ⟨_,⟨s,rfl,rfl⟩,neq⟩
  exact ⟨someTest,⟨t,same,fun q cut => by rw [← value]; exact wrong q cut⟩,all,fun clear => ((II.certaintyReport j s).mp clear).2.1 doubt,doubt⟩

end Ethica.Proofs.IV
