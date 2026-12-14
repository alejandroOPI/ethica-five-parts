import Ethica.Proofs.ExternalAscent
import Ethica.Proofs.Sustaining
import Ethica.Proofs.DurationKnowledgeTests

namespace Ethica.Proofs.IV.ExternalAscentTests

open I II PartIII III.ExternalDestruction ExternalAscent
open DurationKnowledgeTests (frame ground powers)
open III.Sustaining PartII

abbrev W := Bool × Nat

/-- Partners 1 and 2 supply one another, as do 3 and 4, etc.
Consecutive pairs alternate between two classes. -/
def side (x : Nat) := (x-1)/2 % 2

def mate (x : Nat) := if x%2 = 1 then x+1 else x-1

theorem paired (x : Nat) (member : 0 < x) :
    0 < mate x ∧ mate (mate x) = x ∧ mate x ≠ x ∧ side (mate x) = side x := by
  unfold side mate
  split <;> split <;> omega

/-- When both classes are present at the start, supply for both
is cut at the next date. Either class can continue indefinitely
in the absence of the other. -/
def dates : Scope frame Nat where
  present x w t := x = 0 ∨ w.1 = true ∧
    (if w.2 = 0 then t = 0 else side x + 1 = w.2)
  direct _ _ := False
  via y x := 0 < x ∧ y = mate x

theorem sync {x y} (h : dates.via y x) (v n) : dates.present y v n ↔ dates.present x v n := by
  obtain ⟨pos,rfl⟩ := h
  obtain ⟨p,_,_,same⟩ := paired x pos
  simp [dates,same,Nat.ne_of_gt pos,Nat.ne_of_gt p]

theorem laws : DatedLaws dates :=
  ⟨fun _ _ _ _ no => no.elim,fun _ _ edge v n => (sync edge v n).mp⟩

theorem partner (x) (pos : 0 < x) : Link dates (mate x) x := by
  obtain ⟨p,_,diff,_⟩ := paired x pos
  refine ⟨diff,fun sub => Nat.ne_of_gt p (Witness.only sub),⟨pos,rfl⟩,.inr ⟨Nat.ne_of_gt pos,?_⟩⟩
  unfold mate
  split <;> omega

theorem live (w n) : LiveAt dates w n := by
  intro x mode here
  have pos : 0 < x := Nat.pos_of_ne_zero fun eq => mode (eq.symm ▸ Witness.sub)
  exact .inr ⟨_,partner x pos,(sync (partner x pos).2.2.1 w n).mpr here⟩

def nature (x : Nat) (_ : W) := x

def world : World Nat where
  internalTo x z := x = z ∨ (z = 1 ∧ 0 < x ∧ side x = 0)
  canDestroy y x := 0 < x ∧ y = x+2
  expressesPower _ := True
  resists _ _ := False

def rank : PowerOrder Nat where
  less x y := (x-1)/2 < (y-1)/2
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans

def singular (x : Nat) := 0 < x

theorem ax : Destructive rank singular world.canDestroy :=
  fun x hx => ⟨x+2,by unfold singular; omega,by simp only [rank]; unfold singular at hx; omega,hx,rfl⟩

theorem start (x : Nat) : dates.present x (true,0) 0 := .inr ⟨rfl,by simp⟩

theorem forever (x n : Nat) : dates.present x (true,side x + 1) n := .inr ⟨rfl,by simp⟩

theorem cut (x) (pos : 0 < x) : cuts dates nature x (true,0) 0 1 (mate (x+2)) := by
  intro v _ here opposed z via later
  have now := (laws.transmits _ _ via.2.2.1 _ _ later).resolve_left (Nat.ne_of_gt pos)
  have foe := opposed.resolve_left (Nat.ne_of_gt (paired (x+2) (by omega)).1)
  rw [(paired (x+2) (by omega)).2.2.2] at foe
  by_cases joint : v.2 = 0
  · simp [joint] at now
  simp only [joint,ite_false] at foe now
  unfold side at foe now
  omega

theorem exercise : Exercise dates nature world where
  witness := by
    rintro _ x ⟨pos,rfl⟩
    have y := paired (x+2) (by omega)
    refine ⟨(true,0),0,1,mate (x+2),by decide,⟨fun s => Nat.ne_of_gt pos (Witness.only s),?_⟩,
      start x,start _,?_,cut _ pos,?_,?_⟩
    · intro all
      exact Bool.false_ne_true ((all (false,0) 0).resolve_left (Nat.ne_of_gt pos)).1
    · have via := partner _ y.1
      rwa [y.2.1] at via
    · intro w z edge _ _ n _ _ _ _ _
      exact ⟨(true,side z + 1),rfl,rfl,forever _ _,forever _ _⟩
    rintro a z (rfl|⟨rfl,ha,same⟩) v
    · rfl
    simp [dates,Nat.ne_of_gt ha,same,show side 1 = 0 by decide]

/-- Every link concerns a singular thing actually contributing to
its own support. III.6 supplies a contrast preserving that very
contribution at fixed nature when the challenger is absent. -/
theorem effort (x : Nat) (pos : 0 < x) :
    contributes dates x ∧
    ∃ z w v n t, Link dates x z ∧ Path (Link dates) z x ∧ n < t ∧
      dates.present (x+2) w n ∧ ¬ dates.present (x+2) v n ∧ nature x w = nature x v ∧
      Loss dates x w n t ∧ Loss dates z w n t ∧
      dates.present z v n ∧ dates.present z v t ∧ dates.present x v t := by
  let team := fun z => z = x ∨ z = mate x
  have together : supplied dates team := by
    rintro a (eq|eq) <;> subst a
    · exact ⟨_,.inr rfl,partner x pos⟩
    have link := partner _ (paired x pos).1
    rw [(paired x pos).2.1] at link
    exact ⟨_,.inl rfl,link⟩
  have needed : indispensable dates team x := by
    rintro g inside ⟨u,on⟩ all
    rcases inside u on with rfl|rfl
    · exact on
    obtain ⟨v,yes,via⟩ := all _ on
    exact (Or.resolve_right (inside v yes) via.1) ▸ yes
  obtain ⟨_,⟨z,edge,_,back,_⟩,attack⟩ := III.p6 ground powers laws exercise
    together (needed.withdrawal together (.inl rfl))
  exact ⟨⟨z,edge,back⟩,(attack (x+2) ⟨pos,rfl⟩).2.2⟩

theorem ascent :
    ∃ a b, ∃ pick : Nat → Nat, Ascent rank singular 1 a ∧ Ascent rank singular 1 b ∧
      (∀ n, world.canDestroy (a (n+1)) (a n)) ∧
      ∀ n, 2*n ≤ pick n ∧ pick n ≤ 2*n+1 ∧ b (n+1) = a (pick n+1) ∧
        rank.less (a n) (b (n+1)) ∧ externalStep dates nature world 1 a (pick n) :=
  outsiders ground laws live exercise ax (by unfold singular; decide)

/-- Every destructive ascent from 1 is forced. The second member
of every pair lies inside the original subject. Only the first
outsider is licensed to destroy that original subject. -/
theorem alternating (a : Nat → Nat) (up : Ascent rank singular 1 a)
    (step : ∀ n, world.canDestroy (a (n+1)) (a n)) (n : Nat) :
    ¬ world.internalTo (a (2*n+1)) 1 ∧ world.internalTo (a (2*n+2)) 1 ∧
    (world.canDestroy (a (n+1)) 1 ↔ n = 0) := by
  have exactRank (k) : a k = 2*k+1 := by
    induction k with
    | zero => exact up.start
    | succ k ih =>
      have next : a (k+1) = a k+2 := (step k).2
      omega
  simp [world,side,exactRank]
  omega

theorem noOutsideChain :
    ¬ ∃ a, Ascent rank singular 1 a ∧
      ∀ n, world.canDestroy (a (n+1)) (a n) ∧ ¬ world.internalTo (a (n+1)) 1 := by
  rintro ⟨a,up,all⟩
  exact (all 1).2 (alternating a up (fun n => (all n).1) 0).2.1

end Ethica.Proofs.IV.ExternalAscentTests
