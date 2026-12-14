import Ethica.Proofs.AttentionSpan

namespace Ethica.Proofs.III.AttentionSpanTests

open AttentionSpan

/-- Objects 0 and 2 were seen together with feature false.
Now 0 and 1 each display that old feature and the new feature true.
Object 3 displays only the familiar feature. -/
def scene : Memory Nat Bool where
  now := 1
  history t z := t = 0 ∧ (z = .inl false ∨ z = .inr 0 ∨ z = .inr 2)
  feature x f := f = false ∨ x ≤ 1

theorem known : companion scene 0 2 :=
  ⟨by decide,0,by decide,⟨rfl,Or.inr (Or.inl rfl)⟩,rfl,Or.inr (Or.inr rfl)⟩

theorem unseen : ¬ ∃ y, companion scene 1 y := by
  rintro ⟨_,_,_,_,⟨_,eq|eq|eq⟩,_⟩ <;> cases eq

theorem freshAt {x : Nat} (small : x ≤ 1) : scene.novel x := by
  refine ⟨true,Or.inr small,?_⟩
  rintro ⟨_,_,_,eq|eq|eq⟩ <;> cases eq

theorem ordinary : scene.familiar 3 := by
  refine ⟨⟨false,Or.inl rfl⟩,?_⟩
  intro f visible
  have eq : f = false := visible.resolve_right (by decide)
  subst f
  exact ⟨2,0,by decide,by decide,⟨rfl,Or.inl rfl⟩,rfl,Or.inr (Or.inr rfl)⟩

theorem oldCue : scene.turn scene.feature 1 2 :=
  (scene.turnIff _ _ _).mpr ⟨by decide,false,0,Or.inl rfl,by decide,
    ⟨rfl,Or.inl rfl⟩,rfl,Or.inr (Or.inr rfl)⟩

def look (x k t : Nat) := if t ≤ k then x else 2

theorem step {path : Nat → Nat} {select : Nat → Bool → Prop}
    (move : (replay scene).turn (view select) (path 0) (path 1)) :
    (replay scene).run (view select) path 1 := by
  intro t lt
  rw [Nat.lt_one_iff.mp lt]
  exact ⟨fun _ => move,fun no => (no ⟨_,move⟩).elim⟩

theorem recognizes : (replay scene).run (view scene.attends) (look 0 0) 1 :=
  step (recallCompanion scene _ known)

theorem fixed (k : Nat) : (replay scene).run (view scene.attends) (look 1 k) k := by
  intro t lt
  simp only [look,Nat.le_of_lt lt,show t+1 ≤ k from lt,ite_true]
  refine ⟨?_,fun _ => trivial⟩
  rintro ⟨y,move⟩
  exact ((alternatives scene _ _ _).mp move).elim
    (fun h => (unseen ⟨y,h⟩).elim)
    (fun h => (scene.novelStill (freshAt (by decide)) ⟨y,h⟩).elim)

theorem reopened (k : Nat) :
    (replay scene).run (view scene.feature) (fun t => look 1 k (k+t)) 1 := by
  apply step
  simp only [look,Nat.add_zero,Nat.le_refl,ite_true,Nat.not_succ_le_self,ite_false]
  exact (alternatives scene _ _ _).mpr (.inr oldCue)

/-- The earlier pair is enough despite the novel feature on 0.
The comparison object can also have an old cue without leaving
until the look is opened to that cue. Both departures are observed. -/
theorem finiteLooks {k n : Nat} (positive : 0 < k) (enough : k+2 ≤ n) :
    scene.novel 0 ∧ scene.novel 1 ∧
    dwell (look 0 0) n = 1 ∧ dwell (look 1 k) n = k+1 ∧
    dwell (look 0 0) n < dwell (look 1 k) n := by
  have result := release scene positive (.inl ⟨2,known⟩) (freshAt (by simp [look])) unseen
    recognizes (fixed k) ⟨2,oldCue⟩ (reopened k) (show k+1 ≤ n by omega)
  exact ⟨freshAt (by decide),freshAt (by decide),result.2⟩

/-- The other branch of the Latin disjunction fires without any
earlier encounter with 3 as a whole. -/
theorem commonOnly :
    (¬ ∃ y, companion scene 3 y) ∧
    ∃ a : Nat → Nat, a 0 = 3 ∧ dwell a 4 < dwell (look 1 3) 4 := by
  obtain ⟨a,start,run⟩ := (replay scene).possible (view scene.attends) 3
  refine ⟨?_,a,start,?_⟩
  · rintro ⟨_,_,_,_,⟨_,eq|eq|eq⟩,_⟩ <;> cases eq
  · exact (longer scene (by decide : 0 < 3) (.inr (start.symm ▸ ordinary))
      (freshAt (by decide)) unseen (run 1) (fixed 3)).2.2.2

/-- Keep novelty priority but replace 1 by 0 as the novel object.
An old companion then suffices to defeat the strict comparison with
the very same familiar object 3, for every positive horizon. -/
theorem recognizedNovel {k : Nat} (positive : 0 < k) :
    scene.familiar 3 ∧ scene.novel 0 ∧
    ∃ a b : Nat → Nat, a 0 = 3 ∧ b 0 = 0 ∧
      (replay scene).run (view scene.attends) a k ∧
      (replay scene).run (view scene.attends) b k ∧
      ¬ dwell a (k+1) < dwell b (k+1) := by
  obtain ⟨a,start,run⟩ := (replay scene).possible (view scene.attends) 3
  obtain ⟨b,init,focus⟩ := (replay scene).possible (view scene.attends) 0
  refine ⟨ordinary,freshAt (by decide),a,b,start,init,run k,focus k,?_⟩
  have old : scene.familiar (a 0) := by rw [start]; exact ordinary
  have new : scene.novel (b 0) := by rw [init]; exact freshAt (by decide)
  intro longerLook
  exact (longerIff scene positive (.inr old) new (run 1) (focus k)).mp longerLook
    ⟨2,by rw [init]; exact known⟩

/-- Drop novelty priority on the right. Both looks end at the
same time despite the unseen feature and absent companion. -/
theorem tie {n : Nat} (positive : 0 < n) :
    scene.novel 1 ∧ (¬ ∃ y, companion scene 1 y) ∧
    (replay scene).run (view scene.feature) (look 1 0) 1 ∧
    dwell (look 1 0) n = dwell (look 0 0) n := by
  have one (x : Nat) (other : x ≠ 2) : dwell (look x 0) n = 1 :=
    exitAt (fun t lt => by rw [Nat.lt_one_iff.mp lt]) (Ne.symm other) positive
  exact ⟨freshAt (by decide),unseen,step ((alternatives scene _ _ _).mpr (.inr oldCue)),
    (one 1 (by decide)).trans (one 0 (by decide)).symm⟩

end Ethica.Proofs.III.AttentionSpanTests
