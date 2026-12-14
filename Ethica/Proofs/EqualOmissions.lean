import Ethica.Proofs.HighestUnderstanding

namespace Ethica.Proofs.IV.EqualOmissions

open I II II.UniversalKnowledge HighestUnderstanding

variable {X A W O K J G : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {r : CausalAccount f} {body g : X} {carrier : J → X}
  {stock : J → W → G}

/-- Every initial common notion comes from an affection of
this observer's body. II.16 puts the body among the very
requirements removed by the omission test. -/
theorem required (original : ∀ j, source o (carrier j) (stock j)) (j : J) :
    IdeaOrder f i (i.idea o.subject) (carrier j) := by
  obtain ⟨_,_,_,_,_,_,_,_,event,eq,_⟩ := original j
  rw [eq]
  simp only [IdeaOrder,i.faithful,event.subject]
  exact event.own.1

theorem bodily (root : Root f g) (original : ∀ j, source o (carrier j) (stock j)) :
    greatest i carrier stock o.subject := by
  apply (greatestIff root i carrier stock o.now o.subject).mpr
  intro u v
  funext j
  exact (j.property.2 (required original j.val)).elim

/-- Also take account of what is understood in the ideas. A
concept need not itself be another sensory episode. -/
def known (o : Observer i O) (x : X) :=
  (∃ y, o.sees y ∧ i.object y = x) ∨ ∃ a, understood o x a

def indispensable (o : Observer i O) (x : X) :=
  known o x ∧ ∀ y, known o y → y = x ∨ f.needs y x

/-- Conceptual priority across known objects singles out the
ground. Even with genuine sources, loss of deductions and
guidance alone always puts a second object at the top. -/
theorem distinguish (h : Ground f) (p : Production f) (ev : BodyEvidence o p r body K)
    (original : ∀ j, source o (carrier j) (stock j)) :
    ∃ g, Root f g ∧ known o g ∧ ¬ o.sees (i.idea g) ∧
      o.subject ≠ g ∧ greatest i carrier stock o.subject ∧
      greatest i carrier stock g ∧ ∀ x, indispensable o x ↔ x = g := by
  obtain ⟨g,root,_,_,_,every⟩ := II.p47 h p i
  obtain ⟨_,_,basic,_,_,_,absent⟩ := every ev
  have divine : known o g := .inr ⟨i.thought,(basic _ _).mpr ⟨rfl,root.1.1.2.1 _⟩⟩
  obtain ⟨_,subject,_,_,finite,_⟩ := II.byResponseProfiles o h ev.reg p ev.locality ev.readable
    ev.covered ev.realized body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have diff : o.subject ≠ g := fun eq => finite ((eq.symm.trans subject) ▸ root.1.1.1)
  have top := (greatestIff root i carrier stock o.now g).mpr (constant root i carrier stock)
  refine ⟨g,root,divine,absent,diff,bodily root original,top,fun x => ⟨?_,?_⟩⟩
  · intro test
    rcases test.2 g divine with eq | need
    · exact eq.symm
    exact root.1.1.1.2 _ need
  rintro rfl
  exact ⟨divine,fun y _ => (root.2 y).2.1⟩

end Ethica.Proofs.IV.EqualOmissions
