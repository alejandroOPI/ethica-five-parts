import Ethica.Proofs.AffectKinds
import Ethica.Proofs.Consequences

namespace Ethica.Proofs.III.PassionKinds

open PartII
variable {X A W B P O K D E : Type} {f : I.Frame X A W} {i : II.Ideas f}
  (c : II.Channel B P O) (r : Response f (II.Encounter B P) B K) (x y : X)

/-- The contribution made by the external body, considered apart
from the recipient. Read the originating idea's content as this body. -/
def contribution (object : B) := r.alone x y object

/-- Symmetry allows an experiment with any two external objects.
Exchange the body and the object to keep the report fixed. -/
theorem passionIff (issue : r.input x = II.Encounter.other) (hit : r.produces x y) :
    r.suffers (II.observe c) x y ↔ ∃ a b, contribution r x y a ≠ contribution r x y b := by
  constructor
  · rintro ⟨_,s,t,_,ne⟩
    exact ⟨s.other,t.other,by simpa only [Response.effect,issue,contribution] using ne⟩
  · rintro ⟨a,b,ne⟩
    refine ⟨hit,⟨b,a,c.seed,1,1⟩,⟨a,b,c.seed,1,1⟩,c.symmetric b a,?_⟩
    rw [Response.effect,Response.effect,issue]
    exact ne

variable (kind : B → D)

/-- Restrict the experiment to trials with prescribed kinds on
opposite sides. Mere passivity provides only one such contrast. -/
def contrastAt (a b : B) :=
  ∃ s t : II.Encounter B P, kind s.other = kind a ∧ kind t.other = kind b ∧
    II.observe c s = II.observe c t ∧ r.effect x y s ≠ r.effect x y t

theorem pairwise (issue : r.input x = II.Encounter.other)
    (stable : Determines kind (contribution r x y)) :
    Matching kind (contribution r x y) ↔
      ∀ a b, kind a ≠ kind b → contrastAt c r x y kind a b := by
  constructor
  · intro matchKind a b ne
    refine ⟨⟨b,a,c.seed,1,1⟩,⟨a,b,c.seed,1,1⟩,rfl,rfl,c.symmetric b a,?_⟩
    rw [Response.effect,Response.effect,issue]
    exact fun eq => ne ((matchKind a b).mp eq)
  · intro all a b
    refine ⟨fun eq => Classical.byContradiction fun ne => ?_,stable a b⟩
    obtain ⟨s,t,left,right,_,diff⟩ := all a b ne
    apply diff
    rw [Response.effect,Response.effect,issue]
    exact (stable _ _ left).trans (eq.trans (stable _ _ right).symm)

/-- In a two-kind experiment, one passive effect respecting the
classification is already enough to recover both kinds. -/
theorem binary (issue : r.input x = II.Encounter.other)
    (stable : Determines kind (contribution r x y))
    (two : ∃ u v, ∀ a, kind a = kind u ∨ kind a = kind v)
    (passive : r.suffers (II.observe c) x y) :
    Matching kind (contribution r x y) := by
  obtain ⟨u,v,all⟩ := two
  obtain ⟨a,b,ne⟩ := (passionIff c r x y issue passive.1).mp passive
  have split : contribution r x y u ≠ contribution r x y v := by
    intro eq
    have one (w) : contribution r x y w = contribution r x y v :=
      (all w).elim (fun left => (stable _ _ left).trans eq) (stable _ _)
    exact ne ((one a).trans (one b).symm)
  intro l k
  refine ⟨fun eq => ?_,stable l k⟩
  rcases all l with left | left <;> rcases all k with right | right
  · exact left.trans right.symm
  · exact (split (((stable _ _ left).symm.trans eq).trans (stable _ _ right))).elim
  · exact (split (((stable _ _ right).symm.trans eq.symm).trans (stable _ _ left))).elim
  · exact left.trans right.symm

/-- The entire family seen at a fixed recipient. -/
def profile (body object : B) :=
  r.family x ⟨body,object,c.seed,1,1⟩

/-- Under the object reading of II.25, III.1 supplies an actual
passive consequence when the outputs together recover the input.
III.3 bars action by that source only under the stronger individual
reading. Neither recovery assumption implies that an arbitrary
grouping of objects is respected. -/
theorem joint (h : I.Ground f) (p : I.Production f) (m : II.Mind i)
    (j : II.Judgment (II.Encounter B P) O B) (signal : j.signal = II.observe c)
    (issue : r.input x = II.Encounter.other) (content : j.reality = r.input x)
    (visible : I.ReadsPower p m.sees r.probe) (held : m.sees x)
    (together : Determines (r.family x) (r.input x)) :
    ¬ II.Adequate j ∧ (∃ z, r.suffers j.signal x z) ∧
    (r.readsNeeds x → ¬ ∃ z, r.acts j.signal x z) ∧
    ∀ body, Matching (id : B → B) (profile c r x body) := by
  have no : ¬ II.Adequate j := by
    rw [II.Adequate,signal,content,issue]
    exact II.otherReport c
  have result := isolatedEffects h p m r j visible held content
  refine ⟨no,result.2.2.1 together no,fun reads act =>
    no (((isolatedOrigins h p m r j visible held content).2.1 reads).mp act),?_⟩
  intro body a b
  rw [issue] at together
  exact ⟨fun eq => together ⟨body,a,c.seed,1,1⟩ ⟨body,b,c.seed,1,1⟩ eq,
    fun eq => congrArg (profile c r x body) eq⟩

/-- Compare a felt response with the isolated contribution.
For a fixed recipient the two classifications agree provided
adding that recipient's contribution neither masks nor introduces
a distinction among the outputs. -/
theorem transfer (feel : B → E) (fixed : Matching (contribution r x y) feel) :
    Matching kind feel ↔ Matching kind (contribution r x y) := by
  constructor
  · exact fun full a b => (fixed a b).symm.trans (full a b)
  · exact fun full a b => (fixed a b).trans (full a b)

end Ethica.Proofs.III.PassionKinds
