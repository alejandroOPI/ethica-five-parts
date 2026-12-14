import Ethica.Proofs.Reference

namespace Ethica.Proofs.V

variable {X A W T O D : Type} {f : I.Frame X A W} {i : II.Ideas f} {m : II.Mind i}
  (e : II.Experience m T) (profile : T → D) (old : T → O)

/-- The earlier episode registers concepts and affections together.
Later a bodily image supplies only its consciously considered causes. -/
def learning (a : X) (t : Nat) (z : X ⊕ X) :=
  t = 0 ∧ Sum.elim (refers i (study m) a)
    (love e profile old (II.Reflection e) (study m) a) z

def review (i : II.Ideas f) (b y : X) :=
  y = i.idea b ∨ ∃ x, f.cause x b ∧ y = i.idea x

def renewal (a g : X) (attention : X → X → Prop) (b : X) :=
  III.stirred (learning e profile old a) 1 (refers i (attention b) b) g

theorem renewalIff (a g : X) (attention : X → X → Prop) (b : X) :
    renewal e profile old a g attention b ↔
      love e profile old (II.Reflection e) (study m) a g ∧
        ∃ y, refers i (study m) a y ∧ refers i (attention b) b y := by
  rw [renewal,(III.featureHistory _ _ _ _).1]
  constructor
  · rintro ⟨y,_,later,_,⟨_,earlier⟩,_,felt⟩
    exact ⟨felt,y,earlier,later⟩
  · rintro ⟨felt,y,earlier,later⟩
    exact ⟨y,0,later,by decide,⟨rfl,earlier⟩,rfl,felt⟩

noncomputable def vivid (a g : X) (attention : X → X → Prop) (b : X) : Bool := by
  classical
  exact decide (renewal e profile old a g attention b)

theorem vividIff (a g : X) (attention : X → X → Prop) (b : X) :
    vivid e profile old a g attention b = true ↔ renewal e profile old a g attention b := by
  classical
  simp [vivid]

def chief {Y : Type} (cue : Y → Bool) :=
  ∀ days : List Y, ∀ rival, visits rival days ≤ visits cue days

theorem chiefIff {Y : Type} (cue : Y → Bool) :
    chief cue ↔ ∀ b, cue b = true := by
  constructor
  · intro first b
    have enough := first [b] (fun _ => true)
    cases seen : cue b with
    | true => rfl
    | false => simp [visits,seen] at enough
  · exact fun all days rival => (coverage rival cue days (fun d _ => all d)).1

theorem recallCriterion (h : I.Ground f) {a g : X} (root : I.Root f g)
    (felt : love e profile old (II.Reflection e) (study m) a g)
    (attention : X → X → Prop) :
    chief (vivid e profile old a g attention) ↔ ∀ b, refers i (attention b) b g := by
  obtain ⟨u,ru,_,_,unique,_⟩ := II.essenceReport h i
  rw [root.1.2 u ru.1.1.1] at unique
  have earlier : refers i (study m) a g := by
    obtain ⟨_,_,_,_,_,yes⟩ := felt
    exact yes
  rw [chiefIff]
  apply forall_congr'
  intro b
  rw [vividIff, renewalIff]
  constructor
  · rintro ⟨_,y,_,later⟩
    exact (unique y).mp later.2.1 ▸ later
  · intro later
    exact ⟨felt,g,earlier,later⟩

/-- Chief place is maximal frequency across lists of bodily
presentations. Other images can tie for it. -/
theorem p16 (h : I.Ground f) (p : I.Production f) (c : II.Correspondence e)
    (locality : II.Supervenes e) (remove : II.Removable e m.body)
    (observes : PartII.Determines profile (II.Reflection e))
    (keeps : PartII.Determines (II.Reflection e) old)
    (unsettled : ¬ III.knows old e.here (fun t => e.live t m.mind))
    {a : X} (event : m.event m.body a) :
    ∃ g, I.Root f g ∧ love e profile old (II.Reflection e) (study m) a g ∧
      chief (vivid e profile old a g (review i)) := by
  obtain ⟨g,root,initial⟩ :=
    p15 (U := T) e profile h p c locality remove observes old keeps unsettled ⟨a,event⟩
  obtain ⟨u,ru,all⟩ := I.p18 h p
  rw [root.1.2 u ru.1.1.1] at all
  have felt := (initial a event).1
  refine ⟨g,root,felt,(recallCriterion e profile old h root felt _).mpr (fun b => ?_)⟩
  have source : review i b (i.idea g) := Or.inr ⟨g,(all b).1,rfl⟩
  have basic : II.Basic f g := root.1.1.1.2
  refine ⟨(all b).1,basic,source,?_⟩
  by_cases same : b = g
  · subst b
    exact .stop source basic
  · exact .advance (Or.inl rfl) (h.cognition _ _ (all b).1) (Ne.symm same) (.stop source basic)

end Ethica.Proofs.V
