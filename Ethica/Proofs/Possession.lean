import Ethica.Proofs.FormalCause

namespace Ethica.Proofs.V

open PartIII

variable {X A W H Rule T Move N S U K : Type} {f : I.Frame X A W} {i : II.Ideas f}
  {world : World X} {l : III.Life world T Move} {o : I.Order f H Rule}
  {p : I.Production f} (d : III.Dynamics l o N) (topic : K → S → X)

/-- The scholium to V.33 distinguishes acquiring a perfection from
possessing it. Here possession includes an active judgment of one's
own power to settle the fact, even without a fresh acquisition. -/
def possesses (view : S → U) (s : S) (fact : S → Prop) :=
  III.judged view s fact ∧ III.judged view s (fun t => III.knows view t fact)

theorem possessionIff (view : S → U) (s : S) (fact : S → Prop) :
    possesses view s fact ↔ III.judged view s fact := by
  refine ⟨And.left,fun judgment => ⟨judgment,?_⟩⟩
  obtain ⟨actual,reads⟩ := (III.judgedIff _ _ _).mp judgment
  apply (III.judgedIff _ _ _).mpr
  exact ⟨fun t same => Eq.mp (reads s t same) actual,fun t u same => by
    dsimp only
    unfold III.knows
    rw [same]⟩

/-- The standing act has the very content credited in V.32. -/
def intellectualLove (g : X) (view : S → U) (k : K) (s : S) :=
  possesses view s (creditedInsight d topic g k s)

theorem loveIff (b : III.Embodiment l o p) (unique : separatesOn d topic)
    {g : X} (r : I.Root f g) (view : S → U) (k : K) :
    (∀ s, intellectualLove d topic g view k s) ↔ particular d topic view k := by
  have law := sourceLaw d b.ground p r
  unfold intellectualLove
  simp only [possessionIff,III.judgedIff]
  constructor
  · intro loves s t same
    have there := Eq.mp ((loves s).2 s t same) (loves s).1
    have agree := there.2
    unfold expression at agree
    rw [← (law _).2.2] at agree
    exact unique k s t agree
  · intro knows s
    rw [expressionIff d topic unique r.1.1] at knows
    refine ⟨⟨(law _).1,(law _).2.2⟩,fun t u same => ?_⟩
    have eq : expression d topic g t k = expression d topic g u k := knows t u same
    unfold creditedInsight
    rw [and_iff_right (law _).1,and_iff_right (law _).1,eq]

variable (mind : S → II.Mind i) (story : ∀ s, Biography (mind s))

def realizedView (w : H) (view : S → Option X → Move) :=
  ∀ s, ∃ a, o.acts w (mind s).body a ∧ view s = d.perform a

/-- Every lawful realization of the formal cause has the power
identified in V.31. Where there is also learning, the same
attribution is acquired in the transition described by V.32. -/
theorem p33 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (a : Aspects p topic) {g : X} (r : I.Root f g)
    (studies : ∀ k, representedLaw d mind story topic g (fun _ _ => True) k) :
    (∀ w, realizedView d mind w (coreView d mind)) ∧
    ∀ w view, realizedView d mind w view →
      (∀ k s, intellectualLove d topic g view k s) ∧
      ∀ {O : Type} (old : S → O) s, PartII.Determines (natures d topic) old →
        ∀ k, (∃ t, old s = old t ∧ d.essence (topic k s) ≠ d.essence (topic k t)) →
          contentment old (expression d topic g) s ∧
          III.learned old (expression d topic g) s (creditedInsight d topic g k s) ∧
          intellectualLove d topic g (expression d topic g) k s ∧
          ∀ q, III.learned old (expression d topic g) s q → III.knows view s q := by
  obtain ⟨z,rz,_,source,criterion,_⟩ := p31 d mind story topic b unique a
  rw [r.1.2 z rz.1.1.1] at source criterion
  have rule (s) := (source s).2.1.2.2.2
  constructor
  · intro w s
    obtain ⟨act,works,same⟩ := rule s w
    exact ⟨act,works,(same act works).symm⟩
  · intro w view realized
    have fixed : view = coreView d mind := by
      funext s
      obtain ⟨act,works,same⟩ := realized s
      obtain ⟨_,_,all⟩ := rule s w
      exact same.trans (all act works)
    subst view
    have understands (k) := (criterion k).1.mp (studies k)
    refine ⟨fun k => (loveIff d topic b unique r _ k).mpr (understands k).2.2.2.2,?_⟩
    intro O old s about k learning
    obtain ⟨joy,new,credit⟩ := p32 d topic b unique i a r old s about k learning
    refine ⟨joy,new,(possessionIff _ _ _).mpr credit,fun q learned t same => ?_⟩
    exact learned.1 t (funext fun j => (understands j).2.2.2.1 s t same)

/-- Interference would have to erase an actual distinction between
essences. Conversely any such loss breaks at least one attribution. -/
theorem interruption (b : III.Embodiment l o p) (unique : separatesOn d topic)
    {g : X} (r : I.Root f g) (view : S → U) (k : K) :
    (∃ s, ¬ intellectualLove d topic g view k s) ↔
    ∃ s t, view s = view t ∧ d.essence (topic k s) ≠ d.essence (topic k t) := by
  classical
  rw [← Classical.not_forall,loveIff d topic b unique r]
  unfold particular PartII.Determines
  rw [Classical.not_forall]
  apply exists_congr
  intro s
  rw [Classical.not_forall]
  exact exists_congr fun _ => Classical.not_imp

theorem p37 (b : III.Embodiment l o p) (unique : separatesOn d topic)
    (a : Aspects p topic) {g : X} (r : I.Root f g)
    (studies : ∀ k, representedLaw d mind story topic g (fun _ _ => True) k) :
    ∀ w view, realizedView d mind w view →
      ∀ {D : Type} (changed : S → D), PartII.Determines changed view →
        ¬ ∃ k s, ¬ intellectualLove d topic g changed k s := by
  rintro w view law D changed keeps ⟨k,loss⟩
  obtain ⟨s,t,same,diff⟩ := (interruption d topic b unique r changed k).mp loss
  have loves := (p33 d topic mind story b unique a r studies).2 w view law
  exact diff (((loveIff d topic b unique r view k).mp (loves.1 k)) s t (keeps s t same))

end Ethica.Proofs.V
