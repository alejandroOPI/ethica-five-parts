import Ethica.Proofs.Agency

namespace Ethica.Proofs.IV.VirtueKnowledge

open PartIII

variable {X S Act A W H Rule N T O U V : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : III.Life world S Act} (d : III.Dynamics l o N)

/-- The subject's own contribution, before interference, in every setting. -/
def profile (x : X) := d.response (d.essence x)

/-- The object of the practical judgment is what the subject does by
its own laws. The judgment itself need not be adequate or even accurate. -/
def Answers (who : T → X) (c : Option X) (j : II.Judgment T U Act) :=
  ∀ t, ∃ n, ownPower d (who t) n ∧ j.reality t = d.response n c

/-- IV.22 and III.7 identify the object of the judgment without
identifying different names for a single disposition. -/
theorem answersIff (b : III.Embodiment l o p) (who : T → X) (c : Option X)
    (j : II.Judgment T U Act) :
    Answers d who c j ↔ ∀ t, j.reality t = profile d (who t) c := by
  constructor
  · intro answers t
    obtain ⟨n, own, eq⟩ := answers t
    rw [(priorityOfEffort d b _).1, III.strivingProfile d b] at own
    exact eq.trans (congrFun own c)
  · intro eq t
    refine ⟨d.essence (who t), ?_, eq t⟩
    rw [(priorityOfEffort d b _).1, III.strivingProfile d b]

/-- IV.24 at one contribution. Apply this to a judgment about that
contribution (Answers), not an unrelated adequate idea. -/
def Virtuous (x : X) (c : Option X) (j : II.Judgment T U Act) :=
  III.Active j ∧ l.internal x (profile d x c)

/-- II.43 supplies reflection on the practical judgment. This by itself
is neither reflection on the whole profile nor an estimate of its power. -/
theorem reflective (x : X) (c : Option X) (j : II.Judgment T U Act)
    (s : T) (act : Virtuous d x c j) :
    III.Safeguard l x (profile d x c) ∧ (∀ n, II.Reflects j n s) ∧ ¬ II.CanDoubt j s := by
  obtain ⟨clear, safe⟩ := (rationalSurvival l j x _).mp act
  have certainty := (II.certaintyReport j s).mp (clear s)
  exact ⟨safe, certainty.1, certainty.2.1⟩

/-- An active subject can identify its actual response throughout
its practical information class. -/
theorem knowsContribution (b : III.Embodiment l o p) (who : T → X)
    (c : Option X) (j : II.Judgment T U Act) (s t : T) (answers : Answers d who c j)
    (same : j.signal s = j.signal t) (act : Virtuous d (who s) c j) :
    profile d (who s) c = profile d (who t) c := by
  have reflects := (reflective d _ _ _ s act).2.1
  have here : II.Accurate j s := reflects 0
  have there : II.Accurate j t := reflects 1 t same
  have eq := (answersIff d b who c j).mp answers
  rw [← eq s, ← eq t]
  exact here.symm.trans ((congrArg j.interpret same).trans there)

/-- One pair with a common practical signal and different required
responses already blocks activity. No comparison of other settings,
global injectivity, or numerical measure of ignorance is needed. -/
theorem noVirtueOfPair (b : III.Embodiment l o p) (who : T → X)
    (c : Option X) (j : II.Judgment T U Act) (s t : T) (answers : Answers d who c j)
    (same : j.signal s = j.signal t)
    (apart : profile d (who s) c ≠ profile d (who t) c) :
    ¬ Virtuous d (who s) c j :=
  fun act => apart (knowsContribution d b who c j s t answers same act)

/-- Does this particular contribution distinguish the whole disposition
among the alternatives that the subject's self-appraisal leaves open? -/
def Discloses (self : II.Judgment T O V) (who : T → X) (c : Option X) (s : T) :=
  ∀ t, self.signal s = self.signal t → profile d (who s) c = profile d (who t) c →
    profile d (who s) = profile d (who t)

/-- The power being appraised depends only on the disposition in question
within the same class of alternatives. It may be a very coarse measure. -/
def Measures (self : II.Judgment T O V) (who : T → X) (s : T) :=
  ∀ t, self.signal s = self.signal t → profile d (who s) = profile d (who t) →
    self.reality s = self.reality t

/-- IV.56, the step from local ignorance to failure to act from virtue.
Apply separately to each setting satisfying these information conditions.
The previous propositions do not imply that every setting discloses the
whole disposition. -/
theorem noVirtue (b : III.Embodiment l o p) (self : II.Judgment T O V) (who : T → X)
    (c : Option X) (j : II.Judgment T U Act) (s : T)
    (common : ∀ t, self.signal s = self.signal t → j.signal s = j.signal t)
    (answers : Answers d who c j) (discloses : Discloses d self who c s)
    (measures : Measures d self who s) (unknown : ¬ II.ClearAt self s) :
    ¬ Virtuous d (who s) c j := by
  intro act
  apply unknown
  intro t same
  apply measures t same
  apply discloses t same
  exact knowsContribution d b who c j s t answers (common t same) act

/-- If all settings are tested, ignorance rules out activity in at
least one of them even when no one setting reveals the whole profile. -/
theorem someFailure (b : III.Embodiment l o p) (self : II.Judgment T O V) (who : T → X)
    (j : Option X → II.Judgment T U Act) (s : T)
    (common : ∀ c t, self.signal s = self.signal t → (j c).signal s = (j c).signal t)
    (answers : ∀ c, Answers d who c (j c)) (measures : Measures d self who s)
    (unknown : ¬ II.ClearAt self s) :
    ∃ c, ¬ Virtuous d (who s) c (j c) := by
  apply Classical.byContradiction
  intro none
  apply unknown
  intro t same
  apply measures t same
  funext c
  apply knowsContribution d b who c (j c) s t (answers c) (common c t same)
  exact Classical.byContradiction fun fails => none ⟨c, fails⟩

end Ethica.Proofs.IV.VirtueKnowledge
