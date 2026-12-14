import Ethica.Proofs.HinderingImage

namespace Ethica.Proofs.III.UntilExcluded

open I II Imagery ImaginedAffection BodilyDispositions PowerVariation HelpfulImage HinderingImage

variable {X A W K V S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body x e a u : X}
  {marks : X → K → Prop} {excludes : X → X → Prop} {t n m c : Nat}
  {before : Trials o S} {panel : X → Prop}

/-- On each transition out of a date at which the image is
present, enough carriers survive or enter to keep every original
mark. There is no requirement to renew an already lost image. -/
def keep (body : X) (marks : X → K → Prop) (excludes : X → X → Prop)
    (t : Nat) (e : X) (n m : Nat) (x : X) (b : Balance d body marks) :=
  ∀ j, n ≤ j → j < m → presents d body marks excludes t e j x →
    ∀ k, marks e k → b.outgoing j k < b.count j k + b.incoming j k

/-- A first break is witnessed by a perceived affection. The
image can recur later, so the alternative concerns the whole
interval rather than its final date alone. -/
theorem interval (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (b : Balance d body marks)
    (here : presents d body marks excludes t e n x)
    (retained : keep d body marks excludes t e n m x b) (le : n ≤ m) :
    (∀ j, n ≤ j → j ≤ m → presents d body marks excludes t e j x) ∨
    ∃ j z, n ≤ j ∧ j < m ∧
      (∀ l, n ≤ l → l ≤ j → presents d body marks excludes t e l x) ∧
      d.event (j+1) body z ∧ (d.during (j+1)).sees (i.idea z) ∧ excludes z x := by
  induction le with
  | refl =>
    exact .inl fun j after before => (Nat.le_antisymm after before) ▸ here
  | @step k prior ih =>
    rcases ih (fun j early late => retained j early (Nat.lt_succ_of_lt late)) with
      all|⟨j,z,first,last,rest⟩
    · have current := all k prior (Nat.le_refl _)
      by_cases later : presents d body marks excludes t e (k+1) x
      · left
        intro j early late
        rcases Nat.eq_or_lt_of_le late with rfl|lt
        · exact later
        · exact all _ early (Nat.le_of_lt_succ lt)
      obtain ⟨z,ev,stop⟩ := (ImageCessation.firstBreak d h reg hit b current
        (retained k prior (Nat.lt_succ_self _) current)).mp later
      exact .inr ⟨k,z,prior,Nat.lt_succ_self _,all,ev,d.represented h reg _ _ ev,stop⟩
    · exact .inr ⟨j,z,first,Nat.lt_succ_of_lt last,rest⟩

theorem persistsIff (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (b : Balance d body marks)
    (here : presents d body marks excludes t e n x)
    (retained : keep d body marks excludes t e n m x b) (le : n ≤ m) :
    (∀ j, n ≤ j → j ≤ m → presents d body marks excludes t e j x) ↔
    ∀ j, n < j → j ≤ m → ¬ veto d body excludes j x := by
  refine ⟨fun all j early late stop => defeated d h reg stop
    (all j (Nat.le_of_lt early) late),fun clear => ?_⟩
  rcases interval d h reg hit b here retained le with all|⟨j,z,first,last,_,ev,_,stop⟩
  · exact all
  · exact (clear (j+1) (Nat.lt_succ_of_le first) last ⟨z,ev,stop⟩).elim

/-- Bound the budget from above and the demands of a carrier
and of at least one input of every route from below. Neither
carrier identities nor suppliers have to persist. -/
def limited (budget : Resource r o.subject a) (n m : Nat) (x : X) :=
  ∃ ceiling load price : Nat, ceiling < load + price ∧
    (∀ j, n ≤ j → j ≤ m → budget.limit (d.date j) ≤ ceiling) ∧
    (∀ j, n ≤ j → j ≤ m → ∀ z, d.event j o.subject z →
      IncludesNature f z x → load ≤ budget.load z) ∧
    ∀ req, r.rule a req → ∃ y, req y ∧ price ≤ budget.cost y

variable {budget : Resource r o.subject a}

theorem competition (bound : limited d budget n m x) (early : n ≤ c) (late : c ≤ m) :
    competes d budget c x := by
  obtain ⟨_,_,_,over,cap,load,cost⟩ := bound
  intro z event involved req law
  obtain ⟨y,part,price⟩ := cost req law
  exact ⟨y,part,Nat.lt_of_le_of_lt (cap c early late)
    (Nat.lt_of_lt_of_le over (Nat.add_le_add (load c early late z event involved) price))⟩

/-- Apply III.11 at any selected date before the first veto.
Only that day's comparison with the baseline needs to be controlled. -/
theorem blocked (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date t o.subject x e)
    (b : Balance d o.subject (signature i))
    (here : presents d o.subject (signature i) excludes t e n x)
    (retained : keep d o.subject (signature i) excludes t e n m x b)
    (early : n ≤ c) (late : c ≤ m)
    (clear : ∀ j, n < j → j ≤ c → ¬ veto d o.subject excludes j x)
    (detect : DetectsOmissions d o.subject c) (analysis : FiniteAnalysis f (d.event c o.subject))
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d c) r panel)
    (old : bodily before r panel a) (same : control (atTime d c) before r panel u)
    (bound : limited d budget n m x) :
    presents d o.subject (signature i) excludes t e c x ∧
    Constraint d before r panel c x a u := by
  have stays := (persistsIff d h reg hit b here
    (fun j start finish => retained j start (Nat.lt_of_lt_of_le finish late)) early).mpr clear
  have image := stays c early (Nat.le_refl _)
  exact ⟨image,constraint d h reg image detect analysis need base now old same
    (competition d bound early late)⟩

/-- With unchanged pressure at recovery, even the first veto day
is too early. The surviving marks still occupy their carriers then. -/
theorem markRecovery (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date t o.subject x e) (b : Balance d o.subject marks)
    (here : presents d o.subject marks excludes t e n x)
    (retained : keep d o.subject marks excludes t e n c x b) (le : n ≤ c)
    (tight : competesForMark d budget marks e c)
    (back : f.holds (d.date c) a ∨ f.holds (d.date c) (i.idea a)) :
    ∃ j z, n < j ∧ j < c ∧ d.event j o.subject z ∧
      (d.during j).sees (i.idea z) ∧ excludes z x := by
  have impossible (cover : covered d o.subject marks e c) : False := by
    have off := barrier d h reg cover tight
    exact back.elim off.1 off.2
  rcases interval d h reg hit b here retained le with all|⟨j,z,first,last,prior,ev,seen,stop⟩
  · exact (impossible (coverOfImage d (all c le (Nat.le_refl _)))).elim
  refine ⟨j+1,z,Nat.lt_succ_of_le first,?_,ev,seen,stop⟩
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ c from last) with eq|lt
  · subst c
    apply False.elim
    apply impossible
    intro k key
    apply (b.visible _ _).mpr
    have positive := retained j first last (prior j first (Nat.le_refl _)) k key
    have book := b.book j k
    omega
  · exact lt

/-- If the bodily result or its thought returns, identify an
earlier or concurrent excluder. Competition need only be checked
in the case that the endpoint is free of a veto. -/
theorem recovery (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date t o.subject x e)
    (b : Balance d o.subject (signature i))
    (here : presents d o.subject (signature i) excludes t e n x)
    (retained : keep d o.subject (signature i) excludes t e n c x b)
    (le : n ≤ c)
    (detect : DetectsOmissions d o.subject c) (analysis : FiniteAnalysis f (d.event c o.subject))
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d c) r panel)
    (old : bodily before r panel a) (same : control (atTime d c) before r panel u)
    (tight : ¬ veto d o.subject excludes c x → competes d budget c x)
    (back : bodily (atTime d c) r panel a ∨ thinking (atTime d c) r panel (i.idea a)) :
    ∃ j z, n < j ∧ j ≤ c ∧ d.event j o.subject z ∧
      (d.during j).sees (i.idea z) ∧ excludes z x := by
  rcases interval d h reg hit b here retained le with all|⟨j,z,first,last,_,ev,seen,stop⟩
  · have image := all c le (Nat.le_refl _)
    have loss := constraint d h reg image detect analysis need base now old same
      (tight fun stop => defeated d h reg stop image)
    exact (back.elim loss.2.1.2 loss.2.2.1.2).elim
  · exact ⟨j+1,z,Nat.lt_succ_of_le first,last,ev,seen,stop⟩

/-- If competition continues even at the date of recovery,
the first veto must be strictly earlier. At that break every
mark still has a carrier, by the last protected transition. -/
theorem earlierVeto (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date t o.subject x e)
    (b : Balance d o.subject (signature i))
    (here : presents d o.subject (signature i) excludes t e n x)
    (retained : keep d o.subject (signature i) excludes t e n c x b)
    (le : n ≤ c)
    (detect : DetectsOmissions d o.subject c) (analysis : FiniteAnalysis f (d.event c o.subject))
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d c) r panel)
    (old : bodily before r panel a) (same : control (atTime d c) before r panel u)
    (tight : competes d budget c x)
    (back : bodily (atTime d c) r panel a ∨ thinking (atTime d c) r panel (i.idea a)) :
    ∃ j z, n < j ∧ j < c ∧ d.event j o.subject z ∧
      (d.during j).sees (i.idea z) ∧ excludes z x := by
  have impossible (loss : Constraint d before r panel c x a u) :=
    back.elim loss.2.1.2 loss.2.2.1.2
  rcases interval d h reg hit b here retained le with all|⟨j,z,first,last,prior,ev,seen,stop⟩
  · exact (impossible (constraint d h reg (all c le (Nat.le_refl _)) detect analysis need
      base now old same tight)).elim
  refine ⟨j+1,z,Nat.lt_succ_of_le first,?_,ev,seen,stop⟩
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ c from last) with eq|lt
  · subst c
    have prev := prior j first (Nat.le_refl _)
    exact (impossible (afterVeto d h reg hit prev b (retained j first last prev)
      ⟨z,ev,stop⟩ detect analysis need base now old same tight).2.2).elim
  · exact lt

end Ethica.Proofs.III.UntilExcluded
