import Ethica.Proofs.TemporalAffects

namespace Ethica.Proofs.III.Omen

open PartIII Affect

variable {F S O V : Type}

/-- A probe supplies a set of marks. The earlier association records a
relative date, a possible outcome and the affect experienced with it.
Different occasions can carry different intensities for one outcome. -/
abbrev History (F V : Type) := Nat → F ⊕ (Int × V × Affect) → Prop

def felt (hope : Bool) (a : Affect) := if hope then 0 < a.joy else 0 < a.pain

variable (h : History F V) (n : Nat) (image : F → Prop)
  (j : II.Judgment S O V) (s : S) (date : Int) (hope : Bool)

def live (v : V) := II.Candidates j (j.signal s) v

/-- III.18 scholium 2. Instability is read as a rival outcome
compatible with the same evidence. This does not assign that rival
an affect, or presume that a second association exists. -/
def unsettled (v : V) (a : Affect) :=
  date ≠ 0 ∧ felt hope a ∧ stirred h n image (date,v,a) ∧
    live j s v ∧ ∃ w, live j s w ∧ w ≠ v

def anticipates := ∃ v a, unsettled h n image j s date hope v a

def source (c : F) := ∃ t v a, t < n ∧ h t (.inl c) ∧ h t (.inr (date,v,a)) ∧
  live j s v ∧ felt hope a

theorem rival (v : V) (possible : live j s v) :
    (∃ w, live j s w ∧ w ≠ v) ↔ II.CanDoubt j s := by
  have either (x y z : V) (a : live j s x) (b : live j s y) (ne : x ≠ y) :
      ∃ w, live j s w ∧ w ≠ z := by
    by_cases eq : y = z
    · exact ⟨x,a,eq ▸ ne⟩
    · exact ⟨y,b,eq⟩
  obtain ⟨t,same,answers⟩ := j.supported s
  have chosen : live j s (j.interpret (j.signal s)) := ⟨t,same.symm,answers.symm⟩
  exact ⟨fun ⟨w,ok,ne⟩ => either _ _ _ ok possible ne,
    fun ⟨w,ok,ne⟩ => either _ _ _ ok chosen ne⟩

/-- Classify all the incidental causes available in this history,
including ones associated with different outcomes of the same sign. -/
theorem anticipatesIff :
    anticipates h n image j s date hope ↔ date ≠ 0 ∧ II.CanDoubt j s ∧
      ∃ c, image c ∧ source h n j s date hope c := by
  constructor
  · rintro ⟨v,a,time,sign,hit,possible,other⟩
    obtain ⟨c,t,seen,past,mark,pair⟩ := (featureHistory _ _ _ _).1.mp hit
    exact ⟨time,(rival _ _ _ possible).mp other,c,seen,t,v,a,past,mark,pair,possible,sign⟩
  · rintro ⟨time,doubt,c,seen,t,v,a,past,mark,pair,possible,sign⟩
    exact ⟨v,a,time,sign,(featureHistory _ _ _ _).1.mpr ⟨c,t,seen,past,mark,pair⟩,
      possible,(rival _ _ _ possible).mpr doubt⟩

def matters (x : F) :=
  anticipates h n image j s date hope ∧
  ¬ anticipates h n (fun y => image y ∧ y ≠ x) j s date hope

/-- Remove one mark and test the whole response. Even a different
outcome can render this mark dispensable. -/
theorem mattersIff (x : F) :
    matters h n image j s date hope x ↔
      date ≠ 0 ∧ II.CanDoubt j s ∧ image x ∧ source h n j s date hope x ∧
      ∀ y, image y → source h n j s date hope y → y = x := by
  unfold matters
  rw [anticipatesIff,anticipatesIff]
  constructor
  · rintro ⟨⟨time,doubt,c,seen,hit⟩,no⟩
    have only : ∀ y, image y → source h n j s date hope y → y = x :=
      fun y active fromY => Classical.byContradiction fun ne =>
        no ⟨time,doubt,y,⟨active,ne⟩,fromY⟩
    obtain rfl := only c seen hit
    exact ⟨time,doubt,seen,hit,only⟩
  · rintro ⟨time,doubt,seen,hit,only⟩
    exact ⟨⟨time,doubt,x,seen,hit⟩,fun ⟨_,_,y,⟨active,ne⟩,other⟩ => ne (only y active other)⟩

/-- The existential claim of III.50 works for any given possible
outcome and any intensity of the requested sign. -/
theorem anyMark (x : F) (v : V) (a : Affect) :
    (∃ past : History F V, unsettled past 1 (· = x) j s date hope v a ∧
      matters past 1 (· = x) j s date hope x ∧
      ¬ probe past 1 (· = x) 1 (.inr (date,v,a))) ↔
    date ≠ 0 ∧ felt hope a ∧ live j s v ∧ II.CanDoubt j s := by
  constructor
  · rintro ⟨_,⟨time,sign,_,possible,other⟩,_⟩
    exact ⟨time,sign,possible,(rival j s v possible).mp other⟩
  · rintro ⟨time,sign,possible,doubt⟩
    obtain ⟨past,yes,_,indirect⟩ := arbitraryCue x (date,v,a)
    have hit : unsettled past 1 (· = x) j s date hope v a :=
      ⟨time,sign,yes,possible,(rival _ _ _ possible).mpr doubt⟩
    refine ⟨past,hit,⟨⟨v,a,hit⟩,?_⟩,indirect⟩
    rintro ⟨_,_,_,_,again,_⟩
    obtain ⟨_,_,⟨eq,ne⟩,_⟩ := (featureHistory _ _ _ _).1.mp again
    exact ne eq

variable {P : Type} (next : II.Judgment S P V)

/-- With fixed marks, a remembered episode survives an update
exactly when its outcome remains possible and doubt persists. -/
theorem survives {v : V} {a : Affect} (old : unsettled h n image j s date hope v a)
    {m : Nat} (later : n ≤ m) :
    unsettled h m image next s date hope v a ↔ live next s v ∧ II.CanDoubt next s := by
  obtain ⟨c,t,seen,past,pair⟩ := (featureHistory _ _ _ _).1.mp old.2.2.1
  constructor
  · rintro ⟨_,_,_,possible,other⟩
    exact ⟨possible,(rival _ _ _ possible).mp other⟩
  · rintro ⟨possible,doubt⟩
    exact ⟨old.1,old.2.1,(featureHistory _ _ _ _).1.mpr
      ⟨c,t,seen,Nat.lt_of_lt_of_le past later,pair⟩,possible,(rival _ _ _ possible).mpr doubt⟩

/-- III.18 scholium 2 and II.43. Once evidence settles the matter
the old feeling may still be recalled. Only the actual outcome is
still compatible with the new evidence. -/
theorem settled {v : V} {a : Affect} (old : unsettled h n image j s date hope v a)
    {m : Nat} (later : n ≤ m) (clear : II.ClearAt next s) :
    stirred h m image (date,v,a) ∧ (live next s v ↔ v = next.reality s) ∧
    ∀ sign, ¬ anticipates h m image next s date sign := by
  obtain ⟨c,t,seen,past,pair⟩ := (featureHistory _ _ _ _).1.mp old.2.2.1
  have known := (II.certaintyReport next s).mp clear
  have right := (known.2.2 (next.reality s)).mp ⟨s,rfl,rfl⟩
  exact ⟨(featureHistory _ _ _ _).1.mpr ⟨c,t,seen,Nat.lt_of_lt_of_le past later,pair⟩,
    (known.2.2 v).trans (by rw [right]),fun _ yes =>
      known.2.1 ((anticipatesIff _ _ _ _ _ _ _).mp yes).2.1⟩

/-- With the underlying outcomes unchanged, finer evidence alone
cannot introduce an anticipation of either sign. If it appears, at
least one of its supporting pairs was learned since the old probe. -/
theorem newPair (fixed : ∀ t, next.reality t = j.reality t)
    (finer : ∀ t, next.signal t = next.signal s → j.signal t = j.signal s)
    {m : Nat} (old : ¬ anticipates h n image j s date hope)
    (now : anticipates h m image next s date hope) :
    ∃ c t v a, image c ∧ n ≤ t ∧ t < m ∧ h t (.inl c) ∧ h t (.inr (date,v,a)) ∧
      live next s v ∧ felt hope a := by
  obtain ⟨v,a,time,sign,hit,possible,w,other,ne⟩ := now
  obtain ⟨c,t,seen,lt,pair⟩ := (featureHistory _ _ _ _).1.mp hit
  have earlier : ∀ x, live next s x → live j s x :=
    fun _ ⟨u,same,real⟩ => ⟨u,finer _ same,(fixed u).symm.trans real⟩
  refine ⟨c,t,v,a,seen,?_,lt,pair.1,pair.2,possible,sign⟩
  exact Nat.le_of_not_gt fun past => old ⟨v,a,time,sign,
    (featureHistory _ _ _ _).1.mpr ⟨c,t,seen,past,pair⟩,earlier _ possible,w,earlier _ other,ne⟩

/-- A sufficient bridge for the scholium's companion affect. Rival
possibilities must also be represented in the affective history.
The second sign may be evoked by a different mark in the image. -/
theorem companion {v : V} {a : Affect}
    (first : unsettled h n image j s date hope v a)
    (opposed : ∀ w, live j s w → w ≠ v → ∃ c t b,
      image c ∧ t < n ∧ h t (.inl c) ∧ h t (.inr (date,w,b)) ∧ felt (!hope) b) :
    anticipates h n image j s date (!hope) := by
  obtain ⟨w,possible,ne⟩ := first.2.2.2.2
  obtain ⟨c,t,b,active,past,mark,link,sign⟩ := opposed w possible ne
  exact ⟨w,b,first.1,sign,(featureHistory _ _ _ _).1.mpr ⟨c,t,active,past,mark,link⟩,
    possible,v,first.2.2.2.1,Ne.symm ne⟩

end Ethica.Proofs.III.Omen
