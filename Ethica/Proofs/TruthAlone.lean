import Ethica.Proofs.PositiveContent
import Ethica.Proofs.Images
import Ethica.Proofs.ExternalDestruction

namespace Ethica.Proofs.IV

open I II III.ExternalDestruction II.Referral II.FullAccount II.EncounterJudgment

variable {X A W N D K : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {nature : X → W → N} {z : X} {w : W}
  {now later : Nat}

namespace TruthAlone

/-- What qualities are present among the currently occurring modes
of thought? This forgets the number, the names and the order of
the bearers. The quality can itself be arbitrarily informative. -/
def qualities (i : Ideas f) (q : Scope f Nat) (now : Nat) (obs : X → D)
    (w : W) (d : D) :=
  ∃ y, q.present y w now ∧ i.aspect y = i.thought ∧ ¬ Substance f y ∧ obs y = d

def truth (i : Ideas f) (y : X) := Agreement i y (i.object y)

/-- A test on the qualities present rules out all later suppliers
of z whenever z is initially present with the given nature. No
single adequate cause or substitutability of causes is required. -/
def removes (i : Ideas f) (q : Scope f Nat) (nature : X → W → N) (z : X)
    (w : W) (now later : Nat) (obs : X → D) :=
  ∃ test : (D → Prop) → Prop, test (qualities i q now obs w) ∧
    ∀ v, nature z w = nature z v → q.present z v now → test (qualities i q now obs v) →
      ∀ y, Link q y z → ¬ q.present y v later

/-- The exact condition for failure of *every* test on these
qualities. The comparison history agrees on the entire record. -/
theorem criterion (h : Ground f) (law : DatedLaws q) (live : ∀ v, LiveAt q v later)
    (mode : ModeWithGap q z) (obs : X → D) :
    ¬ removes i q nature z w now later obs ↔
      ∃ v, nature z w = nature z v ∧ q.present z v now ∧ q.present z v later ∧
        qualities i q now obs w = qualities i q now obs v := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    refine no ⟨(qualities i q now obs w = ·),rfl,?_⟩
    intro v same here matchObs y edge on
    exact none ⟨v,same,here,law.transmits _ _ edge.2.2.1 v later on,matchObs⟩
  rintro ⟨v,same,here,late,eq⟩ ⟨test,hit,block⟩
  obtain ⟨chain,start,on,steps,_⟩ := I.regressFromOrigin h q law (live v) mode late
  have edge := (steps 0).2
  rw [start] at edge
  exact block v same here (eq ▸ hit) _ edge (on 1)

/-- III.4 produces a comparison preserving even the nature of
one supplier. A successful test must distinguish this comparison. -/
theorem contrast (h : Ground f) (law : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q z) (loss : Loss q z w now later) (le : now ≤ later)
    (step : ∀ u y, Link q y z → q.present y u now → renews q nature z y u now) :
    ∃ y v, Link q y z ∧ q.present y w now ∧ ¬ q.present y w later ∧
      nature z w = nature z v ∧ nature y w = nature y v ∧
      q.present z v now ∧ q.present z v later ∧
      ∀ obs : X → D, removes i q nature z w now later obs →
        qualities i q now obs w ≠ qualities i q now obs v := by
  obtain ⟨⟨y,v,edge,on,off,_,same,fixed,early,_,late,_⟩,_⟩ :=
    III.p4 h law (live w now) mode.1 loss le (step w)
  have here := law.transmits _ _ edge.2.2.1 v now early
  exact ⟨y,v,edge,on,off,same,fixed,here,late,fun obs removed eq =>
    (criterion h law (fun u => live u later) mode obs).mpr ⟨v,same,here,late,eq⟩ removed⟩

/-- Even when other thoughts come and go, any one present mode
fills the record of truth values by itself. -/
theorem unchanged (h : Ground f) (analysis : FiniteAnalysis f (fun _ => True))
    (mental : i.aspect z = i.thought) (mode : ¬ Substance f z) (here : q.present z w now) :
    qualities i q now (truth i) w = (· = True) := by
  obtain ⟨_,_,all⟩ := II.p32 h i analysis
  funext d
  apply propext
  constructor
  · rintro ⟨y,_,_,_,rfl⟩
    exact eq_true (all y).2.1
  rintro rfl
  exact ⟨z,here,mental,mode,eq_true (all z).2.1⟩

theorem protectedMode (h : Ground f) (analysis : FiniteAnalysis f (fun _ => True))
    (law : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mental : i.aspect z = i.thought) (mode : ModeWithGap q z)
    (here : q.present z w now) (le : now ≤ later)
    (step : ∀ u y, Link q y z → q.present y u now → renews q nature z y u now) :
    ¬ removes i q nature z w now later (truth i) := by
  intro removal
  have loss : Loss q z w now later := ⟨here,fun laterOn =>
    (criterion h law (fun u => live u later) mode _).mpr ⟨w,rfl,here,laterOn,rfl⟩ removal⟩
  obtain ⟨_,_,_,_,_,_,_,early,_,distinguishes⟩ :=
    contrast (i := i) (D := Prop) h law live mode loss le step
  exact distinguishes _ removal ((unchanged h analysis mental mode.1 here).trans
    (unchanged h analysis mental mode.1 early).symm)

/-- When the error concerns the continuation of the mode, an
actual correction must distinguish a longer history. The whole
truth record in that comparison is unchanged. -/
theorem measurement (b : EvidenceBook i W K) (can more : (K → Prop) → Prop)
    (h : Ground f) (fit : Fit b more w) (law : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mental : i.aspect z = i.thought) (mode : ModeWithGap q z)
    (here : q.present z w now) (le : now ≤ later)
    (step : ∀ u y, Link q y z → q.present y u now → renews q nature z y u now)
    {prompt : X → Prop} {image : K}
    (error : b.mistaken can prompt image (fun u => q.present z u later) w)
    (corrected : b.excluded more (fun u => q.present z u later) w) :
    ∃ v stock k, nature z w = nature z v ∧ q.present z v now ∧ q.present z v later ∧
      qualities i q now (truth i) w = qualities i q now (truth i) v ∧
      more stock ∧ ¬ can stock ∧ stock k ∧ b.about w k ≠ b.about v k := by
  obtain ⟨v,same,early,late,eq⟩ :=
    (criterion h law (fun u => live u later) mode (truth i)).mp
      (protectedMode h fit.analysis law live mental mode here le step)
  obtain ⟨stock,use,no⟩ := corrected
  have newStock : ¬ can stock := fun old => error.1.2 ⟨stock,old,no⟩
  have ok := consulted b more w h fit stock use
  apply Classical.byContradiction
  intro none
  exact no v (fun k seen => (ok k seen).trans (Classical.byContradiction fun diff =>
    none ⟨v,stock,k,same,early,late,eq,use,newStock,seen,diff⟩)) late

open Imagery BodilyDispositions

/-- IV.1S. A report against x enters the exclusion relation when
its force exceeds that of the representation. This interpretation
of strength is additional to II.17. While all the marks still
occur, compare the report to the image even if other events occur. -/
def overcomes (against : X → X → Prop) (force : X → Nat) (z x : X) :=
  against z x ∧ force x < force z

theorem report {V : Type} {o : Observer i V} (d : Trials o Nat)
    {r : CausalAccount f} {body x e : X} {marks : X → K → Prop}
    (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date now body x e) (le : now ≤ later)
    (marked : ∃ k, marks e k) (cover : covered d body marks e later)
    (against : X → X → Prop) (force : X → Nat) :
    ¬ presents d body marks (overcomes against force) now e later x ↔
      ∃ y, d.event later body y ∧ (d.during later).sees (i.idea y) ∧
        against y x ∧ force x < force y := by
  constructor
  · intro gone
    apply Classical.byContradiction
    intro none
    have clear : ¬ veto d body (overcomes against force) later x :=
      fun ⟨y,on,block⟩ => none ⟨y,on,d.represented h reg _ _ on,block⟩
    exact gone ((II.p17 d h reg hit (.inr rfl) marked le clear).mpr cover)
  rintro ⟨y,on,_,block⟩
  exact defeated d h reg ⟨y,on,block⟩

end TruthAlone

open TruthAlone

/-- IV.1. Apply the argument to every positive mode in the
explanatory content of the mistaken presentation, including
predecessors. Mistake is local to a question and an available
stock. The exclusion concerns sufficiency for loss, not survival. -/
theorem p1 (b : EvidenceBook i W K) (can : (K → Prop) → Prop)
    (h : Ground f) (fit : Fit b can w) (law : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (nature : X → W → N) (le : now ≤ later)
    {prompt : X → Prop} {image : K} {claim : W → Prop}
    (error : b.mistaken can prompt image claim w)
    (available : ∃ stock, can stock ∧ stock image)
    (mental : i.aspect (b.idea w image) = i.thought)
    (mode : ¬ Substance f (b.idea w image)) :
    Agreement i (b.idea w image) (b.about w image) ∧
    ¬ feature b can w claim ∧ b.missing can claim w ∧
    ∀ z, Positive i z (b.about w image) →
      Exhibits i (i.idea (b.about w image)) z ∧ truth i z ∧
      ¬ ForcesError i (fun y u => y = i.idea u) (Agreement i) z (b.about w image) ∧
      (ModeWithGap q z → q.present z w now →
        (∀ u y, Link q y z → q.present y u now → renews q nature z y u now) →
        ¬ removes i q nature z w now later (truth i)) := by
  obtain ⟨⟨_,_,_,_,same,_⟩,_,gap⟩ := II.byPromptedJudgment b can w h fit prompt image claim available mental mode
  obtain ⟨_,_,all⟩ := II.p33 h i fit.analysis
  refine ⟨same,(gap error).1,(gap error).2,?_⟩
  intro z pos
  obtain ⟨_,_,agrees,present⟩ := all z pos.1 pos.2.1
  obtain ⟨shown,_,no⟩ := present _ pos.2.2
  exact ⟨shown,agrees,no,fun finite here step =>
    protectedMode h fit.analysis law live pos.1 finite here le step⟩

end Ethica.Proofs.IV
