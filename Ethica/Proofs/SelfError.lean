import Ethica.Proofs.Privation
import Ethica.PartIV.Appraisal

namespace Ethica.Proofs.IV.SelfError

open PartIV
variable {S O K X A W : Type} (j : II.Judgment S O Nat) (s : S)

/-- The scale concerns a self-assessment such as future ability.
A supported estimate is compatible with the report. -/
def estimate := j.interpret (j.signal s)
def possible := II.Candidates j (j.signal s)

theorem facts : possible j s (j.reality s) ∧ possible j s (estimate j s) := by
  obtain ⟨t,same,eq⟩ := j.supported s
  exact ⟨⟨s,rfl,rfl⟩,t,same.symm,eq.symm⟩

/-- Neither answer is settled by the report. Only questions about
the assessed capacity count in this comparison. -/
def openQuestion (q : Nat → Prop) :=
  ∃ u v, possible j s u ∧ possible j s v ∧ q u ∧ ¬ q v

def wrong (q : Nat → Prop) := ¬ (q (estimate j s) ↔ q (j.reality s))

theorem errorOpens {q : Nat → Prop} (bad : wrong j s q) :
    openQuestion j s q ∧ ¬ II.ClearAt j s ∧ II.CanDoubt j s := by
  obtain ⟨here,other⟩ := facts j s
  have diff : j.reality s ≠ estimate j s :=
    fun eq => bad (by rw [eq])
  have doubt : II.CanDoubt j s := ⟨_,here,diff⟩
  refine ⟨?_,fun clear => ((II.certaintyReport j s).mp clear).2.1 doubt,doubt⟩
  by_cases yes : q (estimate j s)
  · exact ⟨_,_,other,here,yes,fun also => bad (iff_of_true yes also)⟩
  · exact ⟨_,_,here,other,Classical.byContradiction fun no => bad (iff_of_false yes no),yes⟩

/-- II.35 applied to a proposed answer to a particular question.
Equal signals must fix the recorded contents. The image must actually
prompt the answer. Nothing requires all the records to be consulted. -/
theorem privation {f : I.Frame X A W} {i : II.Ideas f} (b : II.EvidenceBook i S K)
    (h : I.Ground f) (law : b.Parallel) (can : (K → Prop) → Prop)
    (prompt : X → Prop) (image : K) (shown : prompt (b.idea s image))
    (content : PartII.Determines j.signal b.about) (q : Nat → Prop) :
    let claim := fun t => q (estimate j s) ↔ q (j.reality t)
    (∀ k, b.correct s k) ∧ (b.mistaken can prompt image claim s ↔ wrong j s q) ∧
      (b.mistaken can prompt image claim s → openQuestion j s q ∧ ¬ II.ClearAt j s) := by
  intro claim
  obtain ⟨correct,criterion,_⟩ := II.exclusionReport b h law can prompt image claim s
  have gap : b.missing can claim s := by
    obtain ⟨t,same,eq⟩ := (facts j s).2
    exact b.unresolvedMissing can claim ⟨t,(content _ _ same).symm,by unfold claim; rw [eq]⟩
  have iff : b.mistaken can prompt image claim s ↔ wrong j s q :=
    criterion.trans ⟨fun bad => bad.2.1,fun bad => ⟨shown,bad,gap⟩⟩
  exact ⟨correct,iff,fun bad =>
    ⟨(errorOpens j s (iff.mp bad)).1,(errorOpens j s (iff.mp bad)).2.1⟩⟩

/-- No nonconstant yes/no question about the actual range of
abilities is settled. This includes questions about individual levels. -/
def ignorant :=
  ∀ q : Nat → Prop, (∃ u v, q (j.reality u) ∧ ¬ q (j.reality v)) → openQuestion j s q

theorem allLevels :
    ignorant j s ↔ ∀ t, possible j s (j.reality t) := by
  constructor
  · intro all t
    by_cases eq : j.reality t = j.reality s
    · rw [eq]; exact (facts j s).1
    obtain ⟨_,_,yes,_,rfl,_⟩ := all (fun n => j.reality t = n) ⟨t,s,rfl,eq⟩
    exact yes
  · rintro all q ⟨u,v,yes,no⟩
    exact ⟨_,_,all u,all v,yes,no⟩

def thresholds (cap : Nat) :=
  ∀ k, 0 < k → k ≤ cap → openQuestion j s (k ≤ ·)

theorem endpoints (cap : Nat) (pos : 0 < cap) (bound : ∀ t, j.reality t ≤ cap) :
    thresholds j s cap ↔ possible j s 0 ∧ possible j s cap := by
  constructor
  · intro all
    obtain ⟨_,v,_,low,_,lt⟩ := all 1 Nat.zero_lt_one pos
    obtain ⟨u,_,high,_,le,_⟩ := all cap pos (Nat.le_refl _)
    have limit : u ≤ cap := by
      obtain ⟨t,_,eq⟩ := high
      exact eq ▸ bound t
    rw [show v = 0 by omega] at low
    exact ⟨low,(Nat.le_antisymm limit le) ▸ high⟩
  · rintro ⟨low,high⟩ k yes le
    exact ⟨_,_,high,low,le,Nat.not_le_of_lt yes⟩

/-- A discrepancy of d units reverses exactly d threshold answers.
Index those answers starting just above the lesser assessment. -/
theorem mistakes (k : Nat) :
    wrong j s (k ≤ ·) ↔ ∃ n, n < error (estimate j s) (j.reality s) ∧
      k = min (estimate j s) (j.reality s) + n + 1 := by
  unfold wrong error
  constructor
  · intro missed
    exact ⟨k - min (estimate j s) (j.reality s) - 1,by omega,by omega⟩
  · rintro ⟨n,lt,eq⟩
    omega

/-- The unresolved thresholds occupy the whole interval between
the least and greatest compatible levels. Gaps in the evidence
inside that interval do not affect this particular comparison. -/
theorem openRange (lo hi : Nat) (low : possible j s lo) (high : possible j s hi)
    (limits : ∀ t, j.signal t = j.signal s → lo ≤ j.reality t ∧ j.reality t ≤ hi)
    (k : Nat) :
    openQuestion j s (k ≤ ·) ↔ lo < k ∧ k ≤ hi := by
  constructor
  · rintro ⟨_,_,⟨u,seen,rfl⟩,⟨v,also,rfl⟩,yes,no⟩
    exact ⟨Nat.lt_of_le_of_lt (limits _ also).1 (Nat.lt_of_not_ge no),
      Nat.le_trans yes (limits _ seen).2⟩
  · rintro ⟨above,below⟩
    exact ⟨_,_,high,low,below,Nat.not_le_of_lt above⟩

/-- Convexity relative to realized abilities. Even when two levels
fit the signal, an intermediate level can have been ruled out. -/
def noGaps := ∀ u v, possible j s u → possible j s v →
  ∀ t, u ≤ j.reality t → j.reality t ≤ v → possible j s (j.reality t)

theorem extreme (cap : Nat) (pos : 0 < cap) (bound : ∀ t, j.reality t ≤ cap)
    (maximum : error (estimate j s) (j.reality s) = cap) :
    (∀ k, 0 < k → k ≤ cap → wrong j s (k ≤ ·)) ∧ thresholds j s cap ∧
    (ignorant j s ↔ noGaps j s) := by
  have reported : estimate j s ≤ cap := by
    obtain ⟨t,_,eq⟩ := (facts j s).2
    exact eq ▸ bound t
  have bad (k : Nat) (positive : 0 < k) (below : k ≤ cap) :
      wrong j s (k ≤ ·) := by
    have := bound s
    unfold error at maximum
    change ¬ (k ≤ estimate j s ↔ k ≤ j.reality s)
    omega
  have lost : thresholds j s cap := fun k a b => (errorOpens j s (bad k a b)).1
  obtain ⟨zero,top⟩ := (endpoints j s cap pos bound).mp lost
  refine ⟨bad,lost,?_⟩
  rw [allLevels]
  exact ⟨fun all _ _ _ _ t _ _ => all t,
    fun complete t => complete 0 cap zero top t (Nat.zero_le _) (bound t)⟩

end Ethica.Proofs.IV.SelfError
