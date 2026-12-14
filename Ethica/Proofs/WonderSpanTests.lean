import Ethica.Proofs.WonderSpan
import Ethica.Proofs.WonderTests

namespace Ethica.Proofs.III.WonderSpanTests

open AttentionSpan AccidentalAffectTests Wonder WonderTests

theorem newMark : ∀ z, focused.focus z → focused.singular z := by
  rintro _ (⟨_,rfl⟩|⟨bad,_⟩)
  · exact unknown false
  contradiction

theorem decays (k) : WonderSpan.fades (old k) := by
  intro j high
  have lt : j < k := by
    apply Classical.byContradiction
    intro no
    simp [old,grip,no] at high
  exact ⟨k,lt,by simp [old,grip,lt]⟩

/-- The first instant of recall is fixed. Every delay can still
occur, even under eventual decay of the familiar object's hold. -/
theorem cutoff (k) :
    ∀ p q, (old k).run p → focused.run q → ∀ n,
      dwell p n = min n (k+1) ∧ dwell q n = n ∧
        (dwell p n < dwell q n ↔ k+1 < n) := by
  obtain ⟨t,_,all⟩ := WonderSpan.eventual (old k) focused ground reg
    (familiar k) (decays k) (fun _ _ => Nat.zero_lt_one) newMark
  obtain ⟨p,pp⟩ := (old k).possible
  obtain ⟨q,qq⟩ := focused.possible
  have early := (all p q pp qq (t+k+1)).1
  have late := (delayed k (t+k+1) (by omega)).2.2.2 p pp
  have eq : t = k := by omega
  exact eq ▸ all

/-- Existence of a threshold for each trial gives no single
finite observation window distinguishing all pairs. -/
theorem noUniform (window : Nat) :
    ∃ l : Trial, l.familiar ∧ WonderSpan.fades l ∧
      (∀ y, l.suggests y → 0 < l.pull y) ∧
      ∃ p q, l.run p ∧ focused.run q ∧ dwell p window = dwell q window ∧
        dwell p (window+2) < dwell q (window+2) := by
  obtain ⟨p,pp⟩ := (old window).possible
  obtain ⟨q,qq⟩ := focused.possible
  obtain ⟨a,b,_⟩ := cutoff window p q pp qq window
  exact ⟨old window,familiar _,decays _,fun _ _ => Nat.zero_lt_one,
    p,q,pp,qq,by omega,(cutoff window p q pp qq _).2.2.mpr (Nat.lt_succ_self _)⟩

/-- A genuinely new mark is present but a second cue takes
priority immediately. The unfamiliar visitor gets less time. -/
theorem shorter (k : Nat) (pos : 0 < k) :
    mixed.singular 9 ∧ ∀ p q, (old k).run p → mixed.run q →
      dwell q (k+1) < dwell p (k+1) := by
  refine ⟨unknown true,fun p q first second => ?_⟩
  have win : mixed.wins 0 3 := ⟨mixed.recalled ground reg (pairedMark true),Nat.zero_lt_one⟩
  rw [(delayed k (k+1) (Nat.le_refl _)).2.2.2 p first,
    mixed.duration second (fun j lt => by omega) ⟨3,win⟩ (by omega)]
  omega

def steady : Trial := { old 0 with hold := fun _ => 1 }

theorem tie :
    steady.familiar ∧ steady.suggests 3 ∧ ¬ WonderSpan.fades steady ∧
    (∀ y, steady.suggests y → 0 < steady.pull y) ∧
    ∀ p q, steady.run p → focused.run q → ∀ k, dwell p (k+1) = dwell q (k+1) := by
  refine ⟨familiar 0,steady.recalled ground reg (pairedOld 0),?_,
    fun _ _ => Nat.zero_lt_one,fun p q run other k => ?_⟩
  · intro decays
    obtain ⟨t,_,impossible⟩ := decays 0 Nat.zero_lt_one
    exact Nat.lt_irrefl _ impossible
  rw [steady.remains run (fun _ _ ⟨_,_,lt⟩ => Nat.lt_irrefl _ lt),
    focused.remains other (fun _ _ ⟨y,yes,_⟩ => focused.absorbed newMark ⟨y,yes⟩)]

end Ethica.Proofs.III.WonderSpanTests
