import Ethica.Proofs.BodilyKinds

namespace Ethica.Proofs.IV

variable {B X T P U : Type} (e : III.Encounters B X T) (x : X)

namespace Inconstancy

/-- A feeling occurs and the constitution alone cannot explain it.
Keep the recipient fixed when looking for the alternative source. -/
def passive (b : B) :=
  ∃ t up, e.feeling b x t up ∧ ∃ y, ¬ e.feeling b y t up

def contrast (b c : B) :=
  passive e x b ∧ passive e x c ∧ e.feeling b x ≠ e.feeling c x

/-- A condition stated entirely in terms of the initiating marks
and the recipient's capacities under isolated stimulation. -/
def exposed (b : B) :=
  ∃ t, e.mark x t ∧ e.objectTests b t ∧ ∃ y, ¬ e.mark y t

theorem exposure (b : B) : passive e x b ↔ exposed e x b := by
  constructor
  · rintro ⟨t,up,hit,y,no⟩
    obtain ⟨mark,live⟩ := (e.sign b x t up).mp hit
    exact ⟨t,mark,⟨up,live⟩,y,fun yes => no ((e.sign b y t up).mpr ⟨yes,live⟩)⟩
  · rintro ⟨t,mark,⟨up,live⟩,y,no⟩
    exact ⟨t,up,(e.sign b x t up).mpr ⟨mark,live⟩,y,
      fun yes => no ((e.sign b y t up).mp yes).1⟩

/-- Require the comparison itself to be at one and the same cue.
A single alternative source now witnesses dependence on both sides. -/
def opposite (t : T) (b c : B) :=
  e.feeling b x t true ∧ e.feeling c x t false ∧
    ∃ y, ¬ e.feeling b y t true ∧ ¬ e.feeling c y t false

theorem oneMark (t : T) (b c : B) :
    opposite e x t b c ↔ e.mark x t ∧ e.power b t true ∧ e.power c t false ∧
      ∃ y, ¬ e.mark y t := by
  constructor
  · rintro ⟨rise,fall,y,no,_⟩
    obtain ⟨mark,live⟩ := (e.sign _ _ _ _).mp rise
    exact ⟨mark,live,((e.sign _ _ _ _).mp fall).2,y,
      fun yes => no ((e.sign _ _ _ _).mpr ⟨yes,live⟩)⟩
  · rintro ⟨mark,rise,fall,y,no⟩
    exact ⟨(e.sign _ _ _ _).mpr ⟨mark,rise⟩,(e.sign _ _ _ _).mpr ⟨mark,fall⟩,y,
      fun yes => no ((e.sign _ _ _ _).mp yes).1,fun yes => no ((e.sign _ _ _ _).mp yes).1⟩

theorem oppositeToContrast {t : T} {b c : B} (h : opposite e x t b c) : contrast e x b c := by
  obtain ⟨rise,fall,y,gone,also⟩ := h
  refine ⟨⟨t,true,rise,y,gone⟩,⟨t,false,fall,y,also⟩,fun eq => ?_⟩
  rw [eq] at rise
  exact Nat.lt_asymm rise fall

theorem contrastIff (b c : B) :
    contrast e x b c ↔ exposed e x b ∧ exposed e x c ∧
      ∃ t, e.mark x t ∧ e.power b t ≠ e.power c t := by
  rw [contrast,exposure,exposure]
  constructor
  · rintro ⟨first,second,diff⟩
    refine ⟨first,second,?_⟩
    apply Classical.byContradiction
    exact fun none => diff ((e.people x b c).mpr fun t live =>
      Classical.byContradiction fun ne => none ⟨t,live,ne⟩)
  · rintro ⟨first,second,t,live,diff⟩
    exact ⟨first,second,fun eq => diff ((e.people x b c).mp eq t live)⟩

/-- For a particular history no universal reachability is needed. -/
def varies (state : P → U → B) :=
  (∃ p q t, p ≠ q ∧ contrast e x (state p t) (state q t)) ∧
    ∃ p t u, t ≠ u ∧ contrast e x (state p t) (state p u)

theorem witness (b c : B) (both : contrast e x b c) :
    e.power b ≠ e.power c ∧
    (∃ y, e.mark x ≠ e.mark y ∧ e.feeling b x ≠ e.feeling b y) ∧
    (∃ y, e.mark x ≠ e.mark y ∧ e.feeling c x ≠ e.feeling c y) := by
  have other (a : B) (hit : passive e x a) :
      ∃ y, e.mark x ≠ e.mark y ∧ e.feeling a x ≠ e.feeling a y := by
    obtain ⟨t,up,yes,y,no⟩ := hit
    have ne : e.feeling a x ≠ e.feeling a y := fun eq => no (eq ▸ yes)
    exact ⟨y,mt ((III.classifiedObjects e a).1 x y) ne,ne⟩
  exact ⟨mt ((III.classifiedPeople e x).1 b c) both.2.2,other b both.1,other c both.2.1⟩

end Inconstancy
open Inconstancy

/-- IV.33. Use the availability of meetings and successive states
from III.51. Neither strict numerical sensitivity nor symmetry is
assumed. Require a passion on each side of the comparison. -/
theorem exposedResponses (r : III.Repertoire B P U) :
    (varies e x r.state ↔ ∃ b c, exposed e x b ∧ exposed e x c ∧
      ∃ t, e.mark x t ∧ e.power b t ≠ e.power c t) ∧
    (varies e x r.state → ∃ b c, e.power b ≠ e.power c ∧
      ∃ y, e.mark x ≠ e.mark y ∧ e.feeling b x ≠ e.feeling b y) := by
  constructor
  · exact (r.realizes (contrast e x) (fun _ h => h.2.2 rfl)).trans
      (exists_congr fun b => exists_congr fun c => contrastIff e x b c)
  · rintro ⟨⟨p,q,t,_,diff⟩,_⟩
    have marks := witness e x _ _ diff
    exact ⟨_,_,marks.1,marks.2.1⟩

end Ethica.Proofs.IV
