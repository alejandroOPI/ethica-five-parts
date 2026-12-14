import Ethica.Proofs.PersistentPassion
import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.IV.PersistentPassionTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.KindsOfAffect PersistentPassion PassionStrength II.BodilyDispositions

namespace Rehearsal

open HelpfulImageTests
open StrengthOfDesireTests (circuit good at2 at3 at4 cap2 cap3 patternAt)

def rest (e : Nat) := e = 4

theorem apart (e) (check : panel e) : ¬ rest e := by
  unfold rest panel at *
  omega

/-- The response panel counts 5 and 6. Body 1 also continues to
contribute to the carrier 4 itself, counted as a competing exercise. -/
theorem count (n) (le : 2 ≤ n) : Capacity (body d account rest n) 1 := by
  apply CapacityTests.single 4 _ (fun _ h => h.1)
  refine ⟨rfl,(),_,Rule.trace,rfl,?_⟩
  rintro _ rfl
  exact ⟨rfl,patternAt n le⟩

/-- Response trials can be repeated. The choice records both the
contact and subsequent conditions, including whether recall works. -/
def series {E : Type} (on : E → Nat → Bool) : Series circuit 4 true E where
  source _ := 2
  atDate _ := 1
  mark _ := 3
  date a t := if on a t then 2 else 3
  contact _ := hit
  following _ _ := by split <;> decide
  initial := good 4 (by decide)
  tested _ _ := good _ (by split <;> decide)

variable {E : Type} (on : E → Nat → Bool)

theorem number (a t) :
    Capacity (body d account rest ((series on).date a t)) 1 :=
  count _ (by change 2 ≤ if on a t then 2 else 3; split <;> decide)

theorem compared (n) (le : 2 ≤ n) : force circuit 4 n true = body d account panel n := by
  rw [readings circuit (good 4 (by decide)) (good n le)]
  funext e
  exact propext ⟨And.left,fun yes => ⟨yes,at4 _⟩⟩

theorem separate (h) (working : ∀ t, t ≤ h → ∃ a, on a t = true) :
    Fits ((series on).possible h) 2 := by
  obtain ⟨pick,yes,inj⟩ := cap2.1
  refine ⟨pick,fun j t le => ?_,inj⟩
  obtain ⟨a,ok⟩ := working t le
  have eq : (series on).date a t = 2 := ite_eq_left ok
  exact ⟨a,by rw [← Series.result,eq,compared 2 (by decide)]; exact yes j⟩

/-- A single idle delay reduces the persistent calls to at most
one, leaving a tie with the other exercise. -/
theorem tie {h : Nat} (fades : ∀ a, ∃ t, t ≤ h ∧ on a t = false) :
    ¬ (series on).dominates rest h := by
  rintro ⟨a,n,⟨pick,all,inj⟩,stop⟩
  obtain ⟨t,le,no⟩ := fades a
  have eq : (series on).date a t = 3 := ite_eq_right (by simpa using no)
  have small : n ≤ 1 := by
    refine cap3.2 n ⟨pick,fun j => ?_,inj⟩
    have only := all j t le
    rwa [eq,compared 3 (by decide)] at only
  have left (e) : (rest e ∧ ¬ panel e) ↔ rest e :=
    ⟨And.left,fun yes => ⟨yes,fun h => apart _ h yes⟩⟩
  have same : (fun e => rest e ∧ ¬ panel e) = rest := funext fun e => propext (left e)
  apply stop t le
  rw [same]
  obtain ⟨choose,ok,unique⟩ := (number on a t).1
  exact ⟨fun j => choose (Fin.castLE small j),fun j => ok _,
    fun {_ _} eq => Fin.ext (congrArg (@Fin.val 1) (unique eq))⟩

def run (length : Nat) (_ : Unit) (t : Nat) := decide (t ≤ length)

theorem pool (length h) : (series (run length)).pools h := by
  rintro ⟨⟩ ⟨⟩
  exact ⟨(),fun _ _ _ yes => yes.elim id id⟩

theorem interval (h) :
    (series (run h)).dominates rest h ∧
    ¬ (series (run h)).dominates rest (h+1) ∧
    persists circuit 4 ((series (run h)).date ()) true (h+1) := by
  refine ⟨(IV.p6 _ _ apart (fun a t _ => number (run h) a t)
    (pool h h)).mpr (separate _ _ (fun _ le => ⟨(),decide_eq_true le⟩)),
    tie _ (fun _ => ⟨h+1,Nat.le_refl _,by simp [run]⟩),?_⟩
  intro t _
  refine ⟨5,?_⟩
  change force circuit 4 (if run h () t then 2 else 3) true 5
  split
  · rw [compared 2 (by decide)]
    exact (at2 _).mpr (.inl rfl)
  rw [compared 3 (by decide)]
  exact (at3 _).mpr rfl

def alternating (a : Bool) (t : Nat) := decide (a = decide (t = 0))

/-- All individual tests can succeed, even at each delay. At one
delay only the first course enables both, at the other only the
second does. IV.3's order axiom still holds on these individuals. -/
theorem noPool :
    Fits ((series alternating).possible 1) 2 ∧
    ¬ (series alternating).dominates rest 1 ∧ ¬ (series alternating).pools 1 := by
  have possible := separate alternating 1 (fun t _ => ⟨decide (t=0),by simp [alternating]⟩)
  have miss : ¬ (series alternating).dominates rest 1 := by
    apply tie
    intro a; cases a
    · exact ⟨0,by decide,rfl⟩
    exact ⟨1,by decide,rfl⟩
  exact ⟨possible,miss,fun pooled => miss ((IV.p6 _ _ apart
    (fun a t _ => number alternating a t) pooled).mpr possible)⟩

def rank : PowerOrder Nat := ⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩

theorem ascent :
    (∃ a, Ascent rank (0 < ·) 1 a) ∧
    (∀ a, rank.less 1 ((series alternating).source a)) ∧
    ¬ (∀ x, 0 < x → ∃ a, x = (series alternating).source a ∨
      rank.less x ((series alternating).source a)) ∧
    ¬ (series alternating).dominates rest 1 := by
  have ax : Stronger rank (0 < ·) := fun x _ => ⟨x+1,Nat.zero_lt_succ _,Nat.lt_succ_self x⟩
  refine ⟨(IV.p3 rank _ ax 1 (by decide)).2.1,fun _ => Nat.lt_succ_self _,?_,noPool.2.1⟩
  intro cover
  obtain ⟨_,hit⟩ := cover 3 (by decide)
  exact (by decide : ¬ (3 = 2 ∨ (3:Nat) < 2)) hit

end Rehearsal

namespace Passive

open III.ActiveLimitTests
open HelpfulImageTests (Rule edge)

/-- Only the original contact supplies the crucial outside input.
On every later trial the pattern remains, but it no longer acts.
The same response is passive as in III.59. -/
def encounter : Series circuit 0 false Unit where
  source _ := 4
  atDate _ := 0
  mark _ := 6
  date _ _ := 1
  contact := by
    refine fun _ => ⟨⟨rfl,.inr ⟨rfl,rfl⟩⟩,by decide,_,Rule.fresh,.inl rfl,.inr rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact ⟨⟨rfl,.inl rfl⟩,by simp [edge]⟩
    exact ⟨⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,by simp [edge]⟩
  following _ _ := by decide
  initial := good 0
  tested _ _ := good 1

def rival (e : Nat) := e = 7

theorem passive (h) :
    encounter.dominates rival h ∧
    (d.during 0).sees 16 ∧ ¬ account.exerts (d.date 1) 4 6 ∧
    OriginOfAction.passion (d.during 1) history rule 11 true ∧
    ∃ e, ∀ t, t ≤ h → thoughts d account panel 0 (encounter.date () t) false e := by
  have count (a t) : Capacity (body d account rival (encounter.date a t)) 0 := by
    apply CapacityTests.empty
    rintro _ ⟨(rfl : _ = 7),_,input⟩
    have bad : HelpfulImageTests.live (true,.idle) 7 := occurs input
    cases bad
  have win : encounter.dominates rival h := by
    have pool : encounter.pools h := by
      rintro ⟨⟩ ⟨⟩
      exact ⟨(),fun _ _ _ yes => yes.elim id id⟩
    apply (IV.p6 _ _ (by unfold rival panel; omega) (fun a t _ => count a t) pool).mpr
    refine ⟨fun _ => 6,fun _ t _ => ⟨(),?_⟩,fun {_ _} _ => by omega⟩
    rw [← Series.result]
    exact ⟨rfl,III.ActiveLimitTests.contrast.2.2.1⟩
  obtain ⟨⟨⟩,seen,_,_,all⟩ := encounter.continues win
  exact ⟨win,seen,by simp [account,HelpfulImageTests.acts,d],III.ActiveLimitTests.contrast.2.2.2.1,all⟩

end Passive
end Ethica.Proofs.IV.PersistentPassionTests
