import Ethica.Proofs.IndefiniteDuration
import Ethica.Proofs.BodyContinuanceTests

namespace Ethica.Proofs.III.IndefiniteDurationTests

open I II DurationKnowledge DurationKnowledgeTests ExternalDurationTests
open IndefiniteDuration

abbrev person := viewer (fun _ => 0) 0
def nature (z : Nat) (v : W) := if z = 6 then v.2 else 0

/-- A finite deadline makes one mark. An absent deadline never
makes a mark. Only two possibilities at each reading. -/
def pulse (deadline : W → Option Nat) (v : W) (n : Nat) := deadline v = some n

theorem binary (ok : W → Prop) (probe : W → Nat → Prop) : branching ok probe := by
  intro u n _
  refine ⟨[True,False],fun v _ _ => ?_⟩
  by_cases h : probe v n <;> simp [h]

theorem extendsTo {S : Type} {probe : W → Nat → S} {chain : Nat → W}
    (step : ∀ n, initial probe (chain n) (chain (n+1)) n) (n m : Nat) (le : n ≤ m) :
    initial probe (chain n) (chain m) n := by
  induction le with
  | refl => exact fun _ _ => rfl
  | step bound ih =>
    exact fun j lt => (ih j lt).trans (step _ j (Nat.lt_of_lt_of_le lt bound))

/-- One observed mark fixes the complete calendar from then on.
If no finite record contains a mark, closure needs the no-mark case. -/
theorem closePulses (ok : W → Prop) (deadline : W → Option Nat)
    (off : ∃ v, ok v ∧ deadline v = none) : closed ok (pulse deadline) := by
  intro chain allowed step
  by_cases hit : ∃ n k, k < n ∧ pulse deadline (chain n) k
  · obtain ⟨n,k,lt,mark⟩ := hit
    refine ⟨chain n,allowed n,fun m => ?_⟩
    rcases Nat.le_total m n with le|le
    · exact extendsTo step m n le
    · have later := Eq.mp (extendsTo step n m le k lt) mark
      have same : deadline (chain m) = deadline (chain n) := later.trans mark.symm
      exact fun j _ => by unfold pulse; rw [same]
  · obtain ⟨v,yes,never⟩ := off
    refine ⟨v,yes,fun n k lt => propext (iff_of_false ?_ ?_)⟩
    · exact fun mark => hit ⟨n,k,lt,mark⟩
    · simp [pulse,never]

section Finite

abbrev admitted := starts clock nature 4 person.now

theorem born : clock.present 4 person.now 0 := .inr ⟨rfl,Nat.zero_le _⟩

theorem earlier (w : W) (n k) (le : n ≤ k) (present : clock.present 4 w k) :
    clock.present 4 w n := by
  obtain ⟨yes,upto⟩ := present.resolve_left (by decide)
  exact .inr ⟨yes,Nat.le_trans le upto⟩

theorem renewable : renewalAt clock nature 4 := by
  intro w n y edge _
  have eq : y = 5 := edge.2.2.1.2
  subst y
  exact fun _ k le _ _ _ _ => ⟨(true,k+1),rfl,rfl,
    .inr ⟨rfl,by omega⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩

theorem arbitrarily : ∀ k, ∃ v, admitted v ∧ ∀ t, t ≤ k → clock.present 4 v t :=
  horizons ground laws live (singular 4 (by decide)) born (renew 4 0 (by decide))
    (fun _ _ => rfl) earlier

theorem noSingle : ¬ ∃ v, admitted v ∧ ∀ t, clock.present 4 v t := by
  rintro ⟨v,_,all⟩
  exact Nat.not_succ_le_self _ (((all (v.2+1)).resolve_left (by decide)).2)

/-- The age of the first interruption is exactly the program
length. A clock without the off setting can still run as long
as requested, even at fixed initial inventory. -/
theorem finiteOnly :
    DurationLaws clock nature 4 ∧
    (∀ k, ∃ v, admitted v ∧ ∀ t, t ≤ k → clock.present 4 v t) ∧
    ∀ v, admitted v → ∀ n, interruption dates nature 4 v n ↔ n = v.2 := by
  refine ⟨duration ground laws live (singular 4 (by decide)) renewable earlier,
    arbitrarily,fun v ok n => ?_⟩
  have on := (show clock.present 4 v 0 from Eq.mp (congrFun ok.1 4) born).resolve_left (by decide)
  rw [← lossIff ground laws live (singular 4 (by decide)) renewable n]
  simp [Loss,clock,on.1]
  omega

def finiteDate (w : W) := some w.2

theorem visible : detectable admitted (pulse finiteDate) (clock.present 4) := by
  intro v ok t gone
  have on := (show clock.present 4 v 0 from Eq.mp (congrFun ok.1 4) born).resolve_left (by decide)
  refine ⟨v.2+1,fun u _ eq yes => gone ?_⟩
  have same : u.2 = v.2 := Option.some.inj (Eq.mp (eq v.2 (Nat.lt_succ_self _)) rfl)
  exact .inr ⟨on.1,same ▸ (yes.resolve_left (by decide)).2⟩

theorem missingLimit :
    branching admitted (pulse finiteDate) ∧ detectable admitted (pulse finiteDate) (clock.present 4) ∧
    ¬ closed admitted (pulse finiteDate) :=
  ⟨binary _ _,visible,fun complete => noSingle (single _ _ _ (binary _ _) complete visible arbitrarily)⟩

def exactClock (w : W) (_ : Nat) := w

theorem tooMany :
    closed admitted exactClock ∧ detectable admitted exactClock (clock.present 4) ∧
    ¬ branching admitted exactClock := by
  have complete : closed admitted exactClock := by
    intro chain valid step
    refine ⟨chain 1,valid 1,fun n j lt => ?_⟩
    exact (extendsTo step 1 n (by omega) 0 (by decide)).symm
  have notice : detectable admitted exactClock (clock.present 4) := by
    intro v _ t gone
    refine ⟨1,fun u _ same => ?_⟩
    have eq : v = u := same 0 (by decide)
    exact eq ▸ gone
  exact ⟨complete,notice,fun finite => noSingle (single _ _ _ finite complete notice arbitrarily)⟩

def blank (_ : W) (_ : Nat) := True

theorem invisible :
    branching admitted blank ∧ closed admitted blank ∧ ¬ detectable admitted blank (clock.present 4) := by
  have complete : closed admitted blank := fun chain valid _ => ⟨chain 0,valid 0,fun _ _ _ => rfl⟩
  exact ⟨binary _ _,complete,
    fun notice => noSingle (single _ _ _ (binary _ _) complete notice arbitrarily)⟩

end Finite

section Completion

/-- Start with a finite actual life. A zero setting now means the
clock has been disabled. It realizes the limit of later deadlines. -/
abbrev short := viewer (fun _ => 0) 1
abbrev compatible := starts longClock nature 4 short.now

def timer (v : W) := if v.2 = 0 then none else some v.2

theorem initialView (v : W) : snapshot longClock 0 v = snapshot clock 0 v := by
  funext z
  simp [snapshot,longClock,clock]

theorem disabled : compatible (true,0) := by
  refine ⟨?_,rfl⟩
  funext x
  simp [snapshot,longClock,short,viewer]

theorem complete : closed compatible (pulse timer) :=
  closePulses _ _ ⟨_,disabled,rfl⟩

theorem detect : detectable compatible (pulse timer) (longClock.present 4) := by
  intro v ok t gone
  have initial : longClock.present 4 v 0 := Eq.mp (congrFun ok.1 4)
    (show longClock.present 4 short.now 0 from .inr ⟨rfl,.inr (Nat.zero_le _)⟩)
  have on := (initial.resolve_left (by decide)).1
  have running : v.2 ≠ 0 := fun eq => gone (.inr ⟨on,.inl eq⟩)
  refine ⟨v.2+1,fun u _ same here => gone ?_⟩
  have marked : pulse timer v v.2 := by simp [pulse,timer,running]
  have later := Eq.mp (same _ (Nat.lt_succ_self _)) marked
  have eq : u.2 = v.2 := by
    unfold pulse timer at later
    split at later
    · contradiction
    · exact Option.some.inj later
  exact .inr ⟨on,eq ▸ (here.resolve_left (by decide)).2⟩

theorem again : renewalAt longClock nature 4 := by
  intro w n y edge _
  have eq : y = 5 := edge.2.2.1.2
  subst y
  exact fun _ k le _ _ _ _ => ⟨(true,k+1),rfl,rfl,
    .inr ⟨rfl,.inr (by omega)⟩,.inr ⟨rfl,.inr (Nat.le_refl _)⟩⟩

/-- Every finite extension can be witnessed by another finite life.
The initial view does not settle the duration, although the calendar
of prior ideas does. -/
theorem finiteRenewal : renewal longClock 4 short.now 0 := by
  intro y _ _ u t _ _
  refine ⟨(true,t+1),?_,.inr ⟨rfl,.inr (Nat.le_refl _)⟩⟩
  funext x
  simp [snapshot,longClock,short,viewer]

theorem integrated :
    ¬ longClock.present 4 short.now 2 ∧
    KnowsDuration longClock (prior longDates 4) 4 short.now ∧
    ¬ KnowsDuration longClock (short.view 15) 4 short.now ∧
    (∀ n, OpenDuration longClock nature 4 0 n) ∧
    (∃ u n, compatible u ∧ short.view 15 short.now = short.view 15 u ∧
      interruption longDates nature 4 u n) ∧
    ∃ v, compatible v ∧ short.view 15 short.now = short.view 15 v ∧
      (∀ n, ¬ interruption longDates nature 4 v n) ∧ ∀ t, longClock.present 4 v t := by
  have ending : canExpire longClock 4 short.now 0 := by
    refine ⟨_,rfl,2,?_⟩
    intro n late y edge hit
    have eq : y = 5 := edge.2.2.1.2
    have last : (1 : Nat) = 0 ∨ n ≤ 1 := (hit.resolve_left (by omega)).2
    omega
  have before (u : W) (j k : Nat) (le : j ≤ k) (late : longClock.present 4 u k) :
      longClock.present 4 u j := by
    obtain ⟨on,last⟩ := late.resolve_left (by decide)
    exact .inr ⟨on,last.imp_right (Nat.le_trans le)⟩
  exact ⟨by simp [longClock,short,viewer],
    IndefiniteDuration.body (pulse timer) short ground powers (evidence _ _) longLaws longLive
      longDates (fun v => (congrFun (initialView v) 4).to_iff.trans (aligned 4 (by decide) v))
      finiteRenewal ending
      (fun v eq => limited 1 v ((initialView _).symm.trans (eq.trans (initialView _))))
      (fun _ _ => rfl) before again (binary _ _) complete detect⟩

end Completion

open BodyContinuanceTests (relay endlessSupply)

/-- Each individual producer eventually disappears. The criterion
nevertheless holds because other producers can carry the next step. -/
theorem successive :
    replacements relay 1 (true,0) ∧
    ∀ y, Link relay y 1 → ∃ k, ∀ n, k ≤ n → ¬ relay.present y (true,0) n := by
  obtain ⟨h,law,active,mode,_,ends,_⟩ := endlessSupply
  have always (n) : relay.present 1 (true,0) n := .inr ⟨rfl,.inl rfl⟩
  exact ⟨(replacementsIff h law (active _) mode (always 0)).mpr always,ends _⟩

end Ethica.Proofs.III.IndefiniteDurationTests
