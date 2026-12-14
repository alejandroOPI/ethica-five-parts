import Ethica.Proofs.SelfPreservation
import Ethica.Proofs.ConsequentIdeas

namespace Ethica.Proofs.IV.Endurance

open I II III PartIII III.AwareEffort III.ActualEssence III.ExternalDestruction
open SelfPreservation

/-- Distinct time tests cannot all lie below the last index.
Apply the collision argument for images in II.40S1. -/
private theorem farthest (n : Nat) (g : Fin (n+1) → Nat) (inj : Function.Injective g) :
    ∃ i, n ≤ g i := by
  apply Classical.byContradiction
  intro none
  let earlier : Fin (n+1) → Fin n := fun i =>
    ⟨g i,Nat.lt_of_not_ge fun le => none ⟨i,le⟩⟩
  obtain ⟨_,_,diff,eq,_⟩ := II.ConsequentIdeas.overload earlier Fin.val
  exact diff (inj (congrArg Fin.val eq))

variable {X A W N Act T : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f Nat} {t : History f W Act} {m : Mechanism f Act Nat Prop}
  {out : Output X Nat Prop} {x : X} {members : X → Prop} {nature : X → W → N}
  {world : World X} {w v : W} (h : Ground f) (op : Operation p t m)
  (law : Laws q nature world out x members) (self : W → T)
  (back : ∀ j, returnsOn q out x j) (records : ∀ j, RecordsLife q t m x j j True)

/-- Keep the subject's specification fixed and vary external
circumstances. There is no requirement of a last possible date. -/
def through (q : Scope f Nat) (x : X) (self : W → T) (w : W) (n : Nat) :=
  ∀ u, q.present x u 0 → self w = self u → q.present x u n

include h op law back records

theorem test (w : W) (n : Nat) :
    own q t m x self w n ↔ through q x self w n := by
  rw [ownIff h op law _ (back n)]
  exact ⟨fun yes u live same => (records n u).mpr
    ((output (back n)).mp (yes u live same)), fun yes u live same =>
    (output (back n)).mpr ((records n u).mp (yes u live same))⟩

theorem count (w : W) (n : Nat) :
    Fits (own q t m x self w) (n+1) ↔ through q x self w n := by
  constructor
  · rintro ⟨g,ok,inj⟩
    obtain ⟨i,late⟩ := farthest n g inj
    intro u live same
    exact law.earlier u n (g i) late ((test h op law self back records w (g i)).mp
      (ok i) u live same)
  intro yes
  refine ⟨Fin.val,fun i => (test h op law self back records w i.val).mpr ?_,
    fun ⦃_ _⦄ eq => Fin.ext eq⟩
  exact fun u live same => law.earlier u i.val n (Nat.le_of_lt_succ i.isLt) (yes u live same)

/-- Compare two dispositions through independently recorded
survival dates. A new date must survive every admissible change
in external circumstances, and fail in some earlier alternative.
No hypothesis of retained exercises, fixed inputs, or finite
duration enters this test. -/
theorem increase :
    moreWays (own q t m x self w) (own q t m x self v) ↔
      ∃ n u, q.present x u 0 ∧ self w = self u ∧ ¬ q.present x u n ∧
        through q x self v n := by
  constructor
  · rintro ⟨k,yes,no⟩
    cases k with
    | zero => exact (no ⟨Fin.elim0,fun i => Fin.elim0 i,fun ⦃i⦄ => Fin.elim0 i⟩).elim
    | succ n =>
      have after := (count h op law self back records v n).mp yes
      apply Classical.byContradiction
      intro none
      exact no ((count h op law self back records w n).mpr fun u live same =>
        Classical.byContradiction fun missing => none ⟨n,u,live,same,missing,after⟩)
  rintro ⟨n,u,live,same,miss,after⟩
  exact ⟨n+1,(count h op law self back records v n).mpr after,
    fun prior => miss ((count h op law self back records w n).mp prior u live same)⟩

/-- III.8 supplies a different quantifier. Every finite demand
can be met somewhere at fixed nature. After one finite loss,
that same specification cannot guarantee even that one date. -/
theorem indefinite (live : q.present x w 0) {j : Nat} (ends : ¬ q.present x w j) :
    (∀ n, ∃ u, nature x w = nature x u ∧ q.present x u 0 ∧
      Fits (effort q t m out x u) (n+1)) ∧
    ∀ u, nature x w = nature x u → ¬ Fits (own q t m x (nature x) u) (j+1) := by
  obtain ⟨_,_,_,again,_⟩ := III.p8 law.dates law.supply (law.needed.withdrawal law.supply law.own) live
    (fun z _ => law.step w live z) (fun v n k le _ => law.earlier v n k le)
  constructor
  · intro n
    obtain ⟨u,same,_,upto⟩ := again n
    refine ⟨u,same,(upto 0 (Nat.zero_le _)).1,Fin.val,fun i => ?_,fun ⦃_ _⦄ eq => Fin.ext eq⟩
    exact (output (back i.val)).mpr
      ((records i.val u).mp (upto i.val (Nat.le_of_lt_succ i.isLt)).1)
  intro u same fit
  exact ends ((count h op law (nature x) back records u j).mp fit w live same.symm)

end Ethica.Proofs.IV.Endurance
