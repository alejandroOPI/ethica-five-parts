import Ethica.Proofs.Remorse
import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.IV.RemorseTests

open I II III II.EncounterJudgment III.ActiveLimitTests III.OriginOfAction
open III.HelpfulImageTests (World Scene frame ideas ground)
open Remorse

/-- A retrospective query. The first entry records whether it
was the act from the scene in question. The second names an
actual source. The test depends only on what is still retrievable. -/
def entry (n : Nat) (w : World) (k : Bool) :=
  if k then 14 else if w.2 = (d.date n).2 then 11 else 8

def book (n : Nat) : EvidenceBook ideas World Bool where
  idea w k := ideas.idea (entry n w k)
  about := entry n

theorem actual (n) : ∀ k, (book n).correct (d.date n) k := fun _ => ideas.faithful _

def retains (n : Nat) (stock : Bool → Prop) :=
  stock true → clear (d.during n) history rule 14 true

theorem firstOnly (n) {can : (Bool → Prop) → Prop}
    (permit : can (· = false)) (only : ∀ stock, can stock → ¬ stock true) :
    seemsFree (book n) can (d.date n) history 11 := by
  have named : ideas.object ((book n).idea (d.date n) false) = 11 :=
    (actual n false).trans (by simp [book,entry])
  constructor
  · refine ⟨(· = false),permit,false,answer (d.date n) 11,rfl,named,rfl,?_⟩
    intro w same
    have ref := named.symm.trans (same false rfl)
    change 11 = entry n w false at ref
    have phase : w.2 = (d.date n).2 := by
      by_cases yes : w.2 = (d.date n).2
      · exact yes
      simp [entry,yes] at ref
    change answer (d.date n) 11 = answer w 11
    funext k
    simp [answer,phase]
  rintro ⟨stock,use,k,member,yes⟩
  cases k with
  | true => exact only _ use member
  | false =>
    obtain ⟨ne,_⟩ := yes (d.date n) (fun k _ => actual n k)
    exact ne named

theorem free (n) : seemsFree (book n) (alone false) (d.date n) history 11 :=
  firstOnly n (fun _ eq => eq) (fun _ yes hit => (by decide : true ≠ false) (yes _ hit))

theorem clearAtStart : clear (d.during 0) history rule 14 true :=
  (ActiveJoy.activeIff circuit 0 6).mp III.ActiveLimitTests.contrast.1.2.2.2 _ _ ⟨.inl rfl,rfl⟩

theorem hiddenLater : ¬ clear (d.during 1) history rule 14 true := by
  intro fixed
  have atDate (w) : value history rule 14 true w = answer w 14 true :=
    (readIff ground op w _ _ _).mp ⟨_,rfl,rfl⟩
  have eq := fixed (true,.fatigue) rfl
  rw [atDate,atDate] at eq
  simp [Trials.during,d,answer,SupportForImagesTests.group] at eq

/-- A known active desire can later be remembered without
remembering what determined it. The later response is passive. -/
theorem forgotten :
    Remorse.Episode circuit (book 0) (alone false) 0 0 1 6 ∧
    ActiveJoy.joint circuit 1 0 6 ∧ defeated circuit 1 6 ∧ ¬ twice circuit 0 1 6 ∧
    ¬ Remorse.trace circuit (book 0) (alone false) 0 6 := by
  have episode : Remorse.Episode circuit (book 0) (alone false) 0 0 1 6 :=
    ⟨by decide,⟨1,true,III.ActiveLimitTests.contrast.1.2.2.1⟩,free 0,loss⟩
  have result := remorse episode (good 0) (good 1) (ways 1)
  have once : ¬ twice circuit 0 1 6 := by
    rintro ⟨_,⟨w,same,ne⟩,_⟩
    exact ne (III.ActiveLimitTests.contrast.1.2.2.2 w same)
  exact ⟨episode,III.ActiveLimitTests.contrast.1,result.1,once,fun yes =>
    once (result.2.2.2.2 (fun _ => rfl) yes)⟩

theorem noIndependence :
    ¬ independent history 11 (d.date 0) ∧
    ∀ prompt image, ¬ (book 0).assents (alone false) prompt image
      (independent history 11) (d.date 0) :=
  appearance forgotten.1 (fun sub => (by decide : 11 ≠ 0) (HelpfulImageTests.only sub))

theorem sourceAt (w : World) : determinesAt history 11 14 w :=
  ⟨by decide,answer w 11,rfl,by
    change HelpfulImageTests.edge 14 11
    simp [HelpfulImageTests.edge]⟩

/-- Retrieval of that very name overturns the original opinion,
without changing either the desire or the subsequent loss. -/
theorem restored : ¬ seemsFree (book 0) (retains 0) (d.date 0) history 11 := by
  apply (reviseFreedom (book 0) (alone false) (d.date 0) history 11 (retains 0)
    (fun _ _ _ => clearAtStart) (free 0)).mpr
  exact ⟨(· = true),fun _ => clearAtStart,fun bad => (by decide : true ≠ false) (bad true rfl),
    true,rfl,fun w _ => sourceAt w⟩

/-- A corrective desire can itself have an obscure cause. Trials
1 and 2 repeat the same idle condition after separate comparisons
with 0. The two occasions are indexed separately, not two amounts. -/
theorem repeated :
    Remorse.Episode circuit (book 1) (retains 1) 1 0 2 6 ∧
    Remorse.trace circuit (book 1) (retains 1) 1 6 ∧
    twice circuit 1 2 6 := by
  have seems : seemsFree (book 1) (retains 1) (d.date 1) history 11 :=
    firstOnly 1 (fun bad => ((by decide : true ≠ false) bad).elim)
      (fun _ use hit => hiddenLater (use hit))
  have episode : Remorse.Episode circuit (book 1) (retains 1) 1 0 2 6 :=
    ⟨by decide,⟨0,false,III.ActiveLimitTests.contrast.2.2.1⟩,seems,loss⟩
  have saved : Remorse.trace circuit (book 1) (retains 1) 1 6 :=
    ⟨14,true,by decide,⟨.inl rfl,rfl⟩,fun yes => ⟨(· = true),fun _ => yes,true,rfl,rfl⟩⟩
  exact ⟨episode,saved,(remorse episode (good 0) (good 2) (ways 2)).2.2.2.2 (fun _ => rfl) saved⟩

/-- If the current view separates the failed inputs, the loss
can itself have a settled account. Keeping the same limited
retrospective evidence then permits the attribution at both
levels of detail. -/
theorem detailed :
    Remorse.Episode Detail.precise (book 0) (alone false) 0 0 1 6 ∧
    OwnLaws.byNature history rule (view (Detail.full.during 1)) (d.date 1) 11 true ∧
    ¬ ActiveLimit.alternatives Detail.precise 1 6 := by
  have current := Detail.paired.2.2.2.1
  have earlier : Detail.precise.calls 1 0 true 6 := ⟨current.2,current.1⟩
  have active := Detail.paired.2.2.2.2.2.2.1
  exact ⟨⟨by decide,⟨1,true,earlier⟩,free 0,loss⟩,
    (OwnLaws.iffAction ground op (Detail.full.during 1) _ (fun _ => Iff.rfl) _ _).mpr active,
    Detail.paired.2.2.2.2.2.2.2.2⟩

end Ethica.Proofs.IV.RemorseTests
