import Ethica.Proofs.InternalFeedback
import Ethica.Proofs.ActiveLimitTests
import Ethica.Proofs.Outlook
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.IV.InternalFeedbackTests

open I II III PartII OriginOfAction ActiveLimitTests ExternalAccount InternalFeedback
open SupportForImagesTests (group other partner)
open HelpfulImageTests (ground frame World)

theorem two : Capacity group 2 := by
  apply (listCapacity _ _).mp
  refine ⟨fun j => if j.val = 0 then 11 else 14,?_,fun x => ?_⟩
  · intro j k eq
    apply Fin.ext
    dsimp only at eq
    split at eq <;> split at eq <;> omega
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  rintro ⟨j,rfl⟩
  dsimp only
  split <;> simp [group]

theorem noneEnters (x : Nat) (k : Bool) : ¬ Enters rule group 11 true x k := by
  rintro ⟨out,path⟩
  apply out
  have closed {a b} (rel : rule.uses a b) : group a.1 :=
    rel.2.symm ▸ (partner rel.1).1
  cases path with
  | edge edge => exact closed edge.1
  | step edge _ => exact closed edge.1

/-- The passion in III.59 still occurs in a subject with just
two contributors and with no entering input whatsoever. -/
theorem finite :
    passion (d.during 1) history rule 11 true ∧
    (∀ x k, ¬ Enters rule group 11 true x k) ∧
    ∃ v x, view (d.during 1) (d.date 1) = view (d.during 1) v ∧
      Path (InternalFeedback.link history rule group (d.date 1) v) x x := by
  have pass := ActiveLimitTests.contrast.2.2.2.1
  refine ⟨pass,noneEnters,?_⟩
  obtain ⟨v,same,change⟩ := pass
  have diff : OriginOfAction.account history rule 11 true (d.date 1) ≠
      OriginOfAction.account history rule 11 true v := change
  rcases boundaryOrLoop (o := d.during 1) (j := true) ground op
      (show group 11 from .inl rfl) two v diff with ⟨x,k,entry,_⟩|⟨x,_,loop,_⟩
  · exact (noneEnters x k entry).elim
  exact ⟨v,x,same,loop⟩

/-- Draw the boundary just around 11. The observed behavior
and mechanism are unchanged, but 14 must now supply an
unsettled answer. -/
theorem one : ∃ k, Enters rule (· = 11) 11 true 14 k ∧
    Involves frame 11 14 ∧ ¬ clear (d.during 1) history rule 14 k := by
  have safe (v : World) (_ : view (d.during 1) (d.date 1) = view (d.during 1) v) :
      ∀ x, ¬ Path (InternalFeedback.link history rule (· = 11) (d.date 1) v) x x := by
    have no {x y} : ¬ InternalFeedback.link history rule (· = 11) (d.date 1) v x y := by
      rintro ⟨rfl,rfl,_,_,edge,_⟩
      exact (by decide : 11 ≠ other 11) edge.2
    intro x loop
    cases loop with
    | edge e => exact no e
    | step e _ => exact no e
  obtain ⟨x,k,entry,need,hidden⟩ := InternalFeedback.outside (o := d.during 1)
    (j := true) ground op (own := (· = 11)) rfl
    (CapacityTests.single 11 rfl (fun _ eq => eq)) safe ActiveLimitTests.contrast.2.2.2.1
  have eq : x = 14 := by
    cases entry.2 with
    | edge e => exact e.1.2
    | @step _ b _ e _ =>
      have hb : b.1 = 11 := e.2
      exact (show x = other b.1 from e.1.2).trans (congrArg other hb)
  subst x
  exact ⟨k,entry,need,hidden⟩

end Ethica.Proofs.IV.InternalFeedbackTests
