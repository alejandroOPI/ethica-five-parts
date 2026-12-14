import Ethica.Proofs.ReciprocatedHatred
import Ethica.Proofs.ReturnedJoyTests

namespace Ethica.Proofs.III.ReciprocatedHatredTests

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ApprovalEffort.Audience
open ReciprocatedHatred ReciprocatedHatred.Reading SelfAppraisal
open ReturnedJoyTests (report origin endAt)

noncomputable section

/-- The listener changes from 1 to 0, or from 0 to 1. On both
readings I remember doing 9 before I received the report. -/
abbrev account (b : Bool) := report (if b then 0 else 1) (if b then 1 else 0)
abbrev hear (b : Bool) := (account b).heard

local instance (b : Bool) (n : Nat) : OfNat (hear b).Y n := ⟨n⟩

def memory (b : Bool) : Reading.Memory (hear b) where
  view := (account b).view
  dates := (account b).dates
  back _ := (account b).back

theorem earlier (b) : (memory b).earlier 9 0 :=
  ⟨(account b).registered,(account b).prior,(account b).past,(account b).retain⟩

theorem dated (b) : ∀ a ∈ [(9 : (hear b).Y)], ∃ t, (memory b).earlier a t := by
  intro a mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨0,earlier b⟩

theorem sign (b) : reacts b (hear b).depicted := by
  cases b
  · apply ((hear false).pictured.body.direction _).2.1.mpr
    change (report 1 0).finish < (report 1 0).start
    rw [endAt,origin]
    decide
  exact ReturnedJoyTests.happy 0 1 (by decide)

theorem seen (b) : (incoming (hear b) (· = 3)).attachment 3 b () := by
  rw [V.Context.attachmentIff]
  exact ⟨by cases b; exact sign false; exact sign true,3,rfl,rfl⟩

/-- 1 is the person, 9 my deed and 5 an independent report.
Either of two routes can reproduce the same consulted sign. -/
def reading (b : Bool) (extra : Nat) : Reading (hear b) where
  story k req := shown (hear b).frame (hear b).mark (hear b).feeling k ∧
    (req = (· = 1) ∨ req = (· = extra))
  scene z := z = 1 ∨ z = extra
  fits _ _ := ⟨fun ⟨_,law,_⟩ => law.1,fun yes => ⟨_,⟨yes,.inl rfl⟩,fun _ hit => .inl hit⟩⟩

theorem remaining (b : Bool) (extra y : Nat) (spare : y ≠ 1 ∨ y ≠ extra) :
    (reading b extra).without y = shown (hear b).frame (hear b).mark (hear b).feeling := by
  funext k
  apply propext
  refine ⟨fun ⟨_,law,_⟩ => law.1,?_⟩
  intro yes
  rcases spare with head|tail
  · exact ⟨_,⟨yes,.inl rfl⟩,by rintro _ rfl; exact ⟨.inl rfl,Ne.symm head⟩⟩
  exact ⟨_,⟨yes,.inr rfl⟩,by rintro _ rfl; exact ⟨.inr rfl,Ne.symm tail⟩⟩

theorem innocent (b extra) : (reading b extra).unearned (memory b) b := by
  intro a t prior credit
  have lt : t < 1 := prior.2.1
  have eq : t = 0 := by omega
  subst t
  have only : a = (9 : Nat) := (ImageTrials.eventIff 1 a).mp prior.1
  subst a
  apply credit.2.2
  rw [remaining b extra 9 (.inl (by decide))]
  have cp := FellowFeeling.echo (hear b).like
    (input := shown (hear b).frame (hear b).mark (hear b).feeling)
    (source := shown (hear b).frame (hear b).mark (hear b).feeling) (fun _ _ => Iff.rfl)
  cases b
  · exact cp.2.1.mpr (sign false)
  exact cp.1.mpr (sign true)

theorem cover (b) (e : Nat) (ok : e = 1 ∨ e = 9) : (reading b e).covers [9] := by
  rintro req ⟨_,_,⟨_,rfl|rfl⟩,_⟩
  · exact .inl rfl
  rcases ok with rfl|rfl
  · exact .inl rfl
  exact .inr ⟨9,.head _,rfl⟩

theorem meet (b) : (reading b 1).refines [9] := by
  intro p q left right
  have eq : p = q := (left.choose_spec.2.1.2.elim id id).trans
    (right.choose_spec.2.1.2.elim id id).symm
  subst q
  exact ⟨_,left,fun _ _ hit => ⟨hit,hit⟩⟩

theorem returned :
    (memory false).earlier 9 0 ∧ (reading false 1).unearned (memory false) false ∧
    image (hear false) 1 ∧ avoids (hear false).response ∧ (reading false 1).reply.hate 1 () :=
  ⟨earlier _,innocent _ _,p40 (reading false 1) (memory false)
    (seen false) (innocent _ _) (dated _) (cover _ _ (.inl rfl)) (meet _)⟩

theorem retained (b extra) (diff : 1 ≠ extra) :
    (reading b extra).survives b ∧ ¬ (reading b extra).reply.attachment 1 b () := by
  have ok : (reading b extra).survives b := by
    unfold survives
    rw [show (hear b).spectator = (1 : Nat) from rfl,remaining b extra 1 (.inr diff)]
    exact sign b
  exact ⟨ok,mt ((reading b extra).exactTest (u := hear b) (b := b) (seen b)).mp
    (fun no => no ok)⟩

theorem thirdParty :
    image (hear false) 1 ∧ avoids (hear false).response ∧
    (reading false 5).unearned (memory false) false ∧
    (∀ req, (reading false 5).active req → ¬ req 9) ∧
    ¬ (reading false 5).reply.hate 1 () := by
  refine ⟨returned.2.2.1,returned.2.2.2.1,innocent _ _,?_,(retained false 5 (by decide)).2⟩
  rintro _ ⟨_,_,⟨_,rfl|rfl⟩,_⟩
  · exact (by decide : (9:Nat) ≠ 1)
  exact (by decide : (9:Nat) ≠ 5)

/-- A deed alone supplies every sign. The same memory and
the same incoming attitude now force self-credit. -/
def ownDeed (b : Bool) : Reading (hear b) where
  story k req := shown (hear b).frame (hear b).mark (hear b).feeling k ∧ req = (· = 9)
  scene z := z = 9
  fits _ _ := ⟨fun ⟨_,law,_⟩ => law.1,fun yes => ⟨_,⟨yes,rfl⟩,fun _ => id⟩⟩

theorem selfCredit (b : Bool) :
    (ownDeed b).covers [9] ∧ (ownDeed b).refines [9] ∧
    ¬ (ownDeed b).unearned (memory b) b ∧ ¬ (ownDeed b).reply.attachment 1 b () := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨_,_,⟨_,rfl⟩,_⟩
    exact .inr ⟨9,.head _,rfl⟩
  · intro p q left right
    have eq : p = q := left.choose_spec.2.1.2.trans right.choose_spec.2.1.2.symm
    subst q
    exact ⟨_,left,fun _ _ hit => ⟨hit,hit⟩⟩
  · intro free
    obtain ⟨_,⟨_,_,⟨_,rfl⟩,_⟩,miss⟩ :=
      (ownDeed b).spare (memory b) (sign b) free (earlier b)
    exact miss rfl
  intro back
  apply ((ownDeed b).exactTest (u := hear b) (b := b) (seen b)).mp back
  have same : (ownDeed b).without (hear b).spectator =
      shown (hear b).frame (hear b).mark (hear b).feeling := by
    funext k
    exact propext ⟨fun ⟨_,law,_⟩ => law.1,fun yes => ⟨_,⟨yes,rfl⟩,
      by rintro _ rfl; exact ⟨rfl,(by decide : (9:Nat) ≠ 1)⟩⟩⟩
  unfold survives
  rw [same]
  exact sign b

/-- On the weaker omission reading even restricting the causes
to the pair does not suffice. Each is a backup for the other. -/
theorem backups (b) :
    (reading b 9).unearned (memory b) b ∧ (reading b 9).covers [9] ∧
    ¬ (reading b 9).refines [9] ∧ ¬ (reading b 9).reply.attachment 1 b () := by
  have off := (retained b 9 (by decide)).2
  exact ⟨innocent _ _,cover _ _ (.inr rfl),fun common => off
    ((reading b 9).exchange (memory b) (b:=b) (seen b) (innocent _ _) (dated _)
      (cover _ _ (.inr rfl)) common).2.2,off⟩

end
end Ethica.Proofs.III.ReciprocatedHatredTests
