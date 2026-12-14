import Ethica.Proofs.CommonDecree
import Ethica.Proofs.SharingUnderstandingTests

namespace Ethica.Proofs.IV.CommonDecreeTests
open SharingUnderstanding CommonDecree

/-- The conductor transmits a cue. The second bit says which
entrance the usher has opened. -/
abbrev State := Bool × Bool
abbrev Act := Prop × Bool

def lesson : Lesson Unit Unit Bool Prop Unit Bool State where
  stock _ s := s.1
  question s := s.1 = true
  prior _ _ := ()
  send _ packet := packet ()

theorem learn : lesson.teaches () (fun b => b = true) := by
  apply (lesson.test (false,false) () _).mpr
  refine ⟨⟨rfl,by decide⟩,fun _ _ same =>
    congrArg (fun b => b = true) (congrArg Prod.snd same),?_⟩
  intro all
  have bad := all (true,false) (false,false) rfl
  exact Bool.false_ne_true (Eq.mp bad rfl)

/-- The decree permits only one entrance. A permit based on the
announced cue is usable even though it prohibits half the acts. -/
def doors (which : State → Bool) : Code State Act where
  legal s a := a.2 = which s
  answer a := a.1

theorem publicDoor : freer (doors Prod.fst) lesson () := by
  apply (commonDecree _ _ _ _ learn (false,false)).mpr
  exact fun s p => ⟨(p,s.1),rfl,fun _ eq => congrArg Prod.snd eq⟩

/-- Every answer has a legal implementation at each state, but a
single choice from the evidence cannot even convey a constant. -/
theorem hiddenDoor :
    (∀ s p, ∃ a, (doors Prod.snd).legal s a ∧ (doors Prod.snd).answer a = p) ∧
    ¬ can (doors Prod.snd) (lesson.received ()) (fun _ => True) ∧
    ¬ freer (doors Prod.snd) lesson () := by
  have impossible : ¬ channels (doors Prod.snd) (lesson.received ()) := by
    intro h
    obtain ⟨a,_,legal⟩ := h (false,false) True
    exact Bool.false_ne_true ((show a.2 = false from legal (false,false) rfl).symm.trans
      (legal (false,true) rfl))
  refine ⟨fun s p => ⟨(p,s.2),rfl,rfl⟩,?_,fun h => impossible
    ((commonDecree _ _ _ _ learn (false,false)).mp h)⟩
  rintro ⟨act,ok⟩
  have first : (act ((),false)).2 = false := (ok (false,false)).1
  exact Bool.false_ne_true (first.symm.trans (ok (false,true)).1)

def silent : Lesson Unit Unit Bool Prop Unit Bool State :=
  { lesson with send := fun _ _ => false }

theorem silence : retains (doors (fun _ => false)) silent () ∧
    ¬ freer (doors (fun _ => false)) silent () := by
  refine ⟨(retention _ _ _ (false,false)).mpr
    (fun _ p => ⟨(p,false),rfl,fun _ _ => rfl⟩),?_⟩
  intro more
  obtain ⟨u,v,_,diff⟩ := ((criterion _ _ _ (false,false)).mp more).2
  exact diff rfl

open III.HelpfulImageTests III.PromotingActionTests III.FavouredBeliefTests

/-- One law permits a report through exactly one door. For the two
listeners in IV.37 the packets encode the cue in opposite ways. -/
def rule : Code World Act where
  legal _ a := a.2 = false
  answer a := a.1

theorem listeners :
    ∀ who, freer rule (SharingUnderstandingTests.lesson false) who := by
  intro who
  have taught := (SharingUnderstandingTests.heard false who).mpr (.inr rfl)
  apply (commonDecree _ _ _ _ taught (d.date 2)).mpr
  exact fun _ p => ⟨(p,false),rfl,fun _ _ => rfl⟩

end Ethica.Proofs.IV.CommonDecreeTests
