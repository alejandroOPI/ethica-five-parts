import Ethica.Proofs.ReturningPleasure
import Ethica.Proofs.AccidentalAffectTests
import Ethica.Proofs.IncidentalDesireTests

namespace Ethica.Proofs.III.ReturningPleasureTests

open I II PartII Imagery Coactivation PowerVariation HelpfulImage RecalledAffect
open AccidentalAffect AccidentalAffectTests FavouredBelief PromotingAction ReturningPleasure
open ImaginedAffection SupportForImages
open IncidentalDesireTests (group scope history rule send powers op name quiet display minimal tracking)

/-- Item 3 and circumstance 2 were the two recorded partners.
Trial 2 tests the circumstance alone. Trial 5 starts instead
from a similar object, 9, with neither original object present. -/
def trial : ReturningPleasure.Test d account (panel true) archive ink excludes 0 1 3 6 2 where
  bare := 4
  solo := 3
  date := 2
  token := 4
  memory := mem _ (by decide)
  link := link 2 (.inl rfl)
  response := react 2 true
  controls := first true
  copy _ key := ⟨key,.inl ⟨rfl,.inl rfl⟩⟩
  clear := clear _ _
  via := connection (.inl ⟨rfl,rfl⟩)
  absent := (by decide : (2 : Nat) ≠ 1)

theorem earliest : ReturningPleasure.first d account (panel true) ink excludes 0 1 3 6 := by
  refine ⟨AccidentalAffectTests.learned true,?_⟩
  intro s earlier hit
  have eq : s = 0 := by omega
  subst s
  exact hit.2.1.2 hit.2.1.1

private theorem fromItem : coupled d 1 archive ink 5 3 := by
  intro all x k key active
  change x = k at key
  subst k
  obtain ⟨t,_,kept⟩ := active
  obtain ⟨_,⟨y,⟨_,which⟩,rfl⟩,_⟩ := (archive.retainedIff t x 5).mp kept
  rcases which with rfl|rfl
  · exact ⟨8,(AccidentalAffectTests.fresh 5 (.inl rfl)).1,rfl,.inl ⟨rfl,.inr rfl⟩⟩
  exact all 3 rfl

private theorem finiteAtRecallStock : bounded d 1 5 := by
  refine ⟨List.range 10,?_⟩
  intro z ev u yes
  have := ev.2.1
  simp only [IdeaOrder,ideas.faithful] at yes
  simp [frame,edge] at yes
  exact List.mem_range.mpr (by omega)

private theorem finiteAtRecall : DetectsOmissions d 1 5 :=
  detectsOfBounded d (Witness.labelTests rfl) (finiteAtRecallStock)

/-- At recall, 5 carries the old signature through the learned analysis
of 4. Only the transfer rule through 8 is exercised at this date. -/
def action : Occasion d account (panel true) 2 6 true where
  base := 0
  date := 5
  start := 1
  e := 4
  vetoes := excludes
  depicted := by
    apply (presentationIff d ground reg (touch 1 (.inl rfl)) (by decide : 1 ≤ 5)
      (clear 5 2) finiteAtRecall).mpr
    intro u old
    refine ⟨5,⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩,?_⟩
    simp only [IdeaOrder,ideas.faithful] at old ⊢
    simp [frame,edge] at old ⊢
    omega
  K := Unit
  Act := Prop
  N := Nat
  q := scope
  t := history true
  m := rule
  out := send
  p := powers
  op := op true
  members := group
  nature := name
  world := quiet
  view := display
  dates := AccidentalAffectTests.dated _
  law := IncidentalDesireTests.laws
  within := by
    intro v same _
    have eq : d.date 5 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inr (.inr rfl)⟩
  positive := by
    intro _
    refine ⟨earlier d finiteAtRecall,?_,?_,?_,minimal⟩
    · intro u req ne diff z _
      change u ≠ 1 at diff
      simp [frame,edge] at req
      exact .inl (.inl (by omega))
    · intro z ev origin
      have req := origin.1
      simp [frame,edge] at req
      have gone : z ≠ 4 := by
        rintro rfl
        exact (by unfold cue; decide : ¬ cue 5) ev.2.2
      have eq : z = 5 := by omega
      subst z
      exact ((controlled 0 5 true) () 6 rfl ⟨rfl,.inr (.inr rfl)⟩).choose_spec.2
    · rintro y ⟨⟨⟨a,check,rfl⟩,_⟩,_⟩ req law _ _ z hz
      change a = 6 at check
      subst a
      change Rule 16 req at law
      cases law with
      | other _ _ _ _ bad => exact (bad rfl).elim
      | gainIdea => exact hz
  J := Nat
  archive := archive
  keys := fun _ => none
  negative := by intro bad; contradiction

/-- The same contributor 15 to thought 16 is tested at both dates.
The III.9 probe reads it in the very history used for action. -/
theorem measured : ReturningPleasure.Registration trial action 5 := by
  refine ⟨⟨15,15,?_,id,?_,?_,?_⟩,rfl,?_⟩
  · exact ((controlled 0 2 true) () 6 rfl ⟨rfl,.inr (.inl rfl)⟩).choose_spec.2
  · exact fun _ _ => ⟨.inr (.inr rfl),.inr rfl⟩
  · obtain ⟨req,law,mind,rest⟩ := tracking.ready 5
    exact ⟨req,law,mind,tracking.uses req law mind,rest⟩
  · rintro ⟨req,law,mind,miss,_⟩
    exact miss (tracking.uses req law mind)
  intro u k via w act here works
  have eq : 15 = u + 10 := Option.some.inj (via.2 True)
  have id : u = 5 := by omega
  subst u
  apply (tracking.read w act here works).trans
  change acts w 15 16 ↔ acts w 5 6
  simp [acts,live]

/-- A reservation 8 and free time 9 secure the room 2.
The original piece 3 requires the reservation and either that
same time or a distinct availability 10. -/
def schedule (same : Bool) : PromotingAction.Plan Nat :=
  { operations := (· = 5)
    key := fun _ => 8
    background := fun _ v => v = 9
    rule := fun y req =>
      (y = 2 ∧ req = pair 8 9) ∨ (y = 3 ∧ req = pair 8 (if same then 9 else 10)) }

def stock (k : Nat) := k = 9
def begun (same : Bool) :=
  issuedAt d account (panel true) 6 5 (schedule same)
    (fun y => archive.met 1 y ∧ y ≠ 3)

abbrev whole (same : Bool) :=
  together (schedule same) stock (begun same) (archive.met 1)

theorem support (same : Bool) : Ready action (schedule same) := by
  refine ⟨⟨?_,?_,fun u _ yes => (AccidentalAffectTests.dated u _).mp yes,
    reading.onTargets _,?_,need true,power 0 true,power 5 true,?_⟩,?_⟩
  · intro y k via
    have eq : y = 15 := (Option.some.inj (via.2 True)).symm
    subst y
    exact ⟨5,rfl,rfl,.edge (by simp [IdeaOrder,ideas,frame,edge,o])⟩
  · rintro _ (rfl : _ = 5) here
    exact here.2.2
  · rintro _ (rfl : _ = 5) _ live
    exact ⟨rfl,.inr (.inl rfl),live⟩
  · rintro _ (rfl : _ = 5)
    exact ((controlled 0 5 true) () 6 rfl ⟨rfl,.inr (.inr rfl)⟩).choose_spec
  rintro _ (rfl : _ = 5)
  refine ⟨⟨pair 8 9,.inl ⟨rfl,rfl⟩,fun k mem ne => mem.resolve_left ne⟩,?_⟩
  rintro _ (⟨_,rfl⟩|⟨bad,_⟩) _
  · exact .inl rfl
  contradiction

theorem attempts (same : Bool) :
    ¬ frame.holds (d.date 5) 3 ∧ ¬ frame.holds (d.date 5) 2 ∧
    (∀ x, archive.met 1 x → RecalledAffect.Image d account ink excludes 1 5 x) ∧
    (∃ c : Occasion d account (panel true) 2 6 true,
      c.date = 5 ∧ c.aim ∧ Begins c (schedule same) ∧ wants c (schedule same)) ∧
    gets (schedule same) (supplied (schedule same) stock (begun same)) 2 ∧
    ¬ gets (schedule same) stock 2 ∧
    (whole same ↔ gets (schedule same) (supplied (schedule same) stock (begun same)) 3) ∧
    (requires (schedule same) 2 3 → whole same) := by
  obtain ⟨images,each,iff,yes⟩ := III.p36 (archive := archive) (check := panel true) ground reg earliest
    ⟨rfl,.inr rfl⟩ (mem 5 (by decide)) (similar true).change.1 fromItem
    (fun _ _ => clear _ _) ⟨2,⟨rfl,.inl rfl⟩,by decide⟩ 6 5 (schedule same) stock
    (by intro u _; exact ⟨(by decide : (8 : Nat) ≠ 9),fun _ _ => Iff.rfl⟩) (by
      rintro y ⟨_,seen⟩ ne
      rw [seen.resolve_right ne]
      exact ⟨trial,action,rfl,measured,support same⟩)
  obtain ⟨act,gain,gap⟩ := each 2 ⟨rfl,.inl rfl⟩ (by decide)
  exact ⟨(by decide : (5 : Nat) ≠ 1),(by unfold cue; decide : ¬ cue 5),images,act,gain,gap,iff,yes 2 ⟨rfl,.inl rfl⟩ (by decide)⟩

/-- The changed schedule leaves every image, calibration, bodily
start and forecast of securing the room intact. -/
theorem differentHours : whole true ∧ ¬ whole false := by
  refine ⟨(attempts true).2.2.2.2.2.2.2 ?_,?_⟩
  · rintro _ (⟨_,rfl⟩|⟨bad,_⟩)
    · exact ⟨pair 8 9,.inr ⟨rfl,rfl⟩,fun _ mem => mem⟩
    contradiction
  intro yes
  obtain ⟨req,(⟨bad,_⟩|⟨_,rfl⟩),all⟩ := yes.1 3 ⟨rfl,.inr rfl⟩
  · contradiction
  rcases all 10 (.inr rfl) with gone|⟨_,_,key⟩
  · exact (by decide : (10 : Nat) ≠ 9) gone
  exact (by decide : (8 : Nat) ≠ 10) key

/-- Contact with 9 produces 8, which is incompatible with 2
in the entire frame. With learning it can nevertheless restore
the pleasure by way of the shared mark. -/
def contrary (z x : Nat) := z = 8 ∧ x = 2
abbrev sad (l : Nat) := new (thinking (day l) account (panel true))
  (thinking (day 2) account (panel true)) 16

theorem substitute :
    (∀ w z x, contrary z x → frame.holds w z → ¬ frame.holds w x) ∧
    (∀ l, stranger l → veto d 1 contrary l 2 ∧
      ¬ RecalledAffect.Image d account ink contrary 1 l 2) ∧
    sad 6 ∧ ¬ sad 5 ∧ moreWays (thinking (day 0) account (panel true))
      (thinking (day 5) account (panel true)) := by
  have stop (l) (yes : stranger l) : veto d 1 contrary l 2 :=
    ⟨8,(AccidentalAffectTests.fresh _ yes).1,rfl,rfl⟩
  have absent (l) (yes : stranger l) := ReturningPleasure.missing trial ground reg
    (ordinary true) (stop l yes) (need true) (power l true)
  refine ⟨?_,fun l yes => ⟨stop l yes,(absent l yes).1⟩,
    (absent 6 (.inr rfl)).2.1.mpr ?_,fun loss => loss.2 (similar true).change.2.2.1,
    oneQuestion d (similar true) (fun _ h => h)⟩
  · rintro w _ _ ⟨rfl,rfl⟩ here there
    change stranger w.2 at here
    change cue w.2 at there
    unfold stranger at here
    unfold cue at there
    omega
  rintro ⟨req,law,all⟩
  exact off 6 (by decide) (show live (true,6) 6 from account.sufficient 6 _ law _ all).2

end Ethica.Proofs.III.ReturningPleasureTests
