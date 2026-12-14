import Ethica.Proofs.ActiveChange
import Ethica.Proofs.ConsequenceTests
import Ethica.Proofs.ReflectionTests

namespace Ethica.Proofs.III.ActiveChangeTests

open ActiveChange ConsequenceTests PartII

/-- Even the poorer report can fully support the true judgment
that a distinction was lost. -/
theorem drop (s : Pair) :
    growth limited.signal full.signal s ∧
    judged limited.signal s (growth limited.signal full.signal) := by
  have change (u : Pair) : growth limited.signal full.signal u := by
    refine ⟨preserves (fun _ _ eq => congrArg Prod.fst eq) _,fun w => w.2 = u.2,
      fun _ same => (congrArg Prod.snd same).symm,fun prior => ?_⟩
    have ne : (!u.2) = u.2 := prior (u.1,!u.2) rfl
    cases h : u.2 <;> rw [h] at ne <;> cases ne
  exact ⟨change s,(judgedIff _ _ _).mpr ⟨change s,fun u v _ =>
    propext ⟨fun _ => change v,fun _ => change u⟩⟩⟩

/-- Joint coverage is consistent with loss. Effect 12 can still be
explained through the subject, while 15 cannot. -/
theorem dividedLoss (s : Pair) :
    let r := run id split
    growth limited.signal full.signal s ∧
    covers r 9 full.signal limited.signal s ∧
    r.acts limited.signal 9 12 ∧ r.suffers limited.signal 9 15 ∧
    ¬ II.Adequate limited ∧ ¬ r.readsNeeds 9 := by
  intro r
  have scope : covers r 9 full.signal limited.signal s := fun t _ same => combined s t same
  have down := (drop s).1
  have result := origin r 9 full.signal s (DeterminationTests.laws edge) product viewer
    limited (visible _ _) held rfl down scope
  have act := divided.2.2.2.2.2.1
  exact ⟨down,scope,act,divided.2.2.2.2.2.2.1,result.2.1,
    fun all => result.2.2 all ⟨12,act⟩⟩

/-- Require each output to preserve the whole input and no action
from this same source survives the loss. -/
theorem wholeLoss (s : Pair) :
    let r := run id (fun _ => id)
    growth limited.signal full.signal s ∧ r.readsNeeds 9 ∧
    (∃ y, r.suffers limited.signal 9 y) ∧ ¬ ∃ y, r.acts limited.signal 9 y := by
  intro r
  have down := (drop s).1
  have recover := r.combine 9 (DeterminationTests.laws edge).cognition
    (complete id) ((made _ _ 12).mpr (Or.inl rfl))
  have result := origin r 9 full.signal s (DeterminationTests.laws edge) product viewer
    limited (visible _ _) held rfl down (fun t _ same => recover s t same)
  exact ⟨down,complete id,result.1,result.2.2 (complete id)⟩

/-- The two outputs can also erase the very same distinction.
The judgment of loss remains adequate and every consequence still
has a law. Without coverage, III.1 alone cannot exclude this case. -/
theorem hiddenLoss (s : Pair) :
    let r := run id (fun _ => first)
    judged limited.signal s (growth limited.signal full.signal) ∧
    r.produces 9 12 ∧ r.produces 9 15 ∧
    (∀ y, r.produces 9 y → r.acts limited.signal 9 y) ∧
    ¬ covers r 9 full.signal limited.signal s := by
  intro r
  have all (y) (hit : r.produces 9 y) : r.acts limited.signal 9 y := by
    apply Classical.byContradiction
    exact fun no => erased.2.2.2.2.2.2 ⟨y,(r.partialIff _ hit).mpr no⟩
  exact ⟨(drop s).2,erased.2.2.1,erased.2.2.2.1,all,fun scope => by
    rcases families r 9 full.signal limited.signal s .pain
      (fun _ => (drop s).1) scope all with eq|eq <;> cases eq⟩

open StrivingTests I.Witness V

theorem reflective :
    let joy := contemplativeJoy experience play state blank
    let desire := prompted experience play state 2
    let r := record (f := frame) reflected (fun flag => if flag then joy else desire)
    ∃ y, frame.cause 9 y ∧ r.acts reflected 9 y ∧ r.suffers blank 9 y ∧
      (∀ t, r.effect 9 y t (9,some true) ↔ joy t) ∧
      (∀ t, r.effect 9 y t (9,some false) ↔ desire t) ∧
      joy experience.here ∧ desire experience.here :=
  exercise experience play state laws alive corresponds localEvidence canRemove (a := 2) rfl

/-- Trading one distinction for another neither raises nor lowers
the information order. The plan uses the lost bit, and the resulting
difficulty is visible in an actual consequence. -/
theorem exchange :
    let r := run id split
    let s : Pair := (true,true)
    ¬ growth Prod.fst Prod.snd s ∧ ¬ growth Prod.snd Prod.fst s ∧
    ∃ y, ∃ t : Pair, ¬ t.2 = true ∧ s.1 = t.1 ∧ r.suffers Prod.fst 9 y ∧
      r.effect 9 y s ≠ r.effect 9 y t := by
  intro r s
  have ready : knows Prod.snd s (fun t => t.2 = true) := fun _ eq => eq.symm
  have missing : ¬ knows Prod.fst s (fun t => t.2 = true) :=
    fun h => Bool.false_ne_true (h (true,false) rfl)
  have effort : Motivated play observer.mind alone :=
    ⟨_,(strivingProfile play laws _ _).mpr rfl,.attempt none⟩
  obtain ⟨_,y,t,_,_,no,same,passive,diff⟩ := blocked r 9 Prod.snd Prod.fst s play laws
    observer.mind (u := alone) effort (fun _ => id) (fun _ t => t.2 = true)
    (fun _ _ _ => ready) missing
    (fun _ _ _ t _ eq yes => Eq.mp (congrArg (fun w : Pair => w.2 = true)
      (combined s t eq)) yes)
  refine ⟨?_,fun g => missing (g.1 _ ready),y,t,no,same,passive,diff⟩
  intro g
  have left : knows Prod.fst s (fun t => t.1 = true) := fun _ eq => eq.symm
  exact Bool.false_ne_true (g.1 _ left (false,true) rfl)

end Ethica.Proofs.III.ActiveChangeTests
