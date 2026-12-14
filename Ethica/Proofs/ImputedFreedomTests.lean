import Ethica.Proofs.ImputedFreedom
import Ethica.Proofs.ChangedAttributionTests
import Ethica.Proofs.EncounterJudgmentTests

namespace Ethica.Proofs.III.ImputedFreedomTests

open I I.Witness II EncounterJudgment EncounterJudgmentTests
  ChangedAttribution ImputedFreedom ChangedAttributionTests

def actor (z : Nat) := decide (z = 4)

abbrev simple := portrait acts true order.history 4 actor (alone false)
abbrev complex := portrait acts true order.history 4 actor (together false true)

/-- II.35S. One accessible entry names the act of 4. The next
names a determinant. The act was determined throughout. -/
theorem review :
    simple.free true ∧ complex.compelled true ∧ ¬ independent order.history 4 true ∧
      ∃ z, determinesAt order.history 4 z true ∧ complex.action (actor z) ∧
        ¬ simple.action (actor z) := by
  obtain ⟨first,actual,later⟩ := attribution
  obtain ⟨free,forced,driver⟩ := revision acts true order.history 4 actor
    (fun _ permitted k yes => Or.inl (permitted k yes)) first later
    (fun _ _ k _ => blocked.1 k) (fun z role => by simp [actor,role.1])
  exact ⟨free,forced,actual,driver⟩

def focus (up : Bool) (picture : ActImage Bool) (keep : Bool → Prop) :=
  (music up).view (report (music up) true picture keep)

/-- Both musicians are active. Compare two ways of attending to
the very same evidence about how the first musician came to act. -/
theorem comparison (up : Bool) (keep : Bool → Prop) :
    let c := focus up simple keep
    let d := focus up complex keep
    (∀ t, c.attachment true up t ∧ (d.attachment true up t ↔ keep t)) ∧
    (∀ t, d.attachment false up t) ∧
    (properPart (d.attachment true up) (c.attachment true up) ↔ ∃ t, ¬ keep t) ∧
    ∀ (u : Division c up) (v : Division d up) (ts : List Bool),
      ts ≠ [] → v.total ts = u.total ts → v.strength true ts < u.strength true ts := by
  obtain ⟨all,⟨y,ne,_,other⟩,part,share⟩ := III.p49 (music up) true
    simple complex review.1 review.2.1 (works up true) (fun _ => rfl)
    (fun y _ _ => ⟨works _ y,by cases y <;> intro t <;> rfl⟩) keep
  cases y
  · exact ⟨all,other,part,share⟩
  contradiction

def both (_ : Bool) := True

theorem retain (up : Bool) :
    let c := focus up simple both
    let d := focus up complex both
    (∀ t, c.attachment true up t ∧ ¬ c.attachment false up t ∧
      d.attachment true up t ∧ d.attachment false up t) ∧
    ¬ properPart (d.attachment true up) (c.attachment true up) := by
  intro c d
  obtain ⟨all,other,part,_⟩ := comparison up both
  refine ⟨fun t => ⟨(all t).1,?_,(all t).2.mpr trivial,other t⟩,?_⟩
  · intro old
    have absence := (omitted (music up) true simple both t false rfl).mpr
      (by
        rintro (⟨no,_⟩|⟨ne,uses⟩)
        · contradiction
        exact ne (review.1.2 _ uses))
    obtain ⟨v,same,missing⟩ := absence
    exact missing ((music up).required _ _
      ((V.Context.attachmentIff _ _ _ _).mp old).2 v same)
  · intro shrink
    obtain ⟨_,no⟩ := part.mp shrink
    exact no trivial

theorem replace (up : Bool) :
    let keep := fun t => t = true
    let c := focus up simple keep
    let d := focus up complex keep
    d.attachment true up true ∧ ¬ d.attachment true up false ∧
    properPart (d.attachment true up) (c.attachment true up) := by
  obtain ⟨all,_,part,_⟩ := comparison up (· = true)
  exact ⟨(all true).2.mpr rfl,fun yes => Bool.false_ne_true ((all false).2.mp yes),
    part.mpr ⟨false,Bool.false_ne_true⟩⟩

def initial (up : Bool) : Division (focus up simple both) up where
  units _ := [true,true]
  support t _ actor := by
    obtain ⟨yes,no,_⟩ := (retain up).1 t
    cases actor
    · exact iff_of_false (by decide) (fun cause =>
        no ((V.Context.attachmentIff _ _ _ _).mpr
          ⟨((V.Context.attachmentIff _ _ _ _).mp yes).1,cause⟩))
    exact iff_of_true (by decide) ((V.Context.attachmentIff _ _ _ _).mp yes).2

def finalCredit (up : Bool) : Division (focus up complex both) up where
  units _ := [true,false]
  support t _ actor := by
    obtain ⟨_,_,left,right⟩ := (retain up).1 t
    have credit : (focus up complex both).attachment actor up t := by
      cases actor
      · exact right
      exact left
    exact iff_of_true (by cases actor <;> decide)
      ((V.Context.attachmentIff _ _ _ _).mp credit).2

theorem conserved (up : Bool) :
    (finalCredit up).strength true [true,false] < (initial up).strength true [true,false] := by
  apply (comparison up both).2.2.2 _ _ _ (by decide)
  cases up <;> rfl

open SharedTransitionTests ThirdPartyCause ThirdPartyCauseTests

/-- The determinant is still identified, and both interventions are
pictured. The observer cares about an ability that depends only on
the first musician's participation. -/
def singleLevel (up : Bool) (s : Bool × Bool) := if s.1 = up then 1 else 0

def solo (up : Bool) : Series Nat Bool (Bool × Bool) Nat Bool :=
  { music up with
    count := singleLevel up
    options := fun s => options (singleLevel up s)
    trial := fun s => read (singleLevel up s)
    size := fun _ => size _
    reports := fun _ => graded _ (size _) }

theorem irrelevant (up : Bool) (t : Bool) :
    let r := solo up
    let note := ImputedFreedom.report r true complex both
    complex.compelled true ∧ r.identifies note false t ∧
    (r.view note).attachment true up t ∧ ¬ (r.view note).attachment false up t := by
  intro r note
  obtain ⟨y,ne,via⟩ := review.2.1
  have drive : complex.action false := by cases y <;> first | exact via | contradiction
  have active := tracksActor r true complex both t false rfl (.inr ⟨Bool.false_ne_true,drive⟩)
  have main := tracksActor r true complex both t true rfl (.inl ⟨rfl,.inr trivial⟩)
  have good : r.effective true up := by
    have separated : crosses [1,2] 0 1 := ⟨1,by simp,by decide,by decide⟩
    intro v acts
    rcases v with ⟨_|_,_|_⟩ <;> cases up <;>
      simp [r,solo,music,duet,Picture.depicts,turns,Picture.legible,separates,
        singleLevel,separated] at *
  refine ⟨review.2.1,active,(r.identified note t good).mpr main,?_⟩
  intro attached
  obtain ⟨a,eq,why⟩ := ((V.Context.attachmentIff _ _ _ _).mp attached).2
  change (t,note t (r.scene t)) = a at eq
  subst a
  obtain ⟨dir,_,_,diff⟩ := why (r.scene t) rfl
  have same : r.power (r.p.without (r.scene t) false) = r.power (r.scene t) := rfl
  rw [same] at diff
  cases dir <;> exact Nat.lt_irrefl _ diff

end Ethica.Proofs.III.ImputedFreedomTests
