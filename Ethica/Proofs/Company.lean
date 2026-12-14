import Ethica.Proofs.Devotion
import Ethica.Proofs.Constancy

namespace Ethica.Proofs.V

open PartIII Affect III.Backing

variable {X P A W : Type} {f : I.Frame X A W} {i : II.Ideas f}

namespace Company

/-- The initial recognition and the reports about other people
can be lost separately. Two descriptions of one companion share a key. -/
noncomputable def grounds (mine : Affect) (news : P → III.Opinion X) (g : X)
    (people : List P) : III.Backing (Option P) :=
  fun key b => match key with
    | none => III.approves b mine
    | some p => p ∈ people ∧ (news p).feels g b

def endures (support : III.Backing (Option P)) (n : Nat) :=
  ∀ lost : List (Option P), lost.length ≤ n → survives support true (· ∈ lost)

def sources (people : List P) := none :: people.map some

theorem distinct (people : List P) (once : people.Nodup) : (sources people).Nodup := by
  suffices (people.map some).Nodup by simp [sources,this]
  induction people with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨new,rest⟩ := List.nodup_cons.mp once
    simp [ih rest,new]

theorem threshold (support : III.Backing (Option P)) (people : List P)
    (once : people.Nodup) (exactly : ∀ key, support key true ↔ key ∈ sources people)
    (n : Nat) : endures support n ↔ n ≤ people.length := by
  have size : (sources people).length = people.length + 1 := by simp [sources]
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro beyond
    obtain ⟨key,yes,missing⟩ := all (sources people) (by omega)
    exact missing ((exactly key).mp yes)
  · intro le lost few
    apply Classical.byContradiction
    intro fails
    have sub : sources people ⊆ lost := by
      intro key mem
      exact Classical.byContradiction fun no => fails ⟨key,(exactly key).mpr mem,no⟩
    have := (distinct people once).length_le_of_subset sub
    omega

variable (mine : Affect) (news : P → III.Opinion X) (g : X)

theorem another (people : List P) (y : P) (sees : (news y).pictured g true) :
    firmer (grounds mine news g people) (grounds mine news g (y :: people)) true ↔
      ¬ (news y).reason.lost g ∧ y ∉ people := by
  have step : grounds mine news g (y :: people) =
      add (grounds mine news g people) (some y) ((news y).feels g) := by
    funext key b
    cases key with
    | none => simp [grounds,III.Backing.add]
    | some x =>
      by_cases same : x = y
      · subst x
        simp [grounds,III.Backing.add]
      · simp [grounds,III.Backing.add,same]
  rw [step,(III.renewedBacking _ _ _ sees _ (some y)).1]
  have feel := (news y).feelsIff g true
  exact and_congr_right fun kept =>
    ⟨fun absent mem => absent ⟨mem,feel.mpr ⟨sees.1,kept⟩⟩,fun new present => new present.1⟩

end Company

open Company

/-- V.20. The first love is independent of the reports. In this
reading the observer receives just the other students' signs of
joy, retaining their common object. No appeal to equal intensity. -/
theorem p20 (group : P → IV.Student i) (me : IV.Student i)
    (h : I.Ground f) (p : I.Production f) :
    ∃ g, I.Root f g ∧ IV.Highest f g ∧
      (∀ y, sharesRecognition (group y) g) ∧ ¬ resents me g III.blank ∧
      ∀ news : P → III.Opinion X,
        (∀ y, seeks (devotion (group y) g) → seeks (news y).image.observed) →
        (∀ y, ¬ (news y).reason.lost g) →
        let love := grounds (devotion me g) news g
        (∀ y, ¬ 0 < (news y).image.response.pain) ∧
        (∀ people, ¬ divided (love people)) ∧
        (∀ people y, firmer (love people) (love (y :: people)) true ↔ y ∉ people) ∧
        (∀ people, people.Nodup → ∀ n, endures (love people) n ↔ n ≤ people.length) ∧
        ∀ few many, few.Nodup → many.Nodup → few.length < many.length →
          ∃ n, endures (love many) n ∧ ¬ endures (love few) n := by
  obtain ⟨g,r,highest,_,joy,_⟩ := IV.commonStudent h p i group
  refine ⟨g,r,highest,?_,(p18 me h p r III.blank (fun _ _ _ => rfl)).2.2,?_⟩
  · intro y Z D c other e gap a event
    exact (IV.educationalExchange e gap).1 _ ((IV.exerciseIff _ _).mp ((joy y).2 a event).2)
  intro news reports kept love
  have own := firstLove me h p r
  have sees (y : P) : (news y).pictured g true := by
    refine ⟨reports y (by rw [firstLove _ h p r]; exact Nat.zero_lt_one),?_⟩
    exact Classical.byContradiction fun none => kept y fun t here names =>
      (none ⟨t,here,names⟩).elim
  have glad (y : P) : (news y).feels g true :=
    ((news y).feelsIff g true).mpr ⟨(sees y).1,kept y⟩
  have safe (y : P) : ¬ 0 < (news y).image.response.pain := by
    let d := (news y).image
    have copy := III.imitationDisplay d.toDisplay d.alike d.accurate d.openMarks
    exact fun pain => Nat.lt_asymm (copy.1.mpr (sees y).1)
      ((d.own.direction d.received).2.2.2.mp pain)
  have bound (people : List P) (once : people.Nodup) (n : Nat) :
      endures (love people) n ↔ n ≤ people.length := by
    apply threshold _ people once _ n
    rintro (_|y)
    · simp [love,grounds,own,III.approves,seeks,positive,sources]
    · simp [love,grounds,glad,sources]
  refine ⟨safe,?_,?_,bound,?_⟩
  · rintro people ⟨_,key,hit,_⟩
    cases key with
    | none =>
      change avoids (devotion me g) at hit
      rw [own] at hit
      exact (by decide : ¬ 1 < 0) hit
    | some y => exact safe y hit.2.1
  · intro people y
    exact (another _ news g people y (sees y)).trans (and_iff_right (kept y))
  · intro few many left right more
    exact ⟨many.length,(bound many right _).mpr (Nat.le_refl _),
      fun yes => Nat.not_le_of_gt more ((bound few left _).mp yes)⟩

end Ethica.Proofs.V
