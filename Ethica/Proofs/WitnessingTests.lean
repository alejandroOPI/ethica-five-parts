import Ethica.Proofs.Witnessing
import Ethica.Proofs.OutlookTests
import Ethica.Proofs.EchoTests

namespace Ethica.Proofs.III.WitnessingTests

open PartIII Affect EchoTests OutlookTests EndeavourTests ImitationTests

noncomputable section

/-- The observer is person 1, the beloved is person 3, and person 5
sends two marks. Together the marks close one possibility. A remembered
deed, when present in a report, explains the first mark alone. -/
def story (deed : Bool) : Testimony (both false) (3 : Nat) 5 where
  different := by decide
  now := 1
  acted t := t = 0 ∧ deed = true
  explains _ c := c = true
  direct _ := True
  memory _ _ := False

def watching (qs : List Nat) (deed complete : Bool) :
    Witnessing (friend qs) (both false) (5 : Nat) where
  outside := by change (5 : Nat) ≠ 1; decide
  report := story deed
  familiar x c := x ≠ (5 : Nat) ∨ c = true ∨ complete = true

theorem incomingHate : (withCauses (both false).observed (· = (3 : Nat))).hate 3 () :=
  ⟨(incoming false).1,3,rfl,rfl⟩

theorem direct (deed : Bool) : (story deed).presented :=
  fun _ _ => Or.inl trivial

theorem free : (story false).unearned := by
  rintro _ _ ⟨_,_,⟨_,bad⟩,_⟩
  exact Bool.false_ne_true bad

theorem remembered : (story true).earned true :=
  ⟨0,Nat.zero_lt_one,⟨rfl,rfl⟩,rfl⟩

def returns (deed : Bool) :=
  (withCauses (both false).response (story deed).names).hate 5 ()

theorem returnsIff (deed : Bool) : returns deed ↔ deed = false := by
  constructor
  · intro back
    cases deed
    · rfl
    obtain ⟨xs,_,b,_,sign⟩ := ((withCausesIff _ _ _ false).mp back).2
    have missing : ¬ ((story true).input (5::xs) true ∧ (story true).input (5::xs) false) :=
      fun h => h.1.2.1 remembered
    have unchanged : (joint false).change ((story true).input (5::xs)) = ⟨0,0⟩ := by
      simp [Disposition.change,joint,body,missing]
    change approves b ((joint false).change ((story true).input (5::xs))) at sign
    rw [unchanged] at sign
    cases b <;> simp [approves,seeks,avoids] at sign
  · rintro rfl
    exact (witnessOutlook (friend [1]) (loves _) (good.sameActivity _) _ _ incomingHate
      (story false) (watching [1] false true)).1 (direct false) free

theorem level (qs : List Nat) (s : Bool → Prop) :
    Witnessing.visible (v := friend qs) (d := both false) s ↔
      1 ∈ qs ∧ s true ∧ s false := by
  change crosses qs ((joint false).number s) ((joint false).number (fun _ => False)) ↔ _
  by_cases all : s true ∧ s false
  · simp only [Disposition.number,joint,body,all,false_and,ite_false]
    change crosses qs 0 1 ↔ 1 ∈ qs ∧ _
    constructor
    · rintro ⟨k,mem,lt,le⟩
      have eq : k = 1 := by omega
      exact ⟨eq ▸ mem,trivial,trivial⟩
    · exact fun h => ⟨1,h.1,Nat.zero_lt_one,Nat.le_refl _⟩
  · simp only [Disposition.number,joint,body,all,false_and,ite_false]
    exact ⟨fun h => (Nat.lt_irrefl _ (crossed _ _ _ h)).elim,fun h => h.2.elim⟩

theorem seesIff (qs : List Nat) :
    Witnessing.visible (v := friend qs) (d := both false) (both false).received ↔ 1 ∈ qs := by
  have eq := ((both false).toDisplay.intact (both false).accurate).mpr (both false).openMarks
  rw [eq]
  exact (level qs _).trans (and_iff_left ⟨shownBoth false true,shownBoth false false⟩)

theorem observerIff (qs : List Nat) (deed complete : Bool) :
    let w := watching qs deed complete
    let d := both false
    (0 < ((friend qs).reaction d.own d.received).pain ↔ 1 ∈ qs) ∧
    (w.hates (5 : Nat) ↔ 1 ∈ qs ∧ deed = false ∧ complete = true) := by
  intro w d
  have h := witnessOutlook (friend qs) (loves _) (good.sameActivity _) _ _ incomingHate (story false) w
  refine ⟨h.2.2.1.trans (seesIff qs),?_⟩
  constructor
  · intro yes
    obtain ⟨visible,xs,_,hit⟩ := h.2.2.2.1.mp yes
    have found := (Witnessing.threshold (d := both false) (loves qs) (good.sameActivity _) _).mp hit
    obtain ⟨_,first,last⟩ := (level qs _).mp found
    have no : deed = false := by
      cases deed
      · rfl
      exact (first.1.2.1 remembered).elim
    have known : (5 : Nat) ≠ 5 ∨ false = true ∨ complete = true := last.2.2.2
    exact ⟨(seesIff _).mp visible,no,(known.resolve_left (fun diff => diff rfl)).resolve_left
      Bool.false_ne_true⟩
  · rintro ⟨mem,rfl,rfl⟩
    have read (x : Nat) : (watching qs false true).reads x :=
      fun _ _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inr rfl)⟩
    exact (h.2.2.2.2.2 (direct false) free (read 3) (read 5)).mpr ((seesIff qs).mpr mem)

/-- The beloved and the observer can disagree in either direction
about whether the beloved gave a reason for the hostility. -/
theorem disagreement :
    let outer := watching [1] false true
    let other := watching [1] true true
    (story true).presented ∧ ¬ (story true).unearned ∧
    outer.report.unearned ∧ ¬ returns true ∧ outer.hates (5 : Nat) ∧
    returns false ∧ ¬ other.hates (5 : Nat) := by
  have no : ¬ (story true).unearned := fun h => h true (shownBoth false true) remembered
  exact ⟨direct true,no,free,fun h => Bool.false_ne_true ((returnsIff _).mp h).symm,
    (observerIff _ _ _).2.mpr ⟨by simp,rfl,rfl⟩,(returnsIff _).mpr rfl,
    fun h => Bool.false_ne_true ((observerIff _ _ _).2.mp h).2.1.symm⟩

/-- Both people share a familiar mark with the observer. The observer
feels the loss but cannot reconstruct it from that mark alone. -/
theorem mereResemblance :
    let w := watching [1] false false
    let d := both false
    returns false ∧ w.report.presented ∧ w.report.unearned ∧
    w.alike (3 : Nat) ∧ w.alike (5 : Nat) ∧
    0 < ((friend [1]).reaction d.own d.received).pain ∧
    ¬ w.hates (5 : Nat) ∧ (watching [1] false true).hates (5 : Nat) := by
  intro w d
  have similar (x : Nat) : w.alike x :=
    ⟨true,shownBoth false true,Or.inr (Or.inl rfl),Or.inr (Or.inl rfl)⟩
  exact ⟨(returnsIff _).mpr rfl,direct false,free,similar 3,similar 5,
    (observerIff [1] false false).1.mpr (by simp),
    fun h => Bool.false_ne_true ((observerIff _ _ _).2.mp h).2.2,
    (observerIff _ _ _).2.mpr ⟨by simp,rfl,rfl⟩⟩

/-- The observer recognizes both marks, yet asking only about the
second possibility misses the fall from one to zero. -/
theorem wrongQuestion :
    let w := watching [2] false true
    let d := both false
    returns false ∧ 0 < d.response.pain ∧
    w.input [(5 : Nat)] = d.received ∧
    ¬ 0 < ((friend [2]).reaction d.own d.received).pain ∧ ¬ w.hates (5 : Nat) := by
  intro w d
  have read (x : Nat) : w.reads x :=
    fun _ _ => ⟨Or.inr (Or.inr rfl),Or.inr (Or.inr rfl)⟩
  have absent : 1 ∉ ([2] : List Nat) := by decide
  have h := observerIff [2] false true
  exact ⟨(returnsIff _).mpr rfl,imitated false,
    w.allMarks.mpr ⟨direct false,free,read 3,read 5⟩,
    fun yes => absent (h.1.mp yes),fun yes => absent (h.2.mp yes).1⟩

/-- Person 5 supplies one sign directly. Person 7 recalls the other
from an earlier occasion. Both marks are familiar to the observer. -/
def divided : Witnessing (friend [1]) (both false) (5 : Nat) := { watching [1] false true with
  report := { story false with
    direct c := c = true
    memory _ := Sum.elim (· = (7 : Nat)) (· = false) } }

theorem dividedInput (xs : List Nat) (c : Bool) :
    divided.input xs c ↔ (if c then 5 else 7) ∈ xs := by
  have shown : (both false).shown c := shownBoth false c
  have received : (both false).received c := by
    rw [((both false).toDisplay.intact (both false).accurate).mpr (both false).openMarks]
    exact shown
  constructor
  · rintro ⟨⟨_,_,x,mem,gave⟩,_⟩
    rcases (divided.report.supplied x c).mp gave with ⟨eq,h,_⟩ | ⟨_,_,_,eq,h⟩
    · change x = (5 : Nat) at eq
      change c = true at h
      subst c x
      exact mem
    · change x = (7 : Nat) at eq
      change c = false at h
      subst c x
      exact mem
  · intro mem
    have known (x : Nat) : divided.shares x c :=
      ⟨Or.inr (Or.inr rfl),Or.inr (Or.inr rfl)⟩
    refine ⟨⟨received,free c shown,_,mem,?_⟩,known 3,known 5⟩
    apply (divided.report.supplied _ _).mpr
    cases c
    · exact Or.inr ⟨by change (7 : Nat) ≠ 3; decide,0,Nat.zero_lt_one,rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl,shown⟩

theorem needsBoth (xs : List Nat) : divided.notices xs ↔ 5 ∈ xs ∧ 7 ∈ xs := by
  have test := (Witnessing.threshold (d := both false) (loves [1]) (good.sameActivity _)
    (divided.input xs)).trans (level [1] _)
  exact test.trans ((and_iff_right (by simp)).trans
    (and_congr (dividedInput xs true) (dividedInput xs false)))

theorem sharedBlame :
    ¬ divided.report.presented ∧ ¬ divided.notices [(5 : Nat)] ∧
    ¬ divided.notices [(7 : Nat)] ∧ divided.hates (5 : Nat) ∧ divided.hates (7 : Nat) := by
  have notAll : ¬ divided.report.presented := by
    intro clear
    rcases clear false (shownBoth false false) with no | ⟨_,_,bad,_⟩
    · exact Bool.false_ne_true no
    · exact (by decide : (5 : Nat) ≠ 7) bad
  have alone (x : Nat) : ¬ divided.notices [x] := by
    intro hit
    obtain ⟨a,b⟩ := (needsBoth [x]).mp hit
    exact (by decide : (5 : Nat) ≠ 7) ((List.mem_singleton.mp a).trans (List.mem_singleton.mp b).symm)
  have seen := (seesIff [1]).mpr (by simp)
  have criterion := (witnessOutlook (friend [1]) (loves _) (good.sameActivity _) _ _ incomingHate
    (story false) divided).2.2.2.1
  exact ⟨notAll,alone 5,alone 7,
    criterion.mpr ⟨seen,[(7 : Nat)],alone _,(needsBoth [5,7]).mpr (by decide)⟩,
    (divided.observer (loves _) (good.sameActivity _) (imitated false) (7 : Nat)).mpr
      ⟨seen,[(5 : Nat)],alone _,(needsBoth [7,5]).mpr (by decide)⟩⟩

end
end Ethica.Proofs.III.WitnessingTests
