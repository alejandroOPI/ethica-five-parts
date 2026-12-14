import Ethica.Proofs.Blame
import Ethica.Proofs.OutlookTests
import Ethica.Proofs.EchoTests

namespace Ethica.Proofs.III.BlameTests

open PartIII Affect OutlookTests ReversalTests EndeavourTests

noncomputable section

open Classical in
/-- The message alone costs one possibility. The sender's manner
can make it cost a second, but has no effect without the message. -/
def loss : Disposition Bool where
  State := Choice
  a := levels
  state signs := if signs false then (if signs true then low else mid) else high
  fixed := by rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> rfl

def pair : Rehearsal where
  toDisplay := { EchoTests.display false with
    own := loss
    depicted := loss
    sameBody := by rintro ⟨_|_,_|_⟩ <;> rfl }
  alike _ := ⟨⟨id,fun _ h => h,fun _ _ _ _ h => h⟩,⟨id,fun _ h => h,fun _ _ _ _ h => h⟩⟩
  accurate c _ := EchoTests.shownBoth false c
  openMarks _ _ := id

/-- The beloved is 3 in the observer's description. The initiator
5 supplies the manner and the messenger 6 supplies the words. -/
def sources : Testimony pair (3 : Nat) 5 where
  different := by decide
  now := 1
  acted _ := False
  explains _ _ := False
  direct c := c = true
  memory _ := Sum.elim (· = (6 : Nat)) (· = false)

def eye (qs : List Nat) : Witnessing (friend qs) pair (5 : Nat) where
  outside := by change (5 : Nat) ≠ 1; decide
  report := sources
  familiar _ _ := True

variable (qs xs : List Nat)

theorem reads (x : Nat) : (eye qs).reads x := fun _ _ => ⟨trivial,trivial⟩

theorem same : (eye qs).agrees sources :=
  (eye qs).agreement (reads qs _) (reads qs _)

theorem original : (withCauses pair.observed (· = (3 : Nat))).hate 3 () := by
  apply (withCausesIff _ _ _ false).mpr
  have all (c : Bool) : pair.shown c := EchoTests.shownBoth false c
  change 0 < (loss.change pair.shown).pain ∧ _
  simp only [Disposition.change,loss,all false,all true,ite_false,ite_true]
  exact ⟨by change 0 < 3 - 0; decide,trivial⟩

theorem hurt : 0 < pair.response.pain :=
  (imitationDisplay pair.toDisplay pair.alike pair.accurate pair.openMarks).2.2.2.mpr original.1

theorem signs (c : Bool) : sources.input xs c ↔ (if c then 5 else 6) ∈ xs := by
  have hit : pair.shown c := EchoTests.shownBoth false c
  constructor
  · rintro ⟨_,_,x,mem,yes⟩
    rcases (sources.supplied x c).mp yes with ⟨rfl,h,_⟩|⟨_,_,_,eq,h⟩
    · change c = true at h
      subst c
      exact mem
    · change c = false at h
      change x = 6 at eq
      subst c x
      exact mem
  · intro mem
    refine ⟨?_,?_,_,mem,(sources.supplied _ c).mpr ?_⟩
    · rw [(pair.toDisplay.intact pair.accurate).mpr pair.openMarks]; exact hit
    · rintro ⟨_,_,bad,_⟩; exact bad
    · cases c
      · exact Or.inr ⟨by decide,0,Nat.zero_lt_one,rfl,rfl⟩
      · exact Or.inl ⟨rfl,rfl,hit⟩

theorem size : pair.own.number (sources.input xs) =
    if 6 ∈ xs then (if 5 ∈ xs then 0 else 1) else 2 := by
  change loss.number (sources.input xs) = _
  by_cases a : 6 ∈ xs <;> by_cases b : 5 ∈ xs <;>
    simp [Disposition.number,loss,signs,a,b] <;> rfl

theorem initial : pair.own.number (fun _ => False) = 2 := by
  change loss.number _ = _
  simp only [Disposition.number,loss,ite_false]; rfl

theorem result : sources.repeats xs ↔ 6 ∈ xs := by
  have h := Testimony.repeatsLoss (v := friend [1]) (sender := (5 : Nat)) sources hurt xs
  refine h.trans ?_
  change (pair.own.number (sources.input xs) < pair.own.number (fun _ => False)) ↔ _
  rw [size,initial]
  by_cases a : 6 ∈ xs <;> by_cases b : 5 ∈ xs <;> simp [a,b]

theorem notSender : ¬ sources.names 5 := by
  rintro ⟨xs,no,yes⟩
  exact no ((result _).mpr (by simpa using (result _).mp yes))

theorem visible : Witnessing.visible (v := friend qs) (d := pair) pair.received ↔
    crosses qs 0 2 := by
  have endAt : pair.own.number pair.received = 0 := by
    rw [(pair.toDisplay.intact pair.accurate).mpr pair.openMarks]
    have all (c : Bool) : pair.shown c := EchoTests.shownBoth false c
    change loss.number pair.shown = 0
    simp only [Disposition.number,loss,all false,all true,ite_true]; rfl
  unfold Witnessing.visible
  rw [initial,endAt]

theorem detects : (eye qs).notices xs ↔
    crosses qs (if 6 ∈ xs then (if 5 ∈ xs then 0 else 1) else 2) 2 := by
  refine (Witnessing.threshold (d := pair) (loves qs) (good.sameActivity _) _).trans ?_
  unfold Witnessing.visible
  rw [same qs xs]
  change crosses qs (pair.own.number (sources.input xs)) (pair.own.number (fun _ => False)) ↔ _
  rw [size,initial]

theorem coarse : (eye [1]).notices xs ↔ 6 ∈ xs ∧ 5 ∈ xs := by
  rw [detects]
  by_cases a : 6 ∈ xs <;> by_cases b : 5 ∈ xs <;> simp [crosses,a,b]

theorem fine : (eye [1,2]).tracks := by
  refine ((eye [1,2]).tracksIff (loves _) (good.sameActivity _) hurt _ (same _)).mpr ?_
  intro xs
  change (eye [1,2]).notices (show List Nat from xs) ↔ sources.repeats (show List Nat from xs)
  change List Nat at xs
  rw [detects,result]
  by_cases a : 6 ∈ xs <;> by_cases b : 5 ∈ xs <;> simp [crosses,a,b]

theorem crossesTwo : crosses qs 0 2 ↔ 1 ∈ qs ∨ 2 ∈ qs := by
  constructor
  · rintro ⟨k,h,lo,hi⟩
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> simp [h]
  · rintro (h|h)
    · exact ⟨1,h,by decide,by decide⟩
    · exact ⟨2,h,by decide,by decide⟩

/-- In the two-loss example the recipient always blames just the
messenger. Classify the witness for every list of tests, including
repeated, irrelevant and absent questions. -/
theorem verdict (x : Nat) :
    ((withCauses pair.response sources.names).hate x () ↔ x = 6) ∧
    ((eye qs).hates x ↔ (x = 6 ∧ (1 ∈ qs ∨ 2 ∈ qs)) ∨
      (x = 5 ∧ 1 ∈ qs ∧ 2 ∉ qs)) := by
  have second : crosses qs 1 2 ↔ 2 ∈ qs := by
    constructor
    · rintro ⟨k,h,lo,hi⟩
      rwa [show 2 = k by omega]
    · exact fun h => ⟨2,h,by decide,by decide⟩
  have none : ¬ crosses qs 2 2 := fun h => Nat.lt_irrefl _ (crossed _ _ _ h)
  have test (ys : List Nat) : (eye qs).notices ys ↔
      6 ∈ ys ∧ (2 ∈ qs ∨ 5 ∈ ys ∧ 1 ∈ qs) := by
    rw [detects]
    by_cases a : 6 ∈ ys <;> by_cases b : 5 ∈ ys <;>
      simp [a,b,none,crossesTwo,second,or_comm]
  constructor
  · refine (withCausesIff pair.response sources.names x false).trans ?_
    constructor
    · rintro ⟨_,ys,miss,hit⟩
      exact ((List.mem_cons.mp ((result _).mp hit)).resolve_right
        (fun h => miss ((result _).mpr h))).symm
    · rintro rfl
      exact ⟨hurt,[],fun h => by simpa using (result []).mp h,(result _).mpr (by simp)⟩
  · refine ((eye qs).observer (loves _) (good.sameActivity _) hurt x).trans ?_
    rw [visible,crossesTwo]
    constructor
    · rintro ⟨seen,ys,miss,hit⟩
      change List Nat at ys
      have no := mt (test ys).mpr miss
      have yes := (test (x :: ys)).mp hit
      simp only [List.mem_cons] at yes
      rcases yes with ⟨hx|six,more⟩
      · exact Or.inl ⟨hx.symm,seen⟩
      · have two : 2 ∉ qs := fun h => no ⟨six,Or.inl h⟩
        obtain ⟨hx|five,one⟩ := more.resolve_left two
        · exact Or.inr ⟨hx.symm,one,two⟩
        · exact (no ⟨six,Or.inr ⟨five,one⟩⟩).elim
    · rintro (⟨rfl,seen⟩|⟨rfl,one,two⟩)
      · exact ⟨seen,[(5 : Nat)],fun h => (by simpa using ((test [5]).mp h).1),
          (test [6,5]).mpr (by simpa [or_comm] using seen)⟩
      · exact ⟨Or.inl one,[(6 : Nat)],fun h => (by simpa [two] using ((test [6]).mp h).2),
          (test [5,6]).mpr (by simp [one])⟩

theorem difference :
    ¬ (withCauses pair.response sources.names).hate 5 () ∧
    0 < ((friend [1]).reaction pair.own pair.received).pain ∧
    0 < ((friend [1,2]).reaction pair.own pair.received).pain ∧
    (eye [1]).hates (5 : Nat) ∧ ¬ (eye [1,2]).hates (5 : Nat) := by
  have both (questions : List Nat) (one : 1 ∈ questions) :=
    (Witnessing.threshold (d := pair) (loves questions) (good.sameActivity _) pair.received).mpr
      ((visible questions).mpr ⟨1,one,Nat.zero_lt_one,by decide⟩)
  have no : ¬ (withCauses pair.response sources.names).hate 5 () :=
    fun yes => notSender ((withCausesIff _ _ _ false).mp yes).2
  have sparse := both [1] (by simp)
  have exactTest := (eye [1]).extraBlame (loves _) (good.sameActivity _) hurt _ (same _) (5 : Nat) notSender
  refine ⟨no,sparse,both [1,2] (by simp),exactTest.mpr ⟨sparse,[(6 : Nat)],
    (result [6]).mpr (by decide),fun sees => ?_,(coarse [5,6]).mpr (by decide),?_⟩,?_⟩
  · exact (by decide : (5 : Nat) ∉ [6]) ((coarse [6]).mp sees).2
  · have a := size [5,6]
    have b := size [6]
    simp at a b
    change pair.own.number (sources.input [5,6]) < pair.own.number (sources.input [6])
    rw [a,b]; decide
  · intro hate
    exact no (((eye [1,2]).transfer (loves _) (good.sameActivity _) _ original _ (same _) fine (5 : Nat)).mp hate).2

end
end Ethica.Proofs.III.BlameTests
