import Ethica.Proofs.ThirdPartyCause
import Ethica.Proofs.SharedTransitionTests
import Ethica.Proofs.ResemblingAffectTests

namespace Ethica.Proofs.III.ThirdPartyCauseTests

open I II PowerVariation AccidentalAffect AccidentalAffectTests
  SharedTransition SharedTransitionTests ThirdPartyCause

/-- The recipient as pictured is the pianist in the experiment of
III.15–16. Two different actors can each occasion the gain of 6 and
the loss of 7. With neither actor the comparison is trial 0. -/
def report : Picture (Option Bool) Bool where
  prior _ := none
  active s y := s = some y
  without s y := if s = some y then none else s
  absent := by intro s y; split <;> simp_all
  others := by intro s y z diff; split <;> simp_all

def actorId (actor : Bool) : Nat := if actor then 2 else 9
def token (actor : Bool) : Nat := if actor then 4 else 8

def index : Option Bool → Nat
  | none => 0
  | some true => 2
  | some false => 5

def count (up : Bool) (s : Option Bool) := if s.isSome = up then 1 else 0

theorem intervention (up actor : Bool) :
    Incidental d account (panel up) ink excludes 0 4 (if actor then 3 else 6)
      1 (index (some actor)) (actorId actor) (token actor) (topic up) := by
  cases actor
  · exact (ResemblingAffectTests.transfer up).2.2.2.2.2.2.2.1
  exact ordinary up

private theorem singleton {p : Nat → Prop} {e : Nat} (only : ∀ z, p z → z = e)
    (yes : p e) : Capacity p 1 := by
  refine ⟨⟨fun _ => e,fun _ => yes,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩
  rintro n ⟨f,has,inj⟩
  apply Nat.le_of_not_lt
  intro many
  have eq := inj ((only _ (has ⟨0,by omega⟩)).trans (only _ (has ⟨1,many⟩)).symm)
  exact (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val eq)

private theorem empty {p : Nat → Prop} {e : Nat} (only : ∀ z, p z → z = e)
    (no : ¬ p e) : Capacity p 0 := by
  refine ⟨⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩,?_⟩
  rintro n ⟨f,has,_⟩
  exact Nat.le_of_not_lt (fun pos => no (only _ (has ⟨0,pos⟩) ▸ has ⟨0,pos⟩))

/-- The depicted capacities come from the controlled bodily shifts,
rather than an assigned sign for either person. -/
theorem measuredBody (up : Bool) (s : Option Bool) :
    Capacity (bodily (day (index s)) account (panel up)) (count up s) := by
  have unique (n z) (yes : bodily (day n) account (panel up) z) : z = (topic up).effect := yes.1
  cases s with
  | none =>
    have change := (intervention up true).change.2.1
    cases up
    · exact singleton (unique 0) change.1
    exact empty (unique 0) change.2
  | some actor =>
    have change := (intervention up actor).change.2.1
    cases up
    · exact empty (unique _) change.2
    exact singleton (unique _) change.1

theorem measuredMind (up : Bool) (s : Option Bool) :
    Capacity (thinking (day (index s)) account (panel up)) (count up s) := by
  simpa only [Capacity,thresholds ground (need up) (power (index s) up)] using measuredBody up s

/-- At level one the III.19 channel registers the pictured person's
ability exactly, both as bodily response and as corresponding thought. -/
theorem registers (up : Bool) (s : Option Bool) :
    (channel.exercise 1 (count up s) ↔ Fits (bodily (day (index s)) account (panel up)) 1) ∧
    (channel.exercise 1 (count up s) ↔ Fits (thinking (day (index s)) account (panel up)) 1) :=
  channel.question ground (need up) (power _ _) (measuredBody up s) 1

theorem depicted (up actor : Bool) : report.depicts (count up) (some actor) actor up := by
  have strict : turns up (count up none) (count up (some actor)) := by
    have gain := oneQuestion d (intervention up actor) (fun _ h => h)
    cases up
    · obtain ⟨k,yes,no⟩ := gain
      have enough := (measuredMind false none).2 k yes
      have missing := mt (fitsIffCount (measuredMind false (some actor)) k).mpr no
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge missing) enough
    · obtain ⟨k,yes,no⟩ := gain
      have enough := (measuredMind true (some actor)).2 k yes
      have missing := mt (fitsIffCount (measuredMind true none) k).mpr no
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge missing) enough
  exact ⟨rfl,strict,by simpa only [report,ite_true] using strict⟩

theorem resolved (up actor : Bool) : report.legible (count up) [1] actor (some actor) := by
  have one : crosses [1] 0 1 := ⟨1,by simp,by decide,by decide⟩
  cases up <;> simp [Picture.legible,separates,report,count,one]

/-- The same musician receives love or hate on the two tests.
The sign comes from III.19's actual auxiliary thought through
the response mechanism of III.21. -/
theorem identifies (up actor : Bool) :
    (report.context (channel.response [1] ∘ count up) id).attachment actor up (some actor) := by
  apply (thirdPartyCause channel report (count up) [1] id (depicted up actor)).mpr
  exact ⟨by rintro _ (rfl : some actor = _); rfl,
    by rintro _ (rfl : some actor = _); exact resolved up actor⟩

/-- Keep the change in capacity and report its size perfectly.
When the only accompanying thought records the number, neither
actor can be picked out. The sign of the feeling is unaffected. -/
theorem anonymous (up actor : Bool) :
    let c := report.context (channel.response [1] ∘ count up) (count up)
    c.feeling up (some actor) ∧ ¬ c.attachment actor up (some actor) ∧
    ¬ c.attachment (!actor) up (some actor) := by
  intro c
  have first := (V.Context.attachmentIff _ _ _ _).mp (identifies up actor)
  have no (x : Bool) : ¬ c.attachment x up (some actor) := by
    intro attached
    have credit := ((c.attachmentIff _ _ _).mp attached).2
    have role := (report.causeIff _ _ _ _).mp credit (some (!x)) rfl
    obtain ⟨_,active,_⟩ := role
    change some (!x) = some x at active
    cases x <;> contradiction
  cases up <;> exact ⟨first.1,no _,no _⟩

/-- Two musicians each make a further response available. Asking
whether the pianist can do anything detects the joint improvement
but misses either musician's particular contribution. -/
def duet : Picture (Bool × Bool) Bool where
  prior _ := (false,false)
  active s y := (if y then s.1 else s.2) = true
  without s y := if y then (false,s.2) else (s.1,false)
  absent := by intro s y; cases y <;> simp
  others := by intro s y z ne; cases y <;> cases z <;> first | rfl | contradiction

def level (s : Bool × Bool) := s.1.toNat + s.2.toNat

theorem together (actor : Bool) : duet.depicts level (true,true) actor true := by
  cases actor <;> simp [Picture.depicts,turns,level,duet]

theorem missedContribution (actor : Bool) :
    let atLevel := fun k => duet.context (channel.response [k] ∘ level) id
    (atLevel 1).joy (true,true) ∧ ¬ (atLevel 1).love actor (true,true) ∧
    (atLevel 2).love actor (true,true) := by
  intro atLevel
  have pictured := together actor
  have shared : crosses [1] 0 2 := ⟨1,by simp,by decide,by decide⟩
  refine ⟨(channel.order [1] 0 2).mpr shared,?_,?_⟩
  · intro attached
    have tests := ((thirdPartyCause channel duet level [1] id pictured).mp attached).2 _ rfl
    obtain ⟨k,member,a,b⟩ := tests.2.1 pictured.2.2
    have one : k = 1 := by simpa using member
    cases actor <;> simp [duet,level,one] at a
  apply (thirdPartyCause channel duet level [2] id pictured).mpr
  refine ⟨by rintro _ (rfl : (true,true) = _); rfl,?_⟩
  rintro _ (rfl : (true,true) = _)
  have shared : crosses [2] 0 2 := ⟨2,by simp,by decide,by decide⟩
  have own : crosses [2] 1 2 := ⟨2,by simp,by decide,by decide⟩
  cases actor <;> simp [Picture.legible,separates,duet,level,shared,own]

/-- The report counts actual exercises of the lover's thought 16.
Both the levels on the depicted side and the observer's image trials
are the ones witnessed in the preceding propositions. -/
noncomputable def actual (up : Bool) (s : Option Bool) :=
  exercised PreservingLoveTests.mind 16 [1] (read (count up s))

theorem actualReports (up actor : Bool) :
    PreservingLoveTests.loves ∧
    (report.context (actual up) id).attachment actor up (some actor) ∧
    ¬ (report.context (actual up) (count up)).attachment actor up (some actor) := by
  have criterion (view : Option Bool → Option Bool) :=
    thirdPartyReports (mind := PreservingLoveTests.mind) yes no change report (count up) [1]
      view (measuredMind up) (fun s => graded _ (measuredMind up s)) (depicted up actor)
  refine ⟨PreservingLoveTests.originalLove,(criterion id).mpr ?_,?_⟩
  · exact ⟨by rintro _ (rfl : some actor = _); rfl,
      by rintro _ (rfl : some actor = _); exact resolved up actor⟩
  intro attached
  have result := (thirdPartyReports (mind := PreservingLoveTests.mind) yes no change
    report (count up) [1] (count up) (measuredMind up)
    (fun s => graded _ (measuredMind up s)) (depicted up actor)).mp attached
  exact (anonymous up actor).2.1
    ((thirdPartyCause channel report (count up) [1] (count up) (depicted up actor)).mpr result)

end Ethica.Proofs.III.ThirdPartyCauseTests
