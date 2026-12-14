import Ethica.Proofs.DatedAffect
import Ethica.Proofs.ResemblingAffectTests
import Ethica.Proofs.RecalledAffectTests

namespace Ethica.Proofs.III.DatedAffectTests

open I II Coactivation Imagery TemporalRecall Phase PowerVariation HelpfulImage
  RecalledAffect DatedAffect ResemblingAffect

section Noon
open AccidentalAffectTests ResemblingAffectTests

/-- Read the pictured stripe as a noon cue. The observer distinguishes
a morning sighting on trial 2 and an evening sighting on trial 5.
Both tests follow the encounter, even the forecast. -/
def clock : Clock Nat World where
  read w := if w.2 = 2 then morning else if w.2 = 5 then evening else noon
  sun p := match p with
    | morning => 4
    | noon => 2
    | evening => 8
  different := by intro a b; cases a <;> cases b <;> simp

theorem present : Pictured d account ink excludes clock 1 1 noon .eq 3 := by
  have old := touch 1 (.inl rfl)
  exact ⟨rfl,⟨4,old,(II.p17 d ground reg old (.inr rfl)
    (show ∃ k, ink 2 4 k from ⟨2,rfl,.inl ⟨rfl,.inl rfl⟩⟩)
    (Nat.le_refl 1) (clear 1 2)).mpr fun _ mark => ⟨4,old.1,mark⟩⟩,
    (learned true).1⟩

private theorem cal (z : Nat) (either : z = 4 ∨ z = 8) : calibrated ideas reading ink 2 z := by
  have seen : reading.notices (ideas.idea z) false := by
    rcases either with rfl|rfl
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr rfl⟩
  exact fun _ => ⟨fun h => ⟨false,seen,h.1,rfl⟩,
    fun ⟨_,_,key,_⟩ => ⟨key,.inl ⟨rfl,either⟩⟩⟩

theorem morningTest : Occasion d account archive ink excludes clock 1 2 noon 3 := by
  refine ⟨mem _ (by decide),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    by change 2 ≠ 3; decide,?_,link _ (.inl rfl),clear _ _,clear _ _⟩
  exact fun _ key => ⟨4,(first true).now.1,key,.inl ⟨rfl,.inl rfl⟩⟩

/-- A different carrier now supplies the time image. The extra
feature of 8 plays no part in the old time mark. -/
theorem eveningTest : Occasion d account archive ink excludes clock 1 5 noon 3 := by
  have select : ∀ j, used ideas reading 2 4 j → j = false := by
    rintro _ ⟨_,_,_,eq⟩
    exact eq
  refine ⟨mem _ (by decide),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    by change 2 ≠ 3; decide,?_,link _ (.inr rfl),clear _ _,clear _ _⟩
  exact lightByFeature d (c := clock) (slot := noon) (mem _ (by decide))
    ⟨rfl,.inl rfl⟩ (touch 1 (.inl rfl)) (cal _ (.inl rfl))
    (second true).now (cal _ (.inr rfl)) select (.inl ⟨rfl,.inr rfl⟩)

/-- Derive input stability from the diagnostic mark. Its presence
forces pattern 5, and the rules for 6 and 7 depend only on the body
and that pattern. The two possible clock carriers do not enter. -/
theorem readsObject (b : Bool) : isolated d account (panel b) archive ink 3 1 := by
  have key : constitution d account archive ink 3 1 3 :=
    ⟨rfl,5,ImaginedAffection.actual d ground reg AccidentalAffectTests.paired.1,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
  rintro _ (rfl : _ = (topic b).effect) req rule z hz n eq
  obtain ⟨_,u,actual,mark⟩ := (congrFun eq 3).mp key
  have fiveNow := five mark
  subst u
  have on : pattern n := actual.live
  have one : pattern 1 := .inl rfl
  cases b
  · change Rule 7 _ at rule
    cases rule <;> try contradiction
    subst z
    simp [account,d,topic,acts,one,on]
  · change Rule 6 _ at rule
    cases rule <;> try contradiction
    rcases hz with rfl|rfl <;> simp [account,d,topic,acts,live,one,on]

/-- III.15 and III.16 supply two differently triggered exercises.
Their sources of credit differ. The date, cue and object need not
agree in presence. The same equality holds for gain and loss. -/
theorem bothDates (b : Bool) :
    Pictured d account ink excludes clock 1 1 noon .eq 3 ∧
    Pictured d account ink excludes clock 1 2 noon .gt 3 ∧
    Pictured d account ink excludes clock 1 5 noon .lt 3 ∧
    ¬ frame.holds (d.date 2) 3 ∧ ¬ frame.holds (d.date 5) 3 ∧
    ¬ frame.holds (d.date 5) 2 ∧
    thinking (day 1) account (panel b) = thinking (day 2) account (panel b) ∧
    thinking (day 1) account (panel b) = thinking (day 5) account (panel b) ∧
    Felt d (day 0) account (panel b) ink excludes 1 2 (topic b) ∧
    Felt d (day 0) account (panel b) ink excludes 1 5 (topic b) ∧
    (context d account (panel b) 0 2 (topic b).effect (fun _ => True)).attachment 2 b () ∧
    (context d account (panel b) 0 5 (topic b).effect (fun _ => True)).attachment 9 b () := by
  obtain ⟨future,_,_,eq1,firstReturn⟩ := p18 d ground reg morningTest
    (need b) (power _ _) (power _ _) (learned b) (readsObject b)
  obtain ⟨past,_,_,eq2,secondReturn⟩ := p18 d ground reg eveningTest
    (need b) (power _ _) (power _ _) (learned b) (readsObject b)
  obtain ⟨gone,away,_,_,_,_,_,_,credit,_⟩ := transfer b
  exact ⟨present,future,past,(ordinary b).absent,away,gone,eq1,eq2,firstReturn,secondReturn,
    (ordinaryAttachment b).1,credit⟩

end Noon

section Idle
open HelpfulImageTests RecalledAffectTests

/-- A different clock reading in the earlier model of III.14.
Both replays carry the noon cue on 5 and the object mark on 4.
Only the observer's reading of the present phase differs between
the two dates as far as the dated presentation is concerned. -/
def secondClock : Clock Nat World where
  read w := match w.2 with
    | .recall => morning
    | .idle => evening
    | _ => noon
  sun p := match p with
    | morning => 1
    | noon => 3
    | evening => 7
  different := by intro a b; cases a <;> cases b <;> simp

theorem replayAt (n) (ok : n = 2 ∨ n = 3) :
    Occasion d account archive ink excludes secondClock 1 n noon 2 := by
  refine ⟨mem _ (by omega),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    by change 3 ≠ 2; decide,?_,link _ _ ok,clear _ _,clear _ _⟩
  intro _ key
  refine ⟨5,⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,?_⟩,key,.inl ⟨rfl,.inl rfl⟩⟩
  rcases ok with rfl|rfl <;> decide

/-- The encounter and the successful forecast agree on both
thoughts. For result 6 the input changes from 3 to 4. The sufficient
condition about individual inputs is strictly stronger here. -/
theorem substitute :
    Pictured d account ink excludes secondClock 1 2 noon .gt 2 ∧
    thinking (day 1) account panel = thinking (day 2) account panel ∧
    account.exerts (d.date 1) 3 6 ∧ ¬ account.exerts (d.date 2) 3 6 ∧
    ¬ isolated d account panel archive ink 2 1 := by
  have probe := replayAt 2 (.inl rfl)
  have seen := picture d ground reg probe
  have eq := sameMarks d ground reg probe.memory probe.met seen.2.2
  have uses : account.exerts (d.date 1) 3 6 := ⟨rfl,.inr (.inl rfl)⟩
  have off : ¬ account.exerts (d.date 2) 3 6 := by simp [account,d,stage,acts,live]
  refine ⟨seen,(samePowersIff d ground need (power 1) (power 2)).mpr ?_,uses,off,?_⟩
  · rintro _ (rfl|rfl)
    · exact iff_of_true ⟨_,Rule.plain,by rintro _ rfl; exact ⟨rfl,rfl,by decide⟩⟩
        ⟨_,Rule.plain,by rintro _ rfl; exact ⟨rfl,rfl,by decide⟩⟩
    · constructor
      · intro _
        refine ⟨_,Rule.fresh,?_⟩
        rintro _ (rfl|rfl)
        · exact ⟨rfl,.inl rfl⟩
        · exact ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
      · intro _
        refine ⟨_,Rule.old,?_⟩
        rintro _ (rfl|rfl)
        · exact ⟨rfl,.inl rfl⟩
        · exact uses
  · intro alone
    exact off ((alone 6 (.inr rfl) _ Rule.old 3 (.inr rfl) 2 eq).mp uses)

/-- Even the same carriers of the same two marks need not do the
same work. In particular this example does not show a causal effect
of assigning the past tense. It isolates a missing bodily law. -/
theorem sameImage :
    Pictured d account ink excludes secondClock 1 2 noon .gt 2 ∧
    Pictured d account ink excludes secondClock 1 3 noon .lt 2 ∧
    constitution d account archive ink 2 2 = constitution d account archive ink 2 3 ∧
    constitution d account archive ink 3 2 = constitution d account archive ink 3 3 ∧
    d.event 2 1 4 ∧ d.event 3 1 4 ∧ account.exerts (d.date 2) 4 6 ∧
    ¬ account.exerts (d.date 3) 4 6 ∧
    Felt d (day 4) account (single 6) ink excludes 1 2 b ∧
    ¬ Felt d (day 4) account (single 6) ink excludes 1 3 b ∧
    ¬ isolated d account (single 6) archive ink 2 1 := by
  have early := replayAt 2 (.inl rfl)
  have late := replayAt 3 (.inr rfl)
  have first := picture d ground reg early
  have last := picture d ground reg late
  have object := (sameMarks d ground reg early.memory early.met first.2.2).symm.trans
    (sameMarks d ground reg late.memory late.met last.2.2)
  have cueMarks := (sameMarks d ground reg early.memory early.light first.2.1).symm.trans
    (sameMarks d ground reg late.memory late.light last.2.1)
  have yes := RecalledAffectTests.together.2.2.2.1
  have notNow : ¬ Felt d (day 4) account (single 6) ink excludes 1 3 b := by
    intro feeling
    obtain ⟨req,law,active⟩ := ((recursIff d ground reg late
      (required (.inr rfl)) (trials 4 (.inr rfl)) (trials 3 (.inr rfl))
      RecalledAffectTests.paired.2).mp feeling).mp rfl
    have liveNow : live (true,.idle) 6 := account.sufficient _ req law _ active
    simp [live] at liveNow
  refine ⟨first,last,object,cueMarks,⟨rfl,.inr (.inl rfl),.inl rfl⟩,
    ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩,
    ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,?_,yes,notNow,?_⟩
  · simp [account,d,stage,acts]
  · intro isolatedNow
    exact notNow (p18 d ground reg late (required (.inr rfl))
      (trials 1 (.inr rfl)) (trials 3 (.inr rfl))
      RecalledAffectTests.paired.2 isolatedNow).2.2.2.2

end Idle
end Ethica.Proofs.III.DatedAffectTests
