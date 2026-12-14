import Ethica.Proofs.RecalledPast
import Ethica.Proofs.PossibleReturnTests
import Ethica.Proofs.PresentCauseTests

namespace Ethica.Proofs.IV.RecalledPastTests

open I II III PartII II.Imagery II.BodilyDispositions II.TemporalRecall II.Coactivation
open III.ImaginedAffection III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open III.ChanceSigns III.DatedAffect III.RecalledAffect II.TemporalRecall.Phase
open PassionStrength PresentCause PossibleReturn
open III.HelpfulImageTests
open III.RecalledAffectTests (archive)
open III.StrengthOfDesireTests (circuit at2 at3 at4 grow32)
open PossibleReturnTests.OneMore (marks seen)
open PresentCauseTests (ok count2 count3)

def dial : Clock Nat World := { DatedAffectTests.secondClock with
  read w := if w.2 = .recall then evening else noon }

def histories : Prospects d dial noon Bool where
  trial b := if b then 1 else 3
  phase := by rintro (_|_) <;> rfl

def description (_ : Bool) := frame.has 2

theorem traceAt (n : Nat) (late : 2 ≤ n) : ∃ z, d.event n 1 z ∧ z = 4 :=
  ⟨4,⟨rfl,.inr (.inl rfl),StrengthOfDesireTests.patternAt n late⟩,rfl⟩

theorem absent (n : Nat) (later : 2 ≤ n) : gone d n 2 := by
  intro w same
  change d.date n = w at same
  subst w
  have := StrengthOfDesireTests.patternAt n later
  change stage n ≠ .encounter
  unfold pattern at this
  grind

def study : RecalledPast.Study circuit dial noon archive marks 1 2 3 2 3 where
  tag := (· = 4)
  hit := hit
  store := seen.memory
  met := seen.met
  light := seen.light
  distinct := seen.distinct
  cue := seen.lit
  link := seen.link
  past := rfl
  older := by decide
  residual j key := by
    obtain ⟨z,ev,rfl⟩ := traceAt 3 (by decide)
    exact ⟨4,ev,key,.inr ⟨rfl,.inr rfl⟩⟩
  decodes := by
    intro u old
    refine ⟨2,rfl,fun z mark => ?_⟩
    change marks 2 z 2 at mark
    simp only [IdeaOrder,ideas.faithful] at old ⊢
    rcases mark.2.resolve_left (by simp) with ⟨_,rfl|rfl⟩
    · exact old
    simpa [frame,edge] using old
  absent := absent 3 (by decide)
  signal := traceAt 3 (by decide)
  detect j _ := small j
  finite j _ := analysis j
  trial j okDate := ok j (by omega)

theorem unlit : ¬ lit d 1 archive marks 3 (dial.sun noon) := by
  intro all
  obtain ⟨z,ev,mark⟩ := all 3 rfl
  change marks 3 z 3 at mark
  simp [marks] at mark
  subst z
  simp [d,live,stage] at ev

theorem remembered :
    contingent histories description false 2 ∧ gone d 3 2 ∧ gone d 2 2 ∧
    Pictured d account marks (RecalledPast.excludes d study.tag 1) dial 1 2 noon .lt 2 ∧
    ¬ Image d account marks (RecalledPast.excludes d study.tag 3) 1 3 2 ∧
    Capacity (force circuit 4 3 true) 1 ∧ Capacity (force circuit 4 2 true) 2 ∧
    tracks study.reports 4 true := by
  obtain ⟨cont,away,past,now,_,_,criterion⟩ := p13 study histories description false
    rfl ⟨true,rfl,rfl⟩ (ok 4 (by decide)) (PresentCauseTests.keeps grow32) count3 count2
  have more := RecalledPast.dateGain study (ok 4 (by decide)) (.inr rfl) (at4 6)
    (fun _ key => ⟨key,.inl ⟨rfl,rfl⟩⟩) ⟨3,rfl,by intro z mark; simpa [marks,dial,DatedAffectTests.secondClock] using mark⟩
    (by
      intro z check ne
      obtain rfl := check.resolve_right ne
      rw [supplier (ok 3 (by decide)) (.inl rfl),supplier (ok 2 (by decide)) (.inl rfl)]
      exact iff_of_true ((at3 5).mpr rfl) ((at2 5).mpr (.inl rfl))) count3 count2
  exact ⟨cont,away,absent 2 (by decide),past,now,count3,count2,
    criterion.mp (more.mpr unlit)⟩

/-- Actual knowledge of absence is compatible with an evocation
of the earlier scene. Applying the present verdict inside that
scene would prevent the unqualified appearance. -/
theorem simultaneous :
    gone d 2 2 ∧ lit d 1 archive marks 2 3 ∧
    Image d account marks (RecalledPast.excludes d study.tag 1) 1 2 2 ∧
    ¬ Image d account marks (RecalledPast.excludes d study.tag 2) 1 2 2 ∧
    ¬ veto d 1 (RecalledPast.excludes d (fun _ => False) 2) 2 2 := by
  have away := remembered.2.2.1
  refine ⟨away,study.cue,study.revive.2.2,study.current away (traceAt 2 (by decide)),?_⟩
  rintro ⟨_,_,bad,_⟩
  exact bad


/-- Even an unsettled description, known present absence, and
no reminder of the date leave the person available as an image
if none of the current events expresses that verdict. -/
theorem undisplayed :
    contingent histories description false 2 ∧ gone d 3 2 ∧
    ¬ lit d 1 archive marks 3 (dial.sun noon) ∧
    Image d account marks (RecalledPast.excludes d (fun _ => False) 3) 1 3 2 := by
  refine ⟨remembered.1,study.absent,unlit,3,hit,?_⟩
  have code := study.store.code 2 study.met 3 hit
  apply (II.p17 d ground reg hit (.inr rfl) ⟨2,(code 2).mpr rfl⟩
    (by decide : 1 ≤ 3) (by rintro ⟨_,_,bad,_⟩; exact bad)).mpr
  exact fun j mark => study.residual j ((code j).mp mark)

/-- Keep the circuit, but compare just the exercise common to
both reports. The physical time cue is still available to memory. -/
def selected := (· = (5 : Nat))

def narrow : Circuit d account selected :=
  { circuit with
    need := fun a test => circuit.need a (.inl test)
    via := fun a test => circuit.via a (.inl test)
    reads := fun a test => circuit.reads a (.inl test) }

theorem boundedTest (n) (later : 2 ≤ n) : narrow.Trial n := by
  have all := ok n later
  refine ⟨⟨all.power.reg,?_,?_⟩,all.event,all.within,
    fun e key => all.readable e (.inl key),fun e key => all.standBy e (.inl key),
    fun e key => all.sole e (.inl key)⟩
  · exact fun e works => all.power.observed e ⟨.inl works.1,works.2⟩
  exact fun s e key => all.power.remove s e (.inl key)

def restricted : RecalledPast.Study narrow dial noon archive marks 1 2 3 2 3 :=
  { study with trial := fun j cases => boundedTest j (by omega) }

theorem single (n) (here : n = 2 ∨ n = 3) : Capacity (force narrow 4 n true) 1 := by
  have on : body d account panel n 5 := by
    rcases here with rfl|rfl
    · exact (at2 _).mpr (.inl rfl)
    exact (at3 _).mpr rfl
  refine CapacityTests.single 5 ?_ (fun _ hit => hit.1)
  rw [readings narrow (boundedTest 4 (by decide)) (boundedTest n (by omega))]
  exact ⟨⟨rfl,on.2⟩,fun bad => at4 5 ⟨.inl rfl,bad.2⟩⟩

theorem tied :
    contingent histories description false 2 ∧
    Pictured d account marks (RecalledPast.excludes d restricted.tag 1) dial 1 2 noon .lt 2 ∧
    ¬ Image d account marks (RecalledPast.excludes d restricted.tag 3) 1 3 2 ∧
    Capacity (force narrow 4 3 true) 1 ∧ Capacity (force narrow 4 2 true) 1 ∧
    ¬ tracks restricted.reports 4 true := by
  have keep : retained restricted.reports 4 true := by
    intro a check _ _
    obtain rfl : a = 5 := check
    exact iff_of_true ((supplier (boundedTest 2 (by decide)) rfl).mpr
      ⟨rfl,((at2 5).mpr (.inl rfl)).2⟩) rfl
  have low := single 3 (.inr rfl)
  have high := single 2 (.inl rfl)
  obtain ⟨cont,_,past,now,_,_,test⟩ := p13 restricted histories description false
    rfl ⟨true,rfl,rfl⟩ (boundedTest 4 (by decide)) keep low high
  exact ⟨cont,past,now,low,high,mt test.mpr (Nat.lt_irrefl _)⟩

end Ethica.Proofs.IV.RecalledPastTests
