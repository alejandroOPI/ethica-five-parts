import Ethica.Proofs.OriginCounts
import Ethica.Proofs.OriginOfActionTests

namespace Ethica.Proofs.III.OriginCountsTests

open I II OriginOfAction OriginOfActionTests OriginCounts
open DurationKnowledgeTests
open ConstitutiveAnswerTests (Act World)

/-- Move both questions one day ahead. At the actual cutoff one,
the first answer is yes and the second is no. The observer can
perceive the current event at all three information levels. -/
def shift (w : World) : World := (w.1 && decide (0 < w.2), w.2-1)

noncomputable def future : History frame World Act := { story with
  acts w := story.acts (shift w)
  precedes w := story.precedes (shift w) }

theorem operational (mix : Bool) : Operation powers future (rule mix) :=
  { governed mix with
    law := fun w => (governed mix).law (shift w)
    manifest := fun _ _ _ => trivial }

def noneYet := viewer (fun _ => 0) 1
def tomorrow := viewer (min 1) 1
def exactDate := viewer id 1

def sources := [(12,false),(12,true)]
def effects := [(9,false),(9,true)]

theorem order :
    refines noneYet tomorrow ∧ refines tomorrow exactDate ∧
    noneYet.sees 12 ∧ tomorrow.sees 12 ∧ exactDate.sees 12 := by
  have sees (read) : (viewer read 1).sees 12 := by
    obtain ⟨e,⟨_,eq⟩,seen⟩ := (evidence read 1).felt
    subst e
    exact seen
  exact ⟨⟨rfl,fun v same => Prod.ext (show true = v.1 from congrArg Prod.fst same) rfl⟩,
    ⟨rfl,fun _ same => congrArg (view tomorrow) (show (true,1) = _ from same)⟩,
    sees _,sees _,sees _⟩

private theorem nilClear (mix k) : ¬ known noneYet future (rule mix) (12,k) := by
  intro yes
  have equal (n : Nat) : OriginOfActionTests.dated (true,0) 12 k = OriginOfActionTests.dated (shift (true,n)) 12 k :=
    (actual mix 12 k (shift (true,1))).symm.trans
      ((yes (true,n) rfl).trans (actual mix 12 k (shift (true,n))))
  cases k
  · exact (by unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide :
      ¬ OriginOfActionTests.dated (shift (true,0)) 12 false) (Eq.mp (equal 0) (by
        unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide))
  · exact (by unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide :
      ¬ OriginOfActionTests.dated (true,0) 12 true) (Eq.mpr (equal 2) (by
        unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide))

private theorem oneClear (mix k) :
    known tomorrow future (rule mix) (12,k) ↔ k = false := by
  cases k
  · refine iff_of_true (fun v agree => ?_) rfl
    have live : true = v.1 := congrArg Prod.fst agree
    have whenOn : 1 = min 1 v.2 := congrArg Prod.snd agree
    have pos : 0 < v.2 := by omega
    exact (actual mix 12 false (shift (true,1))).trans
      ((show OriginOfActionTests.dated (shift (true,1)) 12 false = OriginOfActionTests.dated (shift v) 12 false from by
        simp [OriginOfActionTests.dated,shift,pos,← live]).trans (actual mix 12 false (shift v)).symm)
  · refine iff_of_false (fun yes => ?_) (by decide)
    have eq := (actual mix 12 true (shift (true,1))).symm.trans
      ((yes (true,2) rfl).trans (actual mix 12 true (shift (true,2))))
    exact (by unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide :
      ¬ OriginOfActionTests.dated (shift (true,1)) 12 true) (Eq.mpr eq (by
        unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide))

private theorem bothClear (mix k) : known exactDate future (rule mix) (12,k) :=
  fun _ same => congrArg _ (show (true,1) = _ from same)

private theorem outputs (mix : Bool) (o : Observer ideas World) (k : Bool) :
    active o future (rule mix) (9,k) ↔
      known o future (rule mix) (12,k) ∧
      (mix = true → k = false → known o future (rule mix) (12,true)) := by
  rw [(classification ground (operational mix) o).1]
  constructor
  · intro all
    have yes : ConstitutiveAnswerTests.active 9 := ⟨by decide,rfl⟩
    exact ⟨all _ ⟨yes,rfl,.inl rfl⟩,fun mixEq day => all _ ⟨yes,rfl,.inr ⟨mixEq,day,rfl⟩⟩⟩
  · rintro ⟨given,extra⟩ ⟨x,j⟩ ⟨_,pos,day⟩
    change x = 12 at pos
    subst x
    rcases day with eq | ⟨mixEq,key,eq⟩
    · exact (show j = k from eq).symm ▸ given
    · exact (show j = true from eq).symm ▸ extra mixEq key

/-- Both questions have genuine outputs in the sample. Adding one
clear question buys no action. Adding the second buys two. -/
theorem shared :
    sources.Nodup ∧ effects.Nodup ∧
    (∀ k, produces (rule true) (future.source tomorrow.now) 12 k 9 k) ∧
    tally (known noneYet future (rule true)) sources = 0 ∧
    tally (known tomorrow future (rule true)) sources = 1 ∧
    tally (known exactDate future (rule true)) sources = 2 ∧
    tally (active noneYet future (rule true)) effects = 0 ∧
    tally (active tomorrow future (rule true)) effects = 0 ∧
    tally (active exactDate future (rule true)) effects = 2 ∧
    tally (passive noneYet future (rule true)) effects = 2 ∧
    tally (passive tomorrow future (rule true)) effects = 2 ∧
    tally (passive exactDate future (rule true)) effects = 0 := by
  refine ⟨by decide,by decide,fun k => ?_,?_⟩
  · refine ⟨True,True,?_⟩
    cases k <;> simp [OriginOfAction.probe,rule,ConstitutiveAnswerTests.active]
  · simp only [(classification ground (operational true) _).2]
    simp [sources,effects,tally,outputs,nilClear,oneClear,bothClear]

/-- With the same inputs and all realized values unchanged, copying
the two dates separately restores strict growth at the first step. -/
theorem separateDates :
    separate (rule false).uses sources effects ∧
    tally (active noneYet future (rule false)) effects <
      tally (active tomorrow future (rule false)) effects ∧
    tally (passive tomorrow future (rule false)) effects <
      tally (passive noneYet future (rule false)) effects := by
  have own : separate (rule false).uses sources effects := by
    have copy (k : Bool) : ∀ z, (rule false).uses z (9,k) ↔ z = (12,k) := by
      rintro ⟨x,j⟩
      simp [rule,ConstitutiveAnswerTests.active]
    intro s mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨(9,false),by simp [effects],copy _⟩
    · have eq := List.mem_singleton.mp mem
      exact ⟨(9,true),by simp [effects],eq.symm ▸ copy true⟩
  exact ⟨own,corollary ground (operational false) order.1 own
    (by simp [sources,tally,nilClear,oneClear])⟩

/-- Grouping by the whole source changes what is counted. The
two dates belong to a single idea. That idea becomes adequate
only at the second improvement, which also completes one deed. -/
theorem asOne :
    channels (rule true).uses [12] [9] ∧
    ¬ separate (rule true).uses sources effects ∧
    tally (whole (known tomorrow future (rule true))) [12] = 0 ∧
    tally (whole (known exactDate future (rule true))) [12] = 1 ∧
    tally (whole (active tomorrow future (rule true))) [9] <
      tally (whole (active exactDate future (rule true))) [9] ∧
    tally (fun y => ∃ k, passive exactDate future (rule true) (y,k)) [9] <
      tally (fun y => ∃ k, passive tomorrow future (rule true) (y,k)) [9] := by
  have own : channels (rule true).uses [12] [9] := by
    intro x mem k
    have eq := List.mem_singleton.mp mem
    subst x
    exact ⟨9,by simp,⟨k,(show ConstitutiveAnswerTests.active 9 from ⟨by decide,rfl⟩),rfl,.inl rfl⟩,fun _ _ _ edge => edge.2.1⟩
  have old : tally (whole (known tomorrow future (rule true))) [12] = 0 := by
    have no : ¬ whole (known tomorrow future (rule true)) 12 :=
      fun all => (by decide : true ≠ false) ((oneClear true true).mp (all true))
    simp [tally,no]
  have new : tally (whole (known exactDate future (rule true))) [12] = 1 := by
    have yes : whole (known exactDate future (rule true)) 12 := bothClear true
    simp [tally,yes]
  refine ⟨own,?_,old,new,wholeCorollary ground (operational true) order.2.1 own (by omega)⟩
  intro each
  obtain ⟨y,mem,alone⟩ := each (12,false) (by simp [sources])
  have other : (rule true).uses (12,true) y := by
    rcases List.mem_cons.mp mem with rfl|last
    · exact ⟨⟨by decide,rfl⟩,rfl,.inr ⟨rfl,rfl,rfl⟩⟩
    · rw [List.mem_singleton.mp last]
      exact ⟨⟨by decide,rfl⟩,rfl,.inl rfl⟩
  exact (by decide : true ≠ false) (congrArg Prod.snd ((alone _).mp other))

/-- Minimal abstract incidence example at the whole-idea level.
Both sources really enter the same result. Gaining one of them
does not settle any additional whole deed. -/
theorem twoRequired :
    let use := fun (_ : Bool × Unit) (_ : Bool × Unit) => True
    let before := fun _ : Bool × Unit => False
    let after := fun u : Bool × Unit => u.1 = true
    (∀ x, use (x,()) (false,())) ∧
    tally (whole before) [false,true] < tally (whole after) [false,true] ∧
    tally (whole (complete use before)) [false] = 0 ∧
    tally (whole (complete use after)) [false] = 0 ∧
    ¬ channels use [false,true] [false] := by
  intro use before after
  have no : ¬ whole (complete use after) false :=
    fun yes => Bool.false_ne_true (yes () (false,()) trivial)
  have neither : ¬ whole (complete use before) false := fun yes => yes () (false,()) trivial
  refine ⟨fun _ => trivial,by simp [whole,tally,before,after],by simp [tally,neither],
    by simp [tally,no],?_⟩
  intro all
  obtain ⟨_,_,_,unique⟩ := all true (by simp) ()
  exact Bool.false_ne_true (unique false () () trivial)

end Ethica.Proofs.III.OriginCountsTests
