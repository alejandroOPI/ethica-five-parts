import Ethica.Proofs.OtherEnds
import Ethica.Proofs.FirstVirtueTests
import Ethica.Proofs.DesiringLifeTests

namespace Ethica.Proofs.IV.OtherEndsTests

open I II III PartIII III.ActualEssence III.AwareEffort

section
open II.DurationKnowledgeTests II.ExternalDurationTests III.SustainingTests
open III.ActualEssenceTests FirstVirtueTests SelfPreservationTests

/-- The distinct supplier has exactly the same schedule as the
subject. The other exercise therefore fixes the subject's own
exercise in every live alternative. -/
theorem schedules (w : W) (a : Schedule) :
    history.acts w 4 a ↔ history.acts w 3 a := by
  rw [actIff,actIff]
  have equal : clock.present 4 w = clock.present 3 w := by
    funext k
    simp [clock]
  rw [equal]

/-- Distinct bearers, coextensive exercises. Even the test of
being a first foundation cannot distinguish them. -/
theorem supplier (n : Nat) :
    let a := clock.present 3 (true,n)
    (3 : Nat) ≠ 4 ∧ feeds assisted 3 4 ∧ history.acts (true,n) 4 a ∧
    (∀ v, assisted.present 3 v 0 → history.acts v 4 a → strivingAt v = strivingAt (true,n)) ∧
    FirstVirtue.first assisted 3 (powerAt (reserve 3)) (true,n)
      (fun v => assisted.present 3 v 0 ∧ history.acts v 4 a) := by
  intro a
  have identify := OtherEnds.byEssence ground operation (laws true) (alive n) (actual _)
  refine ⟨by decide,feedback,(schedules _ a).mpr (actual _),
    fun v live hit => identify.1 v live ((schedules v a).mp hit),?_⟩
  apply (OtherEnds.basisIff ground operation (laws true) back (reserve 3)
    controlled (alive n) (records 0) _).mpr
  intro v _
  rw [schedules,actIff]
  have answer (u : W) (k : Nat) : Readout history mechanism u 3 k True ↔
      clock.present 3 u k := (records k u).symm
  refine ⟨fun eq k => ?_,fun holds => funext fun k => propext
    ((answer _ _).symm.trans ((holds k).trans (answer _ _)))⟩
  unfold a at eq
  rw [answer,answer,eq]

/-- A single affirmative test of the supplier fails the same
criterion, since the second day's answer may differ. -/
theorem short :
    Readout history mechanism (true,1) 4 1 True ∧
    ¬ FirstVirtue.first assisted 3 (powerAt (reserve 3)) (true,1)
      (fun v => assisted.present 3 v 0 ∧ Readout history mechanism v 4 1 True) := by
  have yes (n : Nat) (h : 1 ≤ n) : Readout history mechanism (true,n) 4 1 True :=
    ⟨_,(schedules _ _).mpr (actual _),eq_true (.inr ⟨rfl,h⟩)⟩
  refine ⟨yes 1 (by decide),fun first => ?_⟩
  have test := (OtherEnds.basisIff ground operation (laws true) back
    (reserve 3) controlled (alive 1) (records 0) _).mp first _ (alive 2)
  have late := (test.mp (yes 2 (by decide)) 2).mpr ((records 2 _).mp
    (.inr ⟨rfl,by decide⟩))
  exact (by decide : ¬ 2 ≤ 1) ((budget (alive 1) 2).mp ((records 2 _).mpr late))

end

section
open III.HelpfulImageTests III.StrengthOfDesireTests
open III.SupportForImagesTests (name)
open DesiringLifeTests III.StrengthOfDesire.Circuit

abbrev meansOfLife := DesiringLifeTests.choice false

/-- The baseline changes, the present act does not. From 2 to 4
the subject loses both abilities. From 3 to 4 it loses only 5.
The only useful means on offer serves 6 and also secures life. -/
abbrev restore (base : Nat) := circuit.wants meansOfLife base 4 false 4

theorem demand : restore 2 ∧ ¬ restore 3 := by
  have wish : DesiringLife.seeks circuit meansOfLife (· = 6) 2 4 false 6 4 :=
    ⟨rfl,⟨(at2 _).mpr (.inr rfl),at4 _⟩,works _,rfl⟩
  refine ⟨(DesiringLife.determination circuit _ (good _ (by decide))
    (good _ (by decide)) wish).1,fun wanted => ?_⟩
  obtain ⟨e,lost,use,_⟩ := (circuit.wantsIff _ (good 3 (by decide))
    (good 4 (by decide)) _).mp wanted
  have five := (at3 e).mp lost.1
  subst e
  obtain ⟨_,⟨bad,_⟩|⟨bad,_⟩,_⟩ := use.2.1
  all_goals contradiction

/-- A separate question about the chosen means. Is anything
wanted whose setting controls the person's survival? -/
def protect (base : Nat) :=
  ∃ u, circuit.wants meansOfLife base 4 false u ∧ meansOfLife.plan.turns 1 true u

abbrev intend (base : Nat) := DesiringLife.seeks circuit meansOfLife (· = 6) base 4 false 6 4

theorem plan :
    meansOfLife.plan.turns 1 true 4 ∧ meansOfLife.plan.turns 6 true 4 ∧
    decisive intend protect ∧
    ∃ y k, route scope send 11 y k ∧
      indefinite scope name history rule send 11 y k (d.date 4) ∧
      ¬ decisive intend (fun _ => indefinite scope name history rule send 11 y k (d.date 4)) := by
  have life := (reserveTest false).2.2.2.2.1.mpr rfl
  have present : scope.present 11 (d.date 4) 0 := (repair.2.1 _ rfl).2.2.1
  obtain ⟨y,k,_,via,active,all⟩ := IV.p25 ground op laws
    (fun _ : Nat => d.date 4) (fun _ => present)
  refine ⟨life,(meansOfLife.plan.turnsIff 6 4 true).mpr (works false).2,
    ⟨2,3,⟨rfl,⟨(at2 _).mpr (.inr rfl),at4 _⟩,works _,rfl⟩,
      fun wanted => (by decide : (6 : Nat) ≠ 5) ((at3 _).mp wanted.2.1.1),
      ⟨4,demand.1,life⟩,?_⟩,y,k,via,active 3,(all intend).1⟩
  rintro ⟨u,wanted,_⟩
  have again := wanted
  obtain ⟨_,_,eq,_⟩ := wanted
  have same : 4 = u := eq
  subst u
  exact demand.2 again

def trial (both : Bool) := if both then 2 else 3

abbrev hold (both : Bool) := circuit.wants meansOfLife 4 (trial both) true 4

/-- Now change the current scene. A desire and an affirmative
answer disappear together. Some input must change on this very
test even though one route remains exercised in both scenes. -/
theorem lost :
    decisive hold (fun e => striving scope history rule send 11 (d.date (trial e)) 14 true True) ∧
    ∃ y k, route scope send 11 y k ∧
      (∀ e, indefinite scope name history rule send 11 y k (d.date (trial e))) ∧
      ¬ decisive hold (fun e => indefinite scope name history rule send 11 y k (d.date (trial e))) ∧
      ∃ e d' u i, hold e ∧ ¬hold d' ∧ frame.cause u 11 ∧ rule.uses (u,i) (11,true) ∧
        ∃ a, ¬ (Readout history rule (d.date (trial e)) u i a ↔
                Readout history rule (d.date (trial d')) u i a) := by
  have yes : hold true :=
    (circuit.wantsIff _ (good 4 (by decide)) (good 2 (by decide)) _).mpr
      ⟨6,⟨(at2 _).mpr (.inr rfl),at4 _⟩,works false,rfl⟩
  have no : ¬ hold false := by
    intro wanted
    obtain ⟨e,hit,use,_⟩ := (circuit.wantsIff _ (good 4 (by decide))
      (good 3 (by decide)) _).mp wanted
    have five := (at3 e).mp hit.1
    subst e
    obtain ⟨_,⟨bad,_⟩|⟨bad,_⟩,_⟩ := use.2.1
    all_goals contradiction
  have live (e) : scope.present 11 (d.date (trial e)) 0 :=
    ⟨.inl rfl,rfl,patternAt _ (by cases e <;> decide)⟩
  obtain ⟨y,k,_,via,work,all⟩ := IV.p25 ground op laws _ live
  have diff : decisive hold (fun e =>
      striving scope history rule send 11 (d.date (trial e)) 14 true True) := by
    refine ⟨true,false,yes,no,?_,?_⟩
    · obtain ⟨z,hit⟩ := (reserveTest false).2.2.2.2.2
      obtain ⟨_,rfl,path,eq,rest⟩ := hit
      have same : 14 = z := Option.some.inj eq
      exact ⟨11,rfl,same.symm ▸ path,rfl,rest⟩
    rintro ⟨_,rfl,_,_,a,act,pos⟩
    change a = answer (d.date 3) 11 at act
    subst a
    have status : answer (d.date 3) 11 true := of_eq_true pos
    exact (by decide : Scene.idle ≠ Scene.recall) status.2.2
  obtain ⟨e,d',on,off,_,_,u,i,edge,use,different⟩ := (all hold).2 _ _ _ diff
  exact ⟨diff,y,k,via,work,(all hold).1,e,d',u,i,on,off,edge,use,different⟩

end
end Ethica.Proofs.IV.OtherEndsTests
