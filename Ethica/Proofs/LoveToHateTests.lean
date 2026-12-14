import Ethica.Proofs.LoveToHate
import Ethica.Proofs.StrengthOfDesireTests
import Ethica.Proofs.HinderingImageTests
import Ethica.Proofs.Strength
import Ethica.Proofs.RequitedLoveTests

namespace Ethica.Proofs.III.LoveToHateTests

open II HelpfulImageTests HinderingImage LoveToHate StrengthOfDesire
open StrengthOfDesireTests (circuit good at2 at3 at4 cap4 mental2 mental3 mental4
  grow32 more32 means useful)

/-- The ordinary injury. The cost for 5 and the load of 4 can
both be met until fatigue. Exercise 6 faces the separate
obstruction already tested in III.13. -/
def expense : Resource account o.subject 5 where
  load e := if e = 4 then 1 else 0
  cost _ := 1
  limit w := if w.2 = .fatigue then 1 else 2
  joint := by
    intro w z y _ act
    have fit : w.2 ≠ .fatigue := act.2.2
    rw [ite_eq_right fit]
    split <;> decide

theorem injury : competes d expense 4 2 := by
  intro z ev nature req rule
  rw [carrierOnly 4 (by decide) z ev nature]
  exact ⟨1,need 5 (.inl rfl) _ rule,by decide⟩

/-- Compare three conditions from the same series. Date labels
are experimental conditions, not the order of a biography.
3 is neutral, 2 the successful recall, 4 the confrontation. -/
theorem story : Phases circuit 3 2 4 2 where
  neutral := good _ (by decide)
  former := good _ (by decide)
  final := good _ (by decide)
  images := ⟨1,3,excludes,image 2 (by decide),image 4 (by decide)⟩
  thenFinite := ⟨small _,analysis _⟩
  nowFinite := ⟨small _,analysis _⟩
  increase := more32
  intact := grow32
  bounded := ⟨0,cap4⟩
  remaining a yes := (at4 a yes).elim
  ordinary := ⟨5,(at3 5).mpr rfl,expense,injury⟩
  conflict := by
    rintro _ ⟨rfl|rfl,_⟩ no
    · exact (no ((at3 _).mpr rfl)).elim
    exact ⟨HinderingImageTests.resource,HinderingImageTests.tight _ (by decide)⟩

theorem finite (shared : Bool) (n : Nat) :
    ∃ k, Capacity (circuit.wants (means shared) n 4 false) k := by
  apply finiteCapacity [7,8]
  rintro u ⟨_,_,_,_,op,_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact op

/-- One or two distinct means under the same love, hatred and
additional loss of thought. The ordinary response uses 7.
With separate controls, the old love also requires 8. -/
theorem comparison (shared : Bool) :
    (SoughtRelief.feeling d (day 3) account panel 2).love 2 () ∧
    (SoughtRelief.feeling d (day 3) account panel 4).hate 2 () ∧
    (SoughtRelief.feeling d (day 2) account panel 4).hate 2 () ∧
    ¬ (SoughtRelief.feeling d (day 3) account panel 4).love 2 () ∧
    circuit.calls 3 2 true 6 ∧ circuit.calls 2 4 false 6 ∧ ¬ circuit.calls 3 4 false 6 ∧
    ∃ j k, Capacity (circuit.wants (means shared) 3 4 false) j ∧
      Capacity (circuit.wants (means shared) 2 4 false) k ∧ j ≤ k ∧
      (j < k ↔ shared = false) ∧
      ∀ scale : Nat → Nat, (∀ a b, a < b → scale a < scale b) →
        scale 1 - scale 0 < scale 2 - scale 0 := by
  obtain ⟨j,ordinary⟩ := finite shared 3
  obtain ⟨k,total⟩ := finite shared 2
  obtain ⟨love,hate,more,ended,_,⟨a,key,call,loss,no⟩,le,strict,amount⟩ :=
    III.p38 circuit story (means shared) mental4 mental3 mental2 ordinary total
  have eq : a = 6 := key.resolve_left (fun five =>
    ((circuit.callsIff story.neutral story.former key).mp call).2 ((at3 _).mpr five))
  subst a
  refine ⟨love,hate,more,ended,call,loss,no,j,k,ordinary,total,le,strict.trans ?_,
    fun scale up => (amount scale up).1⟩
  have usual (u) : circuit.wants (means shared) 3 4 false u ↔ u = 7 := by
    rw [circuit.wantsIff _ story.neutral story.final]
    constructor
    · rintro ⟨b,hit,_,rfl⟩
      rw [(at3 b).mp hit.1]
      cases shared <;> rfl
    rintro rfl
    exact ⟨5,⟨(at3 _).mpr rfl,at4 _⟩,useful _ _,by cases shared <;> rfl⟩
  constructor
  · rintro ⟨u,hit,miss⟩
    cases shared
    · rfl
    obtain ⟨e,_,_,rfl⟩ := (circuit.wantsIff _ story.neutral story.former _).mp hit
    exact (miss ((usual _).mpr rfl)).elim
  rintro rfl
  exact ⟨8,(circuit.wantsIff _ story.neutral story.former _).mpr
    ⟨6,(circuit.callsIff story.neutral story.former (.inr rfl)).mp call,useful _ _,rfl⟩,
    mt (usual _).mp (by decide)⟩

/-- Hold all exercises fixed. Blaming the object for losing 5
but not for the failure of the former 6 leaves directed pain
unchanged despite the full net fall. -/
theorem credit (give : Nat → Prop) (ordinary : give 5) :
    ∃ j k, Capacity (attributed circuit 3 4 2 give) j ∧
      Capacity (attributed circuit 2 4 2 give) k ∧ (j < k ↔ give 6) ∧
      attributed circuit 3 4 2 give 5 := by
  have bound (n) : ∃ count, Capacity (attributed circuit n 4 2 give) count := by
    apply finiteCapacity [5,6]
    intro a hit
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (show a = 5 ∨ a = 6 from ((story.credits _ _ _).mp hit).1)
  obtain ⟨j,first⟩ := bound 3
  obtain ⟨k,last⟩ := bound 2
  refine ⟨j,k,first,last,(story.hatredIff _ first last).trans ?_,
    (story.credits 3 give 5).mpr ⟨.inl rfl,(circuit.callsIff story.neutral story.final
      (.inl rfl)).mpr ⟨(at3 _).mpr rfl,at4 _⟩,ordinary⟩⟩
  constructor
  · rintro ⟨a,key,call,ok⟩
    have eq : a = 6 := key.resolve_left (fun five =>
      ((circuit.callsIff story.neutral story.former key).mp call).2 ((at3 _).mpr five))
    exact eq ▸ ok
  exact fun ok => ⟨6,.inr rfl,(comparison true).2.2.2.2.1,ok⟩

/-- The bystander credits only losses of exercises already
available in the neutral condition. The thought about 2 and
the additional opposition on 6 both survive this filter. -/
theorem limited :
    let give := d.event 3 1
    Capacity (attributed circuit 3 4 2 give) 1 ∧
    Capacity (attributed circuit 2 4 2 give) 1 ∧ circuit.calls 2 4 false 6 := by
  intro give
  have yes : give 5 := ⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,by decide⟩
  have no : ¬ give 6 := by simp [give,d,stage,live]
  have only (n a : Nat) (hit : attributed circuit n 4 2 give a) : a = 5 := by
    obtain ⟨key,_,allowed⟩ := (story.credits _ _ _).mp hit
    exact key.resolve_right (fun eq => no (eq ▸ allowed))
  obtain ⟨_,_,_,_,_,hit⟩ := credit give yes
  have also : attributed circuit 2 4 2 give 5 :=
    (story.credits _ _ _).mpr ⟨.inl rfl,
      (circuit.callsIff story.former story.final (.inl rfl)).mpr
        ⟨(at2 _).mpr (.inl rfl),at4 _⟩,yes⟩
  exact ⟨CapacityTests.single _ hit (only 3),CapacityTests.single _ also (only 2),
    (comparison true).2.2.2.2.2.1⟩

open RequitedLoveTests (bond booking tag)
open ApprovalEffortTests (audience)
open PromotingActionTests (plan)
open FavouredBeliefTests (claim)

/-- The service used to seek a return in III.33 acts through
the very input lost in the confrontation. Admitting these three
descriptions of one operation creates no new exercise. -/
theorem formerService :
    bond.reflection.aim ∧ bond.attends ∧
    (RequitedLove.reply (audience true) plan 4 (tag true 4)).love (3 : Nat) true ∧
    account.exerts (d.date 2) 4 6 ∧ account.exerts (d.date 2) 14 16 ∧
    ¬ account.exerts (d.date 4) 4 6 ∧ ¬ account.exerts (d.date 4) 14 16 ∧
    circuit.calls 2 4 false 6 := by
  obtain ⟨acting,focus,_,_,v,start,_,reply,_⟩ := booking
  have eq : v = 4 := start.1
  subst v
  obtain ⟨_,physical,mental⟩ := start.2.2.2.2.2.2
  obtain ⟨_,stopped,absent⟩ := HinderingImageTests.persists.2.2.2.2.2.2.2.2.2
  exact ⟨acting,focus,reply,physical.mpr rfl,mental.mpr rfl,stopped.2.1,absent.2.1,
    limited.2.2⟩

def wider (n : Nat) := n + (n-1)

theorem sameOrdinary :
    1 - 0 = wider 1 - wider 0 ∧ 2 - 1 < wider 2 - wider 1 ∧ 2 - 0 < wider 2 - wider 0 :=
  ⟨rfl,by decide,(deeper story story mental4 mental3 mental2 mental2 id wider
    (fun _ _ => id) (by unfold wider; omega) rfl).mpr (by decide)⟩

end Ethica.Proofs.III.LoveToHateTests
