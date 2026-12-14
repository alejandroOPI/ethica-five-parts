import Ethica.Proofs.BornFree
import Ethica.Proofs.HumanLimitsTests
import Ethica.Proofs.SharingUnderstandingTests

namespace Ethica.Proofs.IV.BornFreeTests

open I II III PartII III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.HelpfulImageTests (World Scene o ground)
open III.ActiveLimitTests (account history rule answer panel at6 liveIff four)
open III.ActiveLimitTests.Detail
open III.OriginOfAction (value readIff)
open BornFree

/-- Give the fully disclosed trials an order starting at birth. -/
def schedule (order : Nat → Nat) : Trials o Nat where
  date n := full.date (order n)
  actual n := full.actual (order n)
  fidelity n := full.fidelity (order n)
  event n := full.event (order n)

def life (order : Nat → Nat) : Circuit (schedule order) account panel :=
  { precise with reg := ⟨fun n => registered (order n),
    ⟨0,4,four _,full.represented ground registeredAll _ _ (four (order 0))⟩,
    fun no => (no rfl).elim⟩ }

private theorem trial (order : Nat → Nat) (n) : (life order).Trial n :=
  ⟨(ok (order n)).power,(ok (order n)).event,(ok (order n)).within,
    (ok (order n)).readable,(ok (order n)).standBy,(ok (order n)).sole⟩

private theorem known (order : Nat → Nat) (n) : BornFree.clearAt (life order) n :=
  fun _ _ => (EvilKnowledge.adequateIff _ _ _).mpr (ActiveJoy.exactView _ _ _ (fun _ eq => eq))

/-- The common feature established at an actual encounter in
IV.37 suffices to settle every contribution to this answer. -/
theorem rational : guided (life (fun _ => 0)) 0 := by
  rintro _ (rfl : _ = 6)
  refine ⟨_,SharingUnderstandingTests.signal,SharingUnderstandingTests.reason,?_⟩
  intro u j used v eq
  have read (w) : value history rule u j w = answer w u j :=
    (readIff ground ActiveLimitTests.op w u j _).mp ⟨_,rfl,rfl⟩
  have back : v.2 = Scene.recall := eq.mp rfl
  change value history rule u j (true,Scene.recall) = value history rule u j v
  simp [read,answer,back]

def cycle (a b : Nat) := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

private theorem around : BornFree.returns (BornFree.available cycle 2) := by
  have a : BornFree.available cycle 2 0 1 := ⟨.inl ⟨rfl,rfl⟩,by decide,by decide⟩
  have b : BornFree.available cycle 2 1 2 := ⟨.inr (.inl ⟨rfl,rfl⟩),by decide,by decide⟩
  have c : BornFree.available cycle 2 2 0 := ⟨.inr (.inr ⟨rfl,rfl⟩),by decide,by decide⟩
  rintro _ _ ⟨(⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩),_⟩
  · exact .step b (.edge c)
  · exact .step c (.edge a)
  exact .step a (.edge b)

abbrev steady := life (fun _ => 0)

/-- The comparison circuit is directed, contains three edges,
and permits no immediate reverse. The subject exercises 6. -/
theorem closed :
    body (schedule (fun _ => 0)) account panel 0 6 ∧
    (∀ n, guided steady n) ∧ ¬ cycle 1 0 ∧
    ¬ formed steady cycle 2 false ∧ ¬ formed steady cycle 2 true := by
  have able : ∀ n, guided steady n := fun _ => rational
  have valid (s t) (_ : BornFree.available cycle 2 s t) : tested steady s t := by
    refine ⟨⟨4,by decide,fun _ _ _ _ => ⟨(),fun _ _ => id,fun _ _ => id⟩⟩,?_⟩
    rintro e ⟨_,_,req,law,_,on⟩ broken
    obtain ⟨z,member,_,off⟩ := broken req law on
    exact (off (on z member)).elim
  exact ⟨(liveIff 0 6).mpr ⟨rfl,rfl⟩,able,by unfold cycle; decide,
    (bornFree steady cycle 2 (fun t _ => trial _ t)
      (fun t _ => able t) valid around).2⟩

def once (s t : Nat) := s = 0 ∧ t = 1
def forward (n : Nat) := if n = 0 then 1 else 0

/-- The same fully disclosed circuit gains a conscious exercise
on the sole comparison allowed. All assumptions of IV.64 on
that comparison hold. There is no return path. -/
theorem oneWay :
    (∀ n, BornFree.clearAt (life forward) n) ∧
    guided (life forward) 1 ∧
    (∀ s t, BornFree.available once 1 s t → tested (life forward) s t) ∧
    ¬ formed (life forward) once 1 false ∧ formed (life forward) once 1 true ∧
    ¬ BornFree.returns (BornFree.available once 1) := by
  have audit : ∀ s t, BornFree.available once 1 s t → tested (life forward) s t := by
    rintro _ _ ⟨⟨rfl,rfl⟩,_⟩
    refine ⟨⟨4,by decide,?_⟩,?_⟩
    · rintro _ _ (rfl : _ = 6) on
      exact ((by decide : (1:Nat) ≠ 0) ((at6 1).mp on)).elim
    intro e hit
    exact ((by decide : (1:Nat) ≠ 0) ((liveIff 1 e).mp hit).2).elim
  have gain : formed (life forward) once 1 true :=
    ⟨0,1,.edge ⟨⟨rfl,rfl⟩,by decide,by decide⟩,EvilKnowledgeTests.withoutFaults.1⟩
  have first := fun t (_ : t ≤ 1) => trial forward t
  have enough := fun t (_ : t ≤ 1) => known forward t
  exact ⟨known _,rational,audit,noEvil _ first enough audit,gain,
    fun back => (noConcepts _ _ _ first enough audit back).2.2 gain⟩

/-- Now admit both directions. The same clarity rules out
IV.64's independent failures on the return, not the judgment. -/
theorem disclosed :
    (∀ n, BornFree.clearAt precise n) ∧ BornFree.returns (BornFree.available (· ≠ ·) 1) ∧
    ¬ tested precise 0 1 ∧ formed precise (· ≠ ·) 1 false ∧ formed precise (· ≠ ·) 1 true := by
  have evil := EvilKnowledgeTests.withoutFaults
  exact ⟨fun n e _ => (EvilKnowledge.adequateIff _ _ _).mpr
    (ActiveJoy.exactView _ _ _ (fun _ eq => eq)),fun _ _ h => .edge ⟨Ne.symm h.1,h.2.2,h.2.1⟩,
    fun test => evil.2.2.2.2.2 test.2,
    ⟨0,1,.edge ⟨by decide,by decide,by decide⟩,evil.1⟩,
    ⟨1,0,.edge ⟨by decide,by decide,by decide⟩,evil.1⟩⟩

open ExternalAscentTests HumanLimitsTests in
theorem challenge :
    ∃ n l, n < l ∧ ¬ ∃ predict : Prop → Prop, ∀ w a, dates.present 4 w n →
      HumanLimitsTests.history.acts w 4 a → (predict a ↔ dates.present 4 w l) :=
  mortality DurationKnowledgeTests.ground operation laws challenges ax
    (show singular 4 from by unfold singular; decide) essential.1 essential.2 (.inr rfl)

end Ethica.Proofs.IV.BornFreeTests
