import Ethica.Proofs.OpposedRivals
import Ethica.Proofs.RivalryTests
import Ethica.Proofs.ActiveLimitTests
import Ethica.Proofs.ReciprocatedHatredTests
import Ethica.Proofs.ForecastRestraintTests

namespace Ethica.Proofs.IV.OpposedRivalsTests

open I II III PartIII OpposedRivals III.Rivalry III.RivalryTests III.PromotingAction
open III.ReciprocatedHatredTests (hear memory reading innocent meet cover)
open III.ApprovalEffort
open III.ApprovalEffortTests (regard only path sole)
open III.HelpfulImageTests III.StrengthOfDesireTests
open III.PromotingActionTests (plan)
open III.SharedPreference (episode)

noncomputable section

def note : Message viewer negative (hear false) where
  names := fun (y : Nat) => if y = 3 then (1 : Nat) else (3 : Nat)
  paul := rfl
  peter := rfl
  before _ := ReturnedJoyTests.origin 1 0
  after _ := ReturnedJoyTests.endAt 1 0

theorem alone : isolated (hear false).own (hear false).signs (2 : Nat) := by
  intro b ne pos neg law
  change (ReturnedJoyTests.constitution true 1 0).rule b pos neg at law
  rcases law with ⟨⟨j,_⟩,_⟩|⟨⟨j,h⟩,_⟩
  · exact Fin.elim0 j
  exact (ne (h.trans (by have := j.isLt; omega))).elim

theorem tracked : tracks (hear false) (2 : Nat) negative 14 := by
  have fall := ApprovalEffort.movement alone
    ((hear false).copy (ReciprocatedHatredTests.sign false))
  exact ⟨iff_of_true ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩ fall.1,
    iff_of_false (by simp [negative,FavouredBeliefTests.claim,account,acts,d,stage,ideas]) fall.2⟩

theorem booking (y : viewer.Y) : Ready negative (tickets y) := by
  unfold tickets
  split
  · exact block
  exact PromotingActionTests.ready false

/-- The old rehearsal reuses the same operator on both sides. The
identity test in IV.34 rejects this identification. -/
theorem reusedOperator : ¬ Participants account o o viewer (hear false) :=
  fun people => people.distinct rfl

/-- The frame alone forces the source of a mediated response.
A nonzero sender has to act twice, on the feeling and directly on
the impact. Input 2 can do the first but cannot do the second. -/
private theorem source {a b : Nat} {r : CausalAccount DispositionTests.frame}
    (h : encounter r a b) (nz : b ≠ 0) : b = 1 := by
  obtain ⟨_,w,y,e,_,⟨row,rule,mem,_⟩,req,law,_,direct,link,_⟩ := h
  have first := r.produces y row rule b mem
  have second := r.produces e req law y link
  have third := r.produces e req law b direct
  simp only [DispositionTests.frame,DispositionTests.inputs] at first second third
  omega

/-- The original audience realizes one direction. Even independently
chosen rule books on this frame cannot realize the reverse too. -/
theorem oneWay :
    encounter DispositionTests.account 3 1 ∧
    ∀ (r s : CausalAccount DispositionTests.frame) (a b : Nat), a ≠ 0 → b ≠ 0 →
      encounter r a b → ¬ encounter s b a :=
  ⟨localEncounter viewer,fun _ _ _ _ ha hb left right =>
    left.1 ((source right ha).trans (source left hb).symm)⟩

/-- A constitutive observer can be absent. Hence neither role can
be filled by the always-present root to evade the obstruction. -/
theorem noParticipants {O D F G : Type} {x : Nat} {i : Ideas DispositionTests.frame}
    (r : CausalAccount DispositionTests.frame) (p : Observer i O) (q : Observer i D)
    (u : Audience F x) (v : Audience G x) : ¬ Participants r p q u v := by
  intro people
  obtain ⟨left,right⟩ := people.mutual
  obtain ⟨w,absent⟩ := p.absent
  obtain ⟨t,gone⟩ := q.absent
  exact oneWay.2 r r _ _ (fun eq => absent (.inl eq)) (fun eq => gone (.inl eq)) left right

/-- The action account cannot even host one of the audience scenes. -/
theorem noPerspective {F : Type} {x : Nat} (u : Audience F x)
    (i : Ideas frame) (a b : Nat) : localView u ≠ perspective i account a b := by
  intro same
  exact ApprovalEffortTests.binary
    ((congrArg (fun s => threeInputs s.account) same).mp u.impactInputs)

/-- Even changing every rule while keeping the action frame cannot
give the two directions. Every nonzero sender of a mediated impact
is 1, 11 or 14. No recipient can be in the same set. -/
def sender (b : Nat) := b = 1 ∨ b = 11 ∨ b = 14

theorem roles {a b : Nat} {r : CausalAccount frame}
    (h : encounter r a b) (hb : b ≠ 0) : sender b ∧ ¬ sender a := by
  obtain ⟨ab,w,y,e,ay,⟨row,rule,mem,_⟩,req,law,own,direct,link,_⟩ := h
  have first := r.produces y row rule b mem
  have left := r.produces e req law a own
  have right := r.produces e req law b direct
  have via := r.produces e req law y link
  simp only [frame,edge] at first left right via
  unfold sender
  grind (splits := 40)

theorem actionFrame {a b : Nat} (r s : CausalAccount frame) (ha : a ≠ 0) (hb : b ≠ 0)
    (left : encounter r a b) (right : encounter s b a) : False :=
  (roles left hb).2 (roles right ha).1

theorem noActionParticipants {O D F G : Type} {x : Nat} {i : Ideas frame}
    (r : CausalAccount frame) (p : Observer i O) (q : Observer i D)
    (u : Audience F x) (v : Audience G x) : ¬ Participants r p q u v := by
  intro people
  obtain ⟨left,right⟩ := people.mutual
  obtain ⟨w,absent⟩ := p.absent
  obtain ⟨t,gone⟩ := q.absent
  refine actionFrame r r ?_ ?_ left right
  · intro eq
    apply absent
    rw [eq]
    trivial
  · intro eq
    apply gone
    rw [eq]
    trivial

/-- The new III.27 witness meets the weaker requirement but cannot
meet the old one in its account. The original audience meets both. -/
theorem distinctTests :
    indirect frame 1 2 ∧ ¬ encounter account 1 2 ∧
    indirect DispositionTests.frame 3 1 ∧ encounter DispositionTests.account 3 1 :=
  ⟨indirectOfContact (by decide : (1 : Nat) ≠ 2)
      ApprovalEffortTests.Mediated.other ApprovalEffortTests.Mediated.impact,
    fun h => ApprovalEffortTests.binary (encounterRequirements h).2,
    (encounterRequirements oneWay.1).1,oneWay.1⟩

theorem actionIndirect {a b : Nat} (h : indirect frame a b)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 13) ∧ (b = 1 ∨ b = 2 ∨ b = 11 ∨ b = 14) := by
  obtain ⟨apart,u,e,away,first,own,link⟩ := h
  simp only [frame,edge] at first own link
  grind (splits := 50)

theorem audienceIndirect {a b : Nat} (h : indirect DispositionTests.frame a b)
    (hb : b ≠ 0) : a ≠ 2 ∧ (b = 1 ∨ b = 2) := by
  obtain ⟨apart,u,e,away,first,own,link⟩ := h
  simp only [DispositionTests.frame,DispositionTests.inputs] at first own link
  omega

/-- Even the allowed edges do not support an exchange. The only
nonzero candidate for both roles in each frame is 1. The two
directions may use different feelings, impacts, dates and triggers. -/
theorem noIndirectReturn {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (indirect frame a b → ¬ indirect frame b a) ∧
    (indirect DispositionTests.frame a b → ¬ indirect DispositionTests.frame b a) := by
  constructor
  · intro left right
    have apart := left.1
    have l := actionIndirect left ha hb
    have r := actionIndirect right hb ha
    omega
  intro left right
  have apart := left.1
  have l := audienceIndirect left hb
  have r := audienceIndirect right ha
  omega

/-- Possible absence rules out the root for each observer.
No restriction on the trigger or on its interpretation is needed. -/
theorem noIndirectObservers :
    (∀ {O D : Type} {i : Ideas frame} (p : Observer i O) (q : Observer i D),
      indirect frame p.subject q.subject → ¬ indirect frame q.subject p.subject) ∧
    (∀ {O D : Type} {i : Ideas DispositionTests.frame} (p : Observer i O) (q : Observer i D),
      indirect DispositionTests.frame p.subject q.subject →
      ¬ indirect DispositionTests.frame q.subject p.subject) := by
  have nonzero {W V : Type} {f : Frame Nat Nat W} {j : Ideas f}
      (x : Observer j V) (root : ∀ w, f.holds w 0) : x.subject ≠ 0 := by
    obtain ⟨w,gone⟩ := x.absent
    intro eq
    apply gone
    rw [eq]
    exact root w
  constructor
  · intro _ _ _ p q
    exact (noIndirectReturn (nonzero p (fun _ => trivial)) (nonzero q (fun _ => trivial))).1
  intro _ _ _ p q
  exact (noIndirectReturn (nonzero p (fun _ => .inl rfl)) (nonzero q (fun _ => .inl rfl))).2

/-- Paul labels himself 3 and Peter 1. In the reverse report
the local names exchange roles. Each uses a copy of the operation
trial, applying it to the other person's booking. -/
theorem exchange :
    (episode viewer viewer.names).love 2 () ∧ Begins positive plan ∧
    (grievance viewer negative place).hate (1 : Nat) () ∧
    (reading false 1).reply.hate (1 : Nat) () ∧
    refuses viewer negative theirs ∧ revenge viewer negative plan ∧
    ¬ Compatible (claims place 2) 3 1 ∧ ¬ Compatible (claims place 2) 1 3 := by
  obtain ⟨love,act,hate,retort,deny,answer,conflict⟩ :=
    exchangeOfReports viewer positive negative place tickets ground reg (regard true)
      (SharedPreferenceTests.named true) ⟨only true,calibration,.inr rfl⟩ path (sole true)
      compared (place.blocks viewer.distinct single) ⟨1,rfl,rfl⟩ (sole false)
      (PromotingActionTests.ready true) block note.toAddress note.loss (reading false 1) (memory false)
      ⟨innocent false 1,ReciprocatedHatredTests.dated false,cover false 1 (.inl rfl),
      meet false⟩ negative reg ⟨alone,tracked,.inr rfl⟩ path (sole false)
      (fun y _ => booking y)
  exact ⟨love,act,hate,retort,deny,answer,conflict place id⟩

/-- Paul's attempted booking and Peter's attempt to stop it
require opposite settings of the same operation toward 6. -/
theorem settings :
    account.exerts (d.date positive.date) 4 6 ∧
    ¬ account.exerts (d.date negative.date) 4 6 ∧
    ¬ III.ForecastRestraintTests.survives false false := by
  obtain ⟨a,start,_⟩ := exchange.2.1
  obtain ⟨b,back,_⟩ := exchange.2.2.2.2.2.1
  have one : a = 4 := start.1
  have two : b = 4 := back.1
  subst a b
  exact ⟨start.2.2.2.2.2.2.2.1.mpr rfl,mt back.2.2.2.2.2.2.2.1.mp Bool.false_ne_true,
    ForecastRestraintTests.contrasts.1⟩

theorem outside :
    Withdrawal.replay d account panel 2 3 6 ∧ Withdrawal.broken d account 2 3 6 :=
  let result := passive negative circuit (good 2 (by decide)) (good 3 (by decide))
    exchange.2.2.1.1 ⟨rfl,.inl rfl⟩
  ⟨result.1,result.2.1⟩

/-- Both trials concern exactly the same physical dates of 6.
The first observer sees the entire history. The second cannot
distinguish two different explanations of the negative answer. -/
theorem twoViews :
    ActiveJoy.active circuit 3 6 ∧ ¬ ActiveLimit.alternatives circuit 3 6 ∧
    ActiveLimit.refers ActiveLimitTests.circuit 0 1 6 .pain ∧
    ¬ ActiveJoy.active ActiveLimitTests.circuit 1 6 := by
  have active := ActiveJoy.exactView circuit 3 6 (fun _ same => same)
  have decline : negative.feels := exchange.2.2.1.1
  have pass := passive negative circuit (good 2 (by decide)) (good 3 (by decide))
    decline ⟨rfl,.inl rfl⟩
  exact ⟨active,fun ways => pass.2.2 ways active,
    observed negative circuit (good 2 (by decide)) (good 3 (by decide)) decline
      ActiveLimitTests.circuit (ActiveLimitTests.good 0) (ActiveLimitTests.good 1)
      rfl rfl rfl (ActiveLimitTests.ways 1)⟩

/-- Shared enjoyment in the picture abolishes this grievance.
Private rivalry about the single seat is also consistent with
an actual room where both claims are jointly exercisable. -/
theorem mistaken :
    (episode viewer viewer.names).love 2 () ∧
    ¬ (grievance viewer FavouredBeliefTests.misplaced room).hate (1 : Nat) () ∧
    (grievance viewer negative place).hate (1 : Nat) () ∧
    Compatible (claims room 2) 3 1 ∧ Compatible (claims room 2) 1 3 := by
  have one : (claims room 2).internalTo 1 1 := ⟨⟨0,rfl,.inl rfl⟩,fun _ => id⟩
  have three : (claims room 2).internalTo 3 1 :=
    ⟨⟨0,rfl,.inl rfl⟩,fun _ _ => ⟨rfl,.inr rfl⟩⟩
  exact ⟨sharing.1,fun hurt => sharing.2.2.2.1 hurt.1,exchange.2.2.1,⟨1,three,one⟩,1,one,three⟩

theorem otherSource :
    (grievance viewer negative place).hate (1 : Nat) () ∧
    Affect.avoids (hear false).response ∧ ¬ (reading false 5).reply.hate (1 : Nat) () :=
  ⟨exchange.2.2.1,ReciprocatedHatredTests.thirdParty.2.1,ReciprocatedHatredTests.thirdParty.2.2.2.2⟩

end
end Ethica.Proofs.IV.OpposedRivalsTests
