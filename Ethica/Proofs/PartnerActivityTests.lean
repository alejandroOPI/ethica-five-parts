import Ethica.Proofs.PartnerActivity
import Ethica.Proofs.ActualEssenceTests

namespace Ethica.Proofs.III.PartnerActivityTests

open I II HumanEssence ActualEssence ActualEssenceTests PartnerActivity AnswerPaths
open SustainingTests ExternalDestructionTests DurationKnowledgeTests ExternalDurationTests

private theorem datedHere (y : Nat) (member : y = 3 ∨ feeds assisted 3 y) (s : W) :
    frame.holds s y ↔ ∃ j, assisted.present y s j := by
  have big : 3 ≤ y := member.elim (fun eq => by omega)
    (fun via => by have := destination via.1; omega)
  change y = 0 ∨ s.1 = true ↔ _
  simp only [assisted,marked,ite_eq_right (show ¬ y ≤ 2 by omega)]
  exact ⟨fun here => ⟨0,here.imp_right fun yes => ⟨yes,Nat.zero_le _⟩⟩,
    fun ⟨_,on⟩ => on.imp_right And.left⟩

theorem pair : (4 : Nat) ≠ 3 ∧ Reciprocal frame 4 3 :=
  PartnerActivity.reciprocal ground.cognition schedule feedback (datedHere _ (.inl rfl))
    (datedHere _ (.inr feedback))

private theorem through (relay : Bool) :
    I.Covers (rule relay).uses (fun i => feeds assisted 3 i.1) 3 := by
  intro c start steps
  have next : (c 1).1 = 4 := by rw [(steps 0).2.1,start]; cases relay <;> rfl
  exact ⟨1,show feeds assisted 3 (c 1).1 by rw [next]; exact feedback⟩

private theorem back (y) (mem : feeds assisted 3 y) :
    I.Covers (rule true).uses (decisive (reported assisted (send false) 3)) y := by
  intro c first steps
  have next : c 1 = (3,0) := by
    have eq : c 1 = input true (c 0).1 (c 0).2 := Prod.ext (steps 0).2.1 (steps 0).2.2
    rw [eq,first,destination mem.1]
    rfl
  refine ⟨1,?_⟩
  rw [next]
  exact fun _ _ no _ => (no ⟨rfl,4,feedback,by simp [send]⟩).elim

/-- Every question of 4 consults 3 at zero. Only that answer of
3 returns. Even so, changing 4's act must change the contribution. -/
theorem recovered :
    (∃ k z, striving assisted shortHistory (rule true) (send false) 3 start 4 k z) ∧
    (∀ v, assisted.present 3 v 0 →
      (striving assisted shortHistory (rule true) (send false) 3 start =
       striving assisted shortHistory (rule true) (send false) 3 v ↔
       activity shortHistory (feeds assisted 3) start =
       activity shortHistory (feeds assisted 3) v)) ∧
    activity shortHistory (feeds assisted 3) start ≠
      activity shortHistory (feeds assisted 3) (true,1) := by
  obtain ⟨⟨y,k,z,path,hit,_⟩,_,read⟩ := identification ground (shortLaw true) schedule
    together.1 (together.2.withdrawal together.1 (.inl rfl))
    (fun y via => registers false y via.1) (w := start) (n := 0) present datedHere
    (through true) back
  refine ⟨⟨k,z,destination path.1 ▸ hit⟩,read,?_⟩
  intro same
  have eq := fromMembers ground (shortLaw true) (through true) same
    (a := brief start 3) (b := brief (true,1) 3) rfl rfl
  exact indirect.2.2.2.2 eq

private theorem two : ∃ a b : Prop, a ≠ b :=
  ⟨True,False,fun eq => eq.mp trivial⟩

private theorem laterLive : assisted.present 3 (true,1) 0 :=
  .inr ⟨rfl,Nat.zero_le _⟩

/-- Enlarging the description to every other II.D2 reciprocal
loses the guarantee on this very graph. Mode 5 qualifies, yet its
inputs can run indefinitely through 6, 7, ... without visiting 3. -/
theorem tooBroad :
    Reciprocal frame 5 3 ∧ ¬ feeds assisted 3 5 ∧
    agreement powers assisted (rule true).uses (send false) 3 (feeds assisted 3) 0 ∧
    ¬ agreement powers assisted (rule true).uses (send false) 3
      (fun y => y ≠ 3 ∧ Reciprocal frame y 3) 0 := by
  have five : Reciprocal frame 5 3 :=
    ⟨fun _ => or_congr (iff_of_false (by decide) (by decide)) Iff.rfl,
      .via (.inr (by decide)) (.self _),.via (.inr (by decide)) (.self _)⟩
  refine ⟨five,fun edge => (by decide : (5 : Nat) ≠ 4) (destination edge.1),
    sufficient ground (through true) back,?_⟩
  intro broad
  have cost := agreementIff (members := fun y => y ≠ 3 ∧ Reciprocal frame y 3)
    (out := send false) ground powers (rule true) two (by decide : start ≠ (true,1))
    (show assisted.present 3 start 0 from present) laterLive
  have cover := (cost.mp broad).2 5 ⟨by decide,five⟩
  obtain ⟨n,hit⟩ := cover (fun n => (5+n,0)) rfl (by
    intro n
    simp [rule,input,Nat.add_assoc,show 5+n ≠ 4 by omega])
  have off (p : Prop) : ¬ reported assisted (send false) 3 (5+n,0) p :=
    fun h => (by omega : 5+n ≠ 3) h.1
  exact (hit True False (off True) (off False)).mp trivial

/-- Even when every returning answer needed to identify 3 is
available, the inputs of 4 can go on through 5, 6, ... without 3.
The same act of 3 is then compatible with two different acts of 4. -/
theorem missedPartner :
    Reciprocal frame 4 3 ∧
    recovers powers assisted mechanism.uses (send true) 3 0 ∧
    I.Covers mechanism.uses (fun i => feeds assisted 3 i.1) 3 ∧
    ¬ agreement powers assisted mechanism.uses (send true) 3 (feeds assisted 3) 0 ∧
    ∃ (u : History frame W Schedule) (l : Mechanism frame Schedule Nat Prop),
      l.uses = mechanism.uses ∧ Operation powers u l ∧
      striving assisted u l (send true) 3 start = striving assisted u l (send true) 3 (true,1) ∧
      ∃ a b c, u.acts start 3 a ∧ u.acts (true,1) 3 a ∧
        u.acts start 4 b ∧ u.acts (true,1) 4 c ∧ b ≠ c := by
  have miss : ¬ I.Covers mechanism.uses (decisive (reported assisted (send true) 3)) 4 := by
    intro cover
    obtain ⟨n,hit⟩ := cover (fun n => (4+n,0)) rfl
      (fun n => ⟨by simp,by simp [Nat.add_assoc],rfl⟩)
    have off (p : Prop) : ¬ reported assisted (send true) 3 (4+n,0) p :=
      fun h => (by omega : 4+n ≠ 3) h.1
    exact (hit True False (off True) (off False)).mp trivial
  have ne : start ≠ (true,1) := by decide
  have cost := agreementIff (members := feeds assisted 3) (out := send true)
    ground powers mechanism two ne (show assisted.present 3 start 0 from present) laterLive
  refine ⟨pair.2,allLaws,through false,fun yes => miss ((cost.mp yes).2 _ feedback),?_⟩
  obtain ⟨u,l,edges,op,same,b,c,left,right,diff⟩ :=
    independentMember (m := mechanism) ground powers ne miss
  obtain ⟨_,_,all⟩ := I.totalOperation ground powers op
  obtain ⟨a,first,_⟩ := (all start 3).2
  obtain ⟨d,last,only⟩ := (all (true,1) 3).2
  have eq := (allLaws u l edges op start present a first.1 d
    ⟨_,laterLive,last.1⟩).mp ((measured last.1 only).symm.trans same.symm)
  exact ⟨u,l,edges,op,same,a,b,c,first.1,eq ▸ last.1,left,right,diff⟩

/-- Redirect 3's input to 2 while 4 continues to consult 3.
The standing supply stays fixed. The local law may ignore inputs. -/
def diverted : Mechanism frame Schedule Nat Prop where
  test a k := a k
  enabled _ _ := True
  uses i j := j.1 ≠ 0 ∧ i.1 = (if j.1 = 3 then 2 else if j.1 = 4 then 3 else j.1+1) ∧
    i.2 = 0
  causal := by
    intro i j edge
    refine .inr ⟨edge.1,?_⟩
    have := edge.2.1
    split at this <;> try split at this
    all_goals omega
  answer _ _ _ _ := True
  localAnswer _ _ _ _ _ _ := rfl

/-- Here every chain from 4 reaches a decisive question at 3.
A chain from 3 can avoid 4. The subject varies at fixed partner
activity even though the same two modes still meet II.D2. -/
theorem missedSubject :
    Reciprocal frame 4 3 ∧
    (∀ y, feeds assisted 3 y →
      I.Covers diverted.uses (decisive (reported assisted (send true) 3)) y) ∧
    ¬ agreement powers assisted diverted.uses (send true) 3 (feeds assisted 3) 0 ∧
    ∃ (u : History frame W Schedule) (l : Mechanism frame Schedule Nat Prop),
      l.uses = diverted.uses ∧ Operation powers u l ∧
      activity u (feeds assisted 3) start = activity u (feeds assisted 3) (true,1) ∧
      ∃ a b, u.acts start 3 a ∧ u.acts (true,1) 3 b ∧ a ≠ b := by
  have miss : ¬ I.Covers diverted.uses (fun i => feeds assisted 3 i.1) 3 := by
    let c := fun n : Nat => (if n % 2 = 0 then 3 else 2,0)
    have step (n) : diverted.uses (c (n+1)) (c n) := by
      by_cases even : n % 2 = 0
      · simp [diverted,c,even,show (n+1) % 2 ≠ 0 by omega]
      · simp [diverted,c,even,show (n+1) % 2 = 0 by omega]
    intro cover
    obtain ⟨n,hit⟩ := cover c rfl step
    have eq := destination hit.1
    simp [c] at eq
    split at eq <;> contradiction
  have ne : start ≠ (true,1) := by decide
  have cost := agreementIff (members := feeds assisted 3) (out := send true)
    ground powers diverted two ne (show assisted.present 3 start 0 from present) laterLive
  refine ⟨pair.2,?_,fun yes => miss (cost.mp yes).1,
    independentSubject (m := diverted) ground powers ne two miss⟩
  intro y mem c first steps
  have eq : (c 1).1 = 3 := by rw [(steps 0).2.1,first,destination mem.1]; rfl
  exact ⟨1,by rw [show c 1 = (3,(c 1).2) from Prod.ext eq rfl]; exact affirmative _⟩

end Ethica.Proofs.III.PartnerActivityTests
