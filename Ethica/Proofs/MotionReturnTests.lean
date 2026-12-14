import Ethica.Proofs.MotionReturn
import Ethica.Proofs.ExternalDestructionTests

namespace Ethica.Proofs.III.MotionReturnTests

open I II PartII Sustaining ExternalDestruction ExternalDestructionTests MotionReturn
open DurationKnowledgeTests (frame ground powers)

/-- Transfer 4 to 5 twice. Even if 3 stops giving, 4 and 5
can still supply one another and 5 can still supply 6. -/
def moves (give : Bool) : List (Nat × Nat) :=
  (if give then [(3,4)] else []) ++ [(4,5),(5,6),(6,3),(5,4),(4,5)]

def circuit (give : Bool) : Scope frame Nat :=
  { marked with via := fun a b => (a,b) ∈ moves give ∨ (a = 2 ∧ b = 1) }

def team (z : Nat) := z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6

variable {give : Bool} {a b : Nat}

private theorem options (mem : (a,b) ∈ moves give) :
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨
    (a = 6 ∧ b = 3) ∨ (a = 5 ∧ b = 4) := by
  cases give <;> simp [moves] at mem <;> omega

theorem dates (give : Bool) : DatedLaws (circuit give) := by
  refine ⟨ExternalDestructionTests.dated.absolute,?_⟩
  rintro a b (mem|⟨rfl,rfl⟩)
  · have := options mem
    intro v n hit
    simp only [circuit,marked,ite_eq_right (show ¬ a ≤ 2 by omega),
      ite_eq_right (show ¬ b ≤ 2 by omega)] at hit ⊢
    exact .inr (hit.resolve_left (by omega))
  · exact ExternalDestructionTests.dated.transmits 2 1 ⟨by decide,rfl⟩

theorem transfers (give : Bool) : valid (circuit give) (moves give) := by
  intro a b mem
  have cases' := options mem
  refine ⟨by omega,fun s => (by omega : a ≠ 0) (Witness.only s),.inl mem,?_⟩
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold frame Witness.frame <;> decide

theorem origin (give : Bool) : OriginOn (round (circuit give) (moves give)) team := by
  rintro _ _ (rfl|rfl|rfl|rfl)
  · exact .inr ⟨6,recorded (transfers give) (by simp [moves]),by unfold team; decide⟩
  · exact .inr ⟨5,recorded (transfers give) (by simp [moves]),by unfold team; decide⟩
  · exact .inr ⟨4,recorded (transfers give) (by simp [moves]),by unfold team; decide⟩
  · exact .inr ⟨5,recorded (transfers give) (by simp [moves]),by unfold team; decide⟩

private theorem sourceOnly (link : Link (circuit give) a 3) : a = 6 := by
  rcases link.2.2.1 with mem|bad
  · have := options mem; omega
  · cases bad.2

theorem encounter (give : Bool) : ExternalDestruction.Exercise (circuit give) profile world := by
  constructor
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
    ⟨by decide,fun s => Nat.succ_ne_zero 1 (Witness.only s),
      .inr ⟨rfl,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,?_,?_,?_⟩
  · apply byReserve (fun v _ => v.2) (fun _ => 1) 0
    · exact fun v yes => Nat.le_of_eq (yes.resolve_left (by decide)).2
    · intro z edge v on
      obtain rfl := sourceOnly edge
      exact (on.resolve_left (by decide)).2
    · exact fun _ _ => Nat.lt_succ_self _
  · intro v z edge _
    obtain rfl := sourceOnly edge
    exact fun _ n _ _ _ _ _ =>
      ⟨(true,n+1),rfl,rfl,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩
  · rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [circuit,marked]

/-- The previous criterion fails even if we are free to choose
a different internally supplied group. -/
theorem noWithdrawal :
    ¬ ∃ group, supplied (circuit true) group ∧ Sustaining.withdrawal (circuit true) group 3 := by
  rintro ⟨group,work,loss⟩
  have own := loss group (fun _ h => h) work (fun _ h _ => h)
  obtain ⟨u,hu,edge⟩ := work 3 own
  obtain rfl := sourceOnly edge
  obtain ⟨v,hv,link⟩ := work 6 hu
  have five : v = 5 := by
    rcases link.2.2.1 with mem|bad
    · have := options mem; omega
    · cases bad.2
  subst v
  obtain ⟨w,hw,next⟩ := work 5 hv
  have four : w = 4 := by
    rcases next.2.2.1 with mem|bad
    · have := options mem; omega
    · cases bad.2
  subst w
  let rest := fun z : Nat => z = 4 ∨ z = 5 ∨ z = 6
  have sub : ∀ z, rest z → group z := by
    rintro _ (rfl|rfl|rfl)
    exact hw
    exact hv
    exact hu
  have live : supplied (circuit true) rest := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨5,.inr (.inl rfl),transfers true 5 4 (by simp [moves])⟩
    · exact ⟨4,.inl rfl,next⟩
    · exact ⟨5,.inr (.inl rfl),link⟩
  exact (by unfold rest; decide : ¬ rest 3)
    (loss rest sub live (fun _ _ e => .inr (.inr (sourceOnly e))))

theorem exchange :
    (∀ z, team z → (circuit true).present z start 0) ∧ world.canDestroy 2 3 ∧
    Perseveres powers (circuit true) profile world 3 ∧
    ¬ ∃ group, supplied (circuit true) group ∧ Sustaining.withdrawal (circuit true) group 3 := by
  have book : accounts (moves true) (fun _ => 2) (fun _ => 2) := by
    have perm : ((moves true).map Prod.fst).Perm ((moves true).map Prod.snd) := by
      unfold moves
      decide
    intro z
    rw [perm.count_eq]
  refine ⟨?_,⟨rfl,rfl⟩,p6OfExchange ground powers (dates true) (encounter true)
    (origin true) mode (.inl rfl) (transfers true) book (fun _ _ => rfl),noWithdrawal⟩
  rintro _ (rfl|rfl|rfl|rfl) <;> exact .inr ⟨rfl,Nat.zero_le _⟩

def finalStock (z : Nat) := if z = 3 then 3 else if z = 4 then 1 else 2

/-- Delete just the transfer out of 3. Accounting still holds:
3 gains exactly what 4 loses. The challenge remains real. -/
theorem drift :
    accounts (moves false) (fun _ => 2) finalStock ∧
    ¬ proportional (fun _ => 2) finalStock ∧
    DatedLaws (circuit false) ∧ ExternalDestruction.Exercise (circuit false) profile world ∧
    ModeWithGap (circuit false) 3 ∧ team 3 ∧ valid (circuit false) (moves false) ∧
    OriginOn (round (circuit false) (moves false)) team ∧
    world.canDestroy 2 3 ∧ ¬ contributes (circuit false) 3 ∧
    ¬ Perseveres powers (circuit false) profile world 3 := by
  have idle : ¬ contributes (circuit false) 3 := by
    rintro ⟨z,edge,_⟩
    simpa [moves,circuit] using edge.2.2.1
  refine ⟨?_,fun ratio => (by unfold finalStock; decide :
    ¬ 2 * finalStock 4 = finalStock 3 * 2) (ratio 3 4),dates false,encounter false,
    mode,.inl rfl,transfers false,origin false,⟨rfl,rfl⟩,idle,?_⟩
  · intro z
    simp [moves,finalStock,List.count_cons]
    repeat' first | omega | split
  · rintro ⟨_,⟨z,edge,_,back,_⟩,_⟩
    exact idle ⟨z,edge,back⟩

end Ethica.Proofs.III.MotionReturnTests
