import Ethica.Proofs.ExcessiveAttachment
import Ethica.Proofs.LimitedPleasureTests

namespace Ethica.Proofs.IV.ExcessiveAttachmentTests

open I II III III.HelpfulImageTests III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.StrengthOfDesireTests (circuit good at2 at4 means useful gain smallKeep
  more43 more32 grow43 grow32 cap4 both)
open III.HelpfulImage PersistentPassion PassionStrength ExcessiveAttachment

/-- One encounter recalled once. The observation is at delay
zero of the comparison, with the contact itself at date one. -/
def episode : Series circuit 4 true Unit where
  source _ := 2
  mark _ := 3
  atDate _ := 1
  contact _ := hit
  date _ _ := 2
  following _ _ := by decide
  initial := good 4 (by decide)
  tested _ _ := good 2 (by decide)

def jobs (j : Fin 2) := if j.val = 0 then 6 else 5

def desire (shared : Bool) := circuit.wants (means shared) 4 2 true

/-- A separate plan for repairing the loss of exercise 6. -/
def repair : circuit.Means where
  move _ := 9
  plan :=
    { operations := (· = 9)
      key := id
      background := fun _ _ => False
      rule := fun _ req => req = (· = 9) }

def rival := circuit.wants repair 2 3 false

theorem competing : rival 9 ∧ Capacity rival 1 := by
  have ask : rival 9 := by
    apply (circuit.wantsIff repair (good 2 (by decide)) (good 3 (by decide)) _).mpr
    refine ⟨6,?_,⟨rfl,?_⟩,rfl⟩
    · exact ⟨(at2 6).mpr (.inr rfl),mt (StrengthOfDesireTests.at3 6).mp (by decide)⟩
    · exact ⟨⟨_,rfl,fun _ mem diff => (diff mem).elim⟩,by rintro _ rfl _; rfl⟩
  refine ⟨ask,CapacityTests.single 9 ask ?_⟩
  rintro x ⟨e,_,rfl,_⟩
  rfl

theorem requested (shared : Bool) (u : Nat) :
    desire shared u ↔ u = 7 ∨ u = (if shared then 7 else 8) := by
  unfold desire
  rw [circuit.wantsIff _ (good 4 (by decide)) (good 2 (by decide))]
  constructor
  · rintro ⟨e,⟨yes,_⟩,_,rfl⟩
    rcases (at2 e).mp yes with rfl|rfl
    · left; cases shared <;> rfl
    right; cases shared <;> rfl
  rintro (rfl|rfl)
  · exact ⟨5,⟨(at2 5).mpr (.inl rfl),at4 _⟩,useful shared _,by cases shared <;> rfl⟩
  exact ⟨6,⟨(at2 6).mpr (.inr rfl),at4 _⟩,useful shared _,by cases shared <;> rfl⟩

theorem possible (j : Fin 2) : episode.possible 0 (jobs j) := by
  intro t _
  refine ⟨(),(congrFun (episode.result () t) _).mp ?_⟩
  rw [readings circuit episode.initial (episode.tested () t)]
  exact ⟨(at2 _).mpr (by unfold jobs; split <;> simp),at4 _⟩

theorem separate :
    (SoughtRelief.feeling d (day 4) account panel 2).love 2 () ∧
    ¬ frame.holds (d.date 2) 2 ∧ d.event 4 1 7 ∧ ¬ d.event 2 1 7 ∧
    moreWays rival (desire false) ∧
    ∀ agenda, Capacity agenda 2 → (∀ x, desire false x → agenda x) → ¬ agenda 9 := by
  have inj : Function.Injective (fun j => (means false).move (circuit.wire (jobs j))) := by
    intro j k
    have options (u : Fin 2) : u = 0 ∨ u = 1 := by omega
    rcases options j with rfl|rfl <;> rcases options k with rfl|rfl <;> decide
  obtain ⟨u,_,atDate⟩ := p44 episode (means false)
    (by rintro ⟨⟩ ⟨⟩; exact ⟨(),fun _ _ _ either => either.elim id id⟩)
    jobs possible (fun _ => useful false _) inj cap4
    (fun _ _ _ e impossible => (at4 e impossible).elim)
    (fun _ _ _ => ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,by simp [episode,frame,edge]⟩)
    7 (CounteringAffectTests.pressure 6 (.inr rfl)) rival competing.2
  obtain ⟨love,absent,more,full,_⟩ := atDate 0 (Nat.le_refl _)
  exact ⟨love,by simp [d,stage,frame,live],LimitedPleasureTests.option,absent,more,
    fun agenda size keep => full agenda size.2 keep 9 (show ¬ desire false 9 by rw [requested]; decide)⟩

/-- Merging the controls leaves the same attachment and the same
bodily exclusion. It makes room for the competing repair. -/
theorem merged :
    (SoughtRelief.feeling d (day 4) account panel 2).love 2 () ∧
    ¬ d.event 2 1 7 ∧ ¬ moreWays rival (desire true) ∧
    ∃ agenda, Capacity agenda 2 ∧ (∀ x, desire true x → agenda x) ∧ agenda 9 := by
  refine ⟨separate.1,separate.2.2.2.1,?_,(fun x => x = 7 ∨ x = 9),
    GiftTests.twoItems (by decide : (7:Nat) ≠ 9),
    fun x ask => .inl (((requested true x).mp ask).elim id id),.inr rfl⟩
  rintro ⟨n,fit,no⟩
  have bounded := (show Capacity (desire true) 1 from both true true).2 _ fit
  obtain ⟨family,_,inj⟩ := fit
  exact no ⟨fun _ => 9,fun _ => competing.1,by intro i j _; omega⟩

theorem stronger (shared : Bool) :
    (1 < (if shared then 1 else 2) ↔ circuit.fresh (means shared) 4 3 2 true) ∧
    (circuit.fresh (means shared) 4 3 2 true ↔ shared = false) :=
  ⟨(ExcessiveAttachment.boundary (means shared) (good 4 (by decide)) (good 3 (by decide)) (good 2 (by decide))
    more43 more32 grow43 grow32 (smallKeep shared) (gain shared).2.1).1,(gain shared).2.2⟩

end Ethica.Proofs.IV.ExcessiveAttachmentTests
