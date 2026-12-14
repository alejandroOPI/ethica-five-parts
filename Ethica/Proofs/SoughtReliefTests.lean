import Ethica.Proofs.CapacityTests
import Ethica.Proofs.SoughtRelief
import Ethica.Proofs.RecallReliefTests

namespace Ethica.Proofs.III.SoughtReliefTests

open I II PartII AwareEffort ActualEssence Sustaining Imagery PowerVariation Coactivation
open HelpfulImage HelpfulImageTests HinderingImageTests SupportForImagesTests
open RecallRelief RecallReliefTests SoughtRelief

/-- Two continuations of the same first four trials. In one the
old partners can exercise their rule again. In the other a different
event bears the remembered mark. -/
def dateIndex (b : Bool) (n : Nat) := if n = 4 ∧ b = true then 2 else n

def run (b : Bool) : Trials o Nat where
  date n := d.date (dateIndex b n)
  actual n := d.actual (dateIndex b n)
  fidelity n := d.fidelity (dateIndex b n)
  event n := d.event (dateIndex b n)

theorem registered (b) : (run b).Registered account 1 := by
  obtain ⟨e,hit⟩ := event 0
  exact ⟨fun n => HelpfulImageTests.laws (dateIndex b n),⟨0,e,hit,d.represented ground reg 0 e hit⟩,
    fun no => (no rfl).elim⟩

/-- The recovered result 6 on its own was also available in the
original encounter. What distinguishes this performance is the
participation of 4. Fatigue event 7 is already unambiguous. -/
def news (w : World) (z x : Nat) :=
  x = 2 ∧ (z = 7 ∨ (z = 6 ∧ account.exerts w 4 z))

theorem sound (w z x) (sign : news w z x) (now : frame.holds w z) : ¬ frame.holds w x := by
  rcases sign with ⟨rfl,rfl|⟨rfl,acts⟩⟩
  · exact vetoed.1 7 2 ⟨rfl,rfl⟩ w now
  have here : pattern w.2 := acts.1
  change w.2 ≠ Scene.encounter
  unfold pattern at here
  grind

abbrev next (b) := (run b).date 4
abbrev joy (b) := (feeling (run b) (day 3) account question 4).joy ()

/-- On any selection of the old responses containing 6, the only
possible survivor at idle recall is 5. Its inputs are unchanged. -/
theorem matchedPanel {p : Nat → Prop} (sub : ∀ v, p v → panel v) :
    control (day 3) (day 2) account p 4 := by
  intro s v check on
  rcases sub v check with rfl|eq
  · refine ⟨(),?_,?_⟩
    all_goals
      intro z ne active
      simp [day,atTime,d,stage,account,acts,ideas] at active ⊢
      grind [live]
  exact matched 3 s v eq on

/-- Run the entire request on either panel. Establish hatred from
the observed loss and the carrier, independently of the answer. -/
theorem comparisons (b : Bool) (p : Nat → Prop) (sub : ∀ v, p v → panel v) (six : p 6) :
    (feeling (run b) (day 2) account p 3).hate 2 () ∧ tries ∧
    presents (run b) 1 code (news (next b)) 2 6 4 4 ∧
    veto (run b) 1 (news (next b)) 4 2 ∧
    ¬ presents (run b) 1 (ImaginedAffection.signature ideas) (news (next b)) 1 3 4 2 ∧
    ((feeling (run b) (day 3) account p 4).joy () ↔ b = true) := by
  have req : requiresBody account o.subject p := fun v mark => need v (sub v mark)
  have trial (n) : TrialsOfPower (day n) account p :=
    ⟨(power n).reg,fun v yes => (power n).observed v ⟨sub v yes.1,yes.2⟩,
      fun s v mark => (power n).remove s v (sub v mark)⟩
  have old : bodily (day 2) account p 6 := ⟨six,baseline.2⟩
  have event4 : d.event 3 1 4 := ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
  have cause : frame.cause 2 4 := .inr (.inl ⟨.inr rfl,.inr rfl⟩)
  have loss := HinderingImage.fromCarrier d ground (ImaginedAffection.actual d ground reg event4)
    (natureOfCause ground.cognition cause) (.edge cause) req (trial 2) (trial 3) old (matchedPanel sub) (tight 3 (by decide))
  have onlyFive (v) (hit : bodily (day 3) account p v) : v = 5 := by
    rcases sub v hit.1 with eq|rfl
    · exact eq
    exact (loss.2.1.2 hit).elim
  have bounded : ∃ k, Capacity (bodily (day 3) account p) k := by
    by_cases five : p 5
    · exact ⟨1,CapacityTests.single 5 ⟨five,(),member req five ⟨rfl,by decide⟩⟩ onlyFive⟩
    exact ⟨0,CapacityTests.empty fun v hit => five (onlyFive v hit ▸ hit.1)⟩
  obtain ⟨k,size⟩ := bounded
  have hate := hatredOfRestraint ground reg req (trial 2) (trial 3) loss size (by
    intro v hit
    obtain rfl := onlyFive v hit
    exact ⟨hit.1,(),member req hit.1 ⟨rfl,by decide⟩⟩)
  have within (v) (same : display.atLevel 1 (d.date 3) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 3 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inr rfl⟩
  have opposed (w) : frame.holds w 4 → ¬ frame.holds w 2 := by
    simp [frame,live,pattern]
    grind
  have nextPower : TrialsOfPower (atTime (run b) 4) account p := trial (dateIndex b 4)
  have fixed : control (day 3) (atTime (run b) 4) account p 4 := by
    cases b
    · intro s v check yes
      rcases sub v check with rfl|rfl
      · exact (yes.2 rfl).elim
      have bad : live (true,.fatigue) 6 := yes
      simp [live] at bad
    · exact matchedPanel sub
  have ready : ∃ req, account.rule 6 req ∧ req 4 ∧
      ∀ v, req v → v ≠ 4 → account.exerts (next b) v 6 := by
    refine ⟨_,Rule.fresh,.inr rfl,fun v yes ne => ?_⟩
    rw [yes.resolve_right ne]
    exact ⟨rfl,.inl rfl⟩
  have link (_ : asks) (k) (key : memory.code 4 k) (_ : memory.active 3 4 k) :
      carries (run b) 1 code 4 k := by
    cases b
    · exact ⟨7,vetoed.2.2.1,Eq.symm key,.inr rfl⟩
    · exact ⟨6,prior.1,Eq.symm key,.inl rfl⟩
  have clear : ¬ veto (run b) 1 (news (next b)) 4 4 :=
    fun ⟨_,_,bad,_⟩ => (by decide : (4 : Nat) ≠ 2) bad
  have sign (z) (ev : (run b).event 4 1 z) (mark : code z 4) : news (next b) z 2 := by
    rcases mark.2 with rfl|rfl
    · cases b
      · have bad : live (true,.fatigue) 6 := ev.2.2
        simp [live] at bad
      · exact ⟨rfl,.inr ⟨rfl,.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩⟩
    · exact ⟨rfl,.inl rfl⟩
  obtain ⟨effort,image,stop,gone,balance,_,back⟩ :=
    III.p20 (d := run b) (arch := memory) (keys := keys) (j := 2) (y := 4)
      (n := 3) (news := news (next b)) (code := code) (x := 2)
      ground op (registered b) hate req (trial 2) (trial 3)
      old (matchedPanel sub) (tight 3 (by decide)) display (HelpfulImageTests.dated _) SupportForImagesTests.laws
      within ⟨(partner (z := 14) (.inr rfl)).2.2,minimal _ (.inr rfl),
      ⟨(),rfl,fun _ => rfl,monitor⟩⟩ (by decide) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      (fun _ _ => Nat.le_refl _),(fun _ _ _ _ _ => id)⟩ opposed
      ⟨nextPower,fixed,ready⟩ prior (fun k => by change code 6 k ↔ 4 = k; simp [code,eq_comm])
      link clear ⟨4,rfl,sign⟩
  refine ⟨hate,effort,image,stop,gone 1 3,fun yes => ?_,?_⟩
  · cases b
    · obtain ⟨v,⟨mark,_,on,_⟩,_⟩ := SupportForImages.witness (balance.mp yes)
      have bad : live (true,.fatigue) v := occurs on.1
      rcases sub v mark with rfl|rfl <;> simp [live] at bad
    · rfl
  · rintro rfl
    have retain : retainedRules (run true) account p 3 := by
      intro v check on
      have eq := onlyFive v ⟨check,(),member req check on⟩
      subst v
      exact ⟨_,Rule.plain,by rintro _ rfl; exact ⟨⟨rfl,rfl,by decide⟩,⟨rfl,rfl,by decide⟩⟩⟩
    refine (back retain).2 ⟨4,rfl,?_⟩
    intro z ev mark
    rcases mark.2 with rfl|rfl
    · rfl
    · have bad : Scene.recall = Scene.fatigue := ev.2.2
      cases bad

theorem outcomes (b : Bool) :
    (feeling (run b) (day 2) account question 3).hate 2 () ∧ tries ∧
    presents (run b) 1 code (news (next b)) 2 6 4 4 ∧
    veto (run b) 1 (news (next b)) 4 2 ∧
    ¬ presents (run b) 1 (ImaginedAffection.signature ideas) (news (next b)) 1 3 4 2 ∧
    (joy b ↔ b = true) := by
  exact comparisons b question (fun _ eq => .inr eq) rfl

/-- The same request and a sound exclusion accompany opposite
strict transitions. The successful continuation keeps 5 while
restoring 6. In fatigue even 5 disappears. -/
theorem contrasts (b : Bool) :
    (feeling (run b) (day 2) account panel 3).hate 2 () ∧ tries ∧
    veto (run b) 1 (news (next b)) 4 2 ∧
    ((feeling (run b) (day 3) account panel 4).joy () ↔ b = true) ∧
    (b = false → (feeling (run b) (day 3) account panel 4).sadness ()) := by
  obtain ⟨hate,effort,_,stop,_,gain⟩ := comparisons b panel (fun _ => id) (.inr rfl)
  refine ⟨hate,effort,stop,gain,?_⟩
  rintro rfl
  exact furtherLoss.2.2.2.2.2

end Ethica.Proofs.III.SoughtReliefTests
