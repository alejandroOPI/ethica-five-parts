import Ethica.Proofs.RecallRelief
import Ethica.Proofs.SupportForImagesTests
import Ethica.Proofs.HinderingImageTests

namespace Ethica.Proofs.III.RecallReliefTests

open I II PartII AwareEffort ActualEssence Sustaining Imagery PowerVariation Coactivation
open HelpfulImageTests HinderingImageTests SupportForImagesTests RecallRelief

def keys (_ : Unit) := some 4
def met (j z : Nat) := j = 2 ∧ z = 4
abbrev memory := imprint met 2

theorem monitor (w) (a) (here : scope.present 11 w 0) (act : history.acts w 11 a) :
    rule.test a () ↔ account.exerts w 14 16 := by
  change a = response w 11 at act
  subst a
  have yes := here.2.1
  simp [rule,response,group,yes,account,acts,live,pattern]
  exact Or.inl

theorem prior : BodilyDispositions.contact d.event account d.date 2 1 4 6 := by
  refine ⟨⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inr rfl⟩,by decide,_,Rule.fresh,
    .inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact ⟨rfl,.inl rfl⟩
  · exact ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩

abbrev asks := Request scope history rule send keys 11 (d.date 3) 4
abbrev tries := Attempt scope history rule send keys 11 (d.date 3) memory 3 2

theorem effort :
    conscious scope name history rule send 11 (display.atLevel 1) (d.date 3) ∧
    asks ∧ memory.imaged 3 4 4 ∧ tries := by
  have within (v) (same : display.atLevel 1 (d.date 3) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 3 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inr rfl⟩
  have opposed (w) : frame.holds w 4 → ¬ frame.holds w 2 := by
    simp [frame,live,pattern]
    grind
  obtain ⟨image,over⟩ := HinderingImage.requirements d ground reg appears (small 3)
    (tight 3 (by decide))
  exact (III.p13 (arch := memory) (keys := keys) (j := 2) (y := 4)
    ground op reg image test (tested 2) (tested 3)
    baseline (matched 3) over display (HelpfulImageTests.dated _) SupportForImagesTests.laws
    within (partner (z := 14) (.inr rfl)).2.2 (minimal _ (.inr rfl))
    ⟨(),rfl,fun _ => rfl,monitor⟩ (by decide) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (fun _ _ => Nat.le_refl _) (fun _ _ _ _ _ => id) opposed).2.2

/-- At the earlier recall the same marks are present, but one
route can afford each mark. The monitor gives a positive answer
so the archive receives no request for relief. -/
theorem affordable :
    presents d 1 (ImaginedAffection.signature ideas) excludes 1 3 2 2 ∧
    (∃ req, account.rule 6 req ∧ ∀ k, ImaginedAffection.signature ideas 3 k →
      ∃ z, d.event 2 1 z ∧ ImaginedAffection.signature ideas z k ∧
        ∀ y, req y → resource.load z + resource.cost y ≤ resource.limit (d.date 2)) ∧
    ¬ Request scope history rule send keys 11 (d.date 2) 4 := by
  have here := image 2 (by decide)
  refine ⟨here,(HinderingImage.affordableIff d).mp ?_,?_⟩
  · intro pressure
    exact (HinderingImage.barrier d ground reg
      (HinderingImage.coverOfImage d here) pressure).1 ⟨rfl,.inr rfl⟩
  · rintro ⟨_,_,v,_,_,⟨_,rfl,_,_,a,act,eq⟩,negative,_⟩
    change a = v at eq
    subst v
    change a = response (d.date 2) 11 at act
    subst a
    exact negative ⟨.inl rfl,rfl,rfl⟩

/-- No key and a shallow inscription are separate failures. -/
theorem limits :
    loss 3 ∧ conscious scope name history rule send 11 (display.atLevel 1) (d.date 3) ∧
    memory.imaged 3 4 4 ∧
    ¬ Attempt scope history rule send (fun _ => none) 11 (d.date 3) memory 3 2 ∧
    asks ∧ ¬ Attempt scope history rule send keys 11 (d.date 3) (imprint met 1) 3 2 := by
  refine ⟨HinderingImageTests.persists.2.2.1,effort.1,effort.2.2.1,disconnected,effort.2.1,?_⟩
  rintro ⟨u,y,_,active,_⟩
  exact (by decide : ¬ 2 ≤ 1) ((imprintIff met 1 3 u y).mp active).1

def code (z k : Nat) := k = 4 ∧ (z = 6 ∨ z = 7)

theorem fulfilled :
    tries ∧ presents d 1 code against 2 6 4 4 ∧ veto d 1 against 4 2 ∧
    ¬ presents d 1 (ImaginedAffection.signature ideas) against 1 3 4 2 ∧ loss 4 := by
  have link (_ : asks) (k) (key : memory.code 4 k) (_ : memory.active 3 4 k) :
      carries d 1 code 4 k := ⟨7,vetoed.2.2.1,Eq.symm key,.inr rfl⟩
  have clear : ¬ veto d 1 against 4 4 := by
    rintro ⟨_,_,_,bad⟩
    exact (by decide : (4 : Nat) ≠ 2) bad
  have sign (z) (event : d.event 4 1 z) (mark : code z 4) : against z 2 := by
    rcases mark.2 with rfl|rfl
    · have bad : Scene.fatigue = Scene.encounter ∨ Scene.fatigue = Scene.recall :=
        event.2.2.2
      cases bad <;> contradiction
    · exact ⟨rfl,rfl⟩
  obtain ⟨image,stop,absent⟩ := RecallRelief.realized (marks := ImaginedAffection.signature ideas)
    (start := 1) (e := 3) (code := code) ground reg (by decide : 2 < 3) prior
    (fun k => by change code 6 k ↔ 4 = k; simp [code,eq_comm])
    effort.2.1 effort.2.2.1 link clear ⟨4,rfl,sign⟩
  exact ⟨effort.2.2.2,image,stop,absent,HinderingImageTests.persists.2.2.2.2.2.2⟩

end Ethica.Proofs.III.RecallReliefTests
