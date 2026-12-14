import Ethica.Proofs.HinderingImage
import Ethica.Proofs.HelpfulImageTests

namespace Ethica.Proofs.III.HinderingImageTests

open I II Imagery ImaginedAffection PowerVariation HelpfulImage HelpfulImageTests HinderingImage

/-- Hold the question fixed across successful recall (2), idle
recall (3) and fatigue (4). The only tested result is effect 6. -/
def question (a : Nat) := a = 6

theorem test : requiresBody account o.subject question :=
  fun _ eq => need _ (.inr eq)

theorem tested (n : Nat) : TrialsOfPower (day n) account question :=
  ⟨(power n).reg,fun _ hit => (power n).observed _ ⟨.inr hit.1,hit.2⟩,
    fun s _ check => (power n).remove s _ (.inr check)⟩

theorem baseline : bodily (day 2) account question 6 :=
  ⟨rfl,(),member test rfl (show live (true,.recall) 6 from ⟨rfl,.inr rfl⟩)⟩

/-- On the successful recall, 4 contributes to 6. Later the body
can still produce 4, while its contribution to 6 no longer fits. -/
def resource : Resource account o.subject 6 where
  load z := if z = 4 then 1 else 0
  cost y := if y = 3 ∨ y = 4 then 1 else 0
  limit w := if w.2 = .recall ∨ w.2 = .encounter then 2 else 1
  joint := by
    intro w z y _ works
    change acts w y 6 at works
    by_cases paid : y = 3 ∨ y = 4
    · have ample : w.2 = .recall ∨ w.2 = .encounter := by
        rcases paid with rfl|rfl
        · exact .inr works.1
        · exact .inl (by simpa [acts] using works.2)
      rw [ite_eq_left ample,ite_eq_left paid]
      split <;> decide
    · rw [ite_eq_right paid]
      split <;> split <;> decide

theorem tight (n) (late : 3 ≤ n) : competes d resource n 2 := by
  have low : resource.limit (d.date n) = 1 := by
    match n with
    | 0 | 1 | 2 => omega
    | 3 | _+4 => rfl
  intro z ev nature req rule
  rw [carrierOnly n (by omega) z ev nature]
  change Rule 6 req at rule
  cases rule with
  | general _ _ _ bad => exact (bad rfl).elim
  | old => exact ⟨3,.inr rfl,by rw [low]; decide⟩
  | fresh => exact ⟨4,.inr rfl,by rw [low]; decide⟩

theorem matched (n) : control (day n) (day 2) account question 4 := by
  rintro _ _ (rfl : _ = 6) _
  refine ⟨(),?_,?_⟩
  · intro z ne works
    change acts (true,.recall) z 6 at works
    change acts (true,stage n) z 6
    have one : z = 1 := by
      simp [acts] at works
      grind [live]
    exact one.symm ▸ (show acts (true,stage n) 1 6 from ⟨rfl,.inl rfl⟩)
  · intro z ne works
    change z ≠ 14 at ne
    change acts (true,.recall) z 16 at works
    change acts (true,stage n) z 16
    have own : z = 11 := by
      simp [acts] at works
      grind [live]
    exact own.symm ▸ (show acts (true,stage n) 11 16 from ⟨rfl,.inl rfl⟩)

/-- The new affection 7 can only occur in the absence of 2. -/
def against (z x : Nat) := z = 7 ∧ x = 2

theorem vetoed :
    (∀ z x, against z x → ∀ w, frame.holds w z → ¬ frame.holds w x) ∧
    ¬ d.event 3 1 7 ∧ d.event 4 1 7 ∧ (d.during 4).sees (ideas.idea 7) ∧
    veto d 1 against 4 2 := by
  have hit7 : d.event 4 1 7 := ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩
  refine ⟨?_,fun hit => (by decide : Scene.idle ≠ Scene.fatigue) hit.2.2,
    hit7,d.represented ground reg _ _ hit7,7,hit7,rfl,rfl⟩
  rintro _ _ ⟨rfl,rfl⟩ w yes no
  exact (by decide : Scene.fatigue ≠ Scene.encounter)
    ((show w.2 = .fatigue from yes).symm.trans no)

theorem appears :
    presents d 1 (signature ideas) against 1 3 3 2 := by
  obtain ⟨le,ev,seen,on,inc,order,marked,all,_⟩ := image 3 (by decide)
  refine ⟨le,ev,seen,on,inc,order,marked,all,?_⟩
  rintro ⟨_,hit,_,rfl,_⟩
  exact vetoed.2.1 hit

open Classical in
private noncomputable def stock (n : Nat) (k : Test Nat Nat) : Nat :=
  if carries d 1 (signature ideas) n k then 1 else 0

private noncomputable def b : Balance d 1 (signature ideas) where
  count := stock
  incoming n := stock (n+1)
  outgoing := stock
  book n k := Nat.add_comm _ _
  visible n k := by unfold stock; split <;> simp_all

private theorem keep (k) (mark : signature ideas 3 k) :
    b.outgoing 3 k < b.count 3 k + b.incoming 3 k := by
  obtain ⟨z,ev,_,yes⟩ := (image 4 (by decide)).2.2.2.2.2.2.2.1 k mark
  exact Nat.lt_add_of_pos_right ((b.visible 4 k).mp ⟨z,ev,yes⟩)

abbrev loss (n : Nat) := Constraint d (day 2) account question n 2 6 4

/-- The external body has already gone at successful recall.
The comparison isolates 4 and its idea 14. Excluding 2 leaves
the original marks covered and both powers constrained. -/
theorem persists :
    ¬ frame.holds (d.date 2) 2 ∧
    presents d 1 (signature ideas) against 1 3 3 2 ∧ loss 3 ∧
    veto d 1 against 4 2 ∧ ¬ presents d 1 (signature ideas) against 1 3 4 2 ∧
    covered d 1 (signature ideas) 3 4 ∧ loss 4 := by
  have stop := vetoed.2.2.2.2
  exact ⟨by change Scene.recall ≠ Scene.encounter; decide,appears,
    constraint d ground reg appears (small _) (analysis _) test (tested 2) (tested 3)
      baseline (matched 3) (tight 3 (by decide)),stop,
    afterVeto d ground reg hit appears b keep stop (small _) (analysis _) test (tested 2)
      (tested 4) baseline (matched 4) (tight 4 (by decide))⟩

/-- A strict decrease in the tested repertoire on both dates.
The same effect and thought remain unavailable after the veto. -/
theorem noRecovery (n : Nat) (whenLost : n = 3 ∨ n = 4) :
    moreWays (bodily (day n) account question) (bodily (day 2) account question) ∧
    moreWays (thinking (day n) account question) (thinking (day 2) account question) ∧
    ¬ bodily (day n) account question 6 ∧ ¬ thinking (day n) account question 16 := by
  have blocked : loss n := by
    rcases whenLost with rfl|rfl
    · exact persists.2.2.1
    · exact persists.2.2.2.2.2.2
  have none (a) (present : bodily (day n) account question a) : False := by
    have eq : a = 6 := present.1
    exact blocked.2.1.2 (eq ▸ present)
  have nil : Capacity (bodily (day n) account question) 0 := by
    refine ⟨⟨Fin.elim0,fun j => Fin.elim0 j,fun {j} => Fin.elim0 j⟩,?_⟩
    rintro k ⟨family,yes,_⟩
    exact Nat.le_of_not_gt (fun pos => none _ (yes ⟨0,pos⟩))
  obtain ⟨physical,mental⟩ := decrease d ground test (tested 2) (tested n) blocked nil
    (fun a yes => (none a yes).elim)
  exact ⟨physical,mental,blocked.2.1.2,blocked.2.2.1.2⟩

/-- Both partners have a route. Presence of 4 alone leaves
unsettled whether it exercises its part in that route. -/
theorem exerciseIff (n : Nat) :
    let active := account.exerts (d.date n) 3 6 ∨ account.exerts (d.date n) 4 6
    (bodily (day n) account panel 6 ↔ active) ∧
    (thinking (day n) account panel 16 ↔ active) := by
  have required (req) (law : account.rule 6 req) : ∃ z, pair 3 4 z ∧ req z := by
    change Rule 6 req at law
    cases law with
    | general _ _ _ bad => exact (bad rfl).elim
    | old => exact ⟨3,.inl rfl,.inr rfl⟩
    | fresh => exact ⟨4,.inr rfl,.inr rfl⟩
  have body : account.exerts (d.date n) 1 6 := ⟨rfl,.inl rfl⟩
  obtain ⟨left,right⟩ := releaseIff d ground need (power n) (.inr rfl) (pair 3 4)
    required (by
      rintro _ (rfl|rfl)
      · exact ⟨_,Rule.old,.inr rfl,fun y part ne => (part.resolve_right ne).symm ▸ body⟩
      · exact ⟨_,Rule.fresh,.inr rfl,fun y part ne => (part.resolve_right ne).symm ▸ body⟩)
  intro active
  have which : (∃ z, pair 3 4 z ∧ account.exerts (d.date n) z 6) ↔ active := by
    constructor
    · rintro ⟨_,rfl|rfl,works⟩
      · exact .inl works
      · exact .inr works
    · rintro (works|works)
      · exact ⟨3,.inl rfl,works⟩
      · exact ⟨4,.inr rfl,works⟩
  exact ⟨left.trans which,right.trans which⟩

/-- On the wider panel of III.12, the veto coincides with a
further loss. The example does not attribute that loss to the veto. -/
theorem furtherLoss :
    presents d 1 (signature ideas) against 1 3 3 2 ∧
    veto d 1 against 4 2 ∧ ¬ presents d 1 (signature ideas) against 1 3 4 2 ∧
    covered d 1 (signature ideas) 3 4 ∧
    moreWays (bodily (day 4) account panel) (bodily (day 3) account panel) ∧
    moreWays (thinking (day 4) account panel) (thinking (day 3) account panel) := by
  obtain ⟨_,yes,_,stop,no,all,_⟩ := persists
  obtain ⟨_,_,body,_,mind⟩ := variety
  exact ⟨yes,stop,no,all,sameBody ▸ body,sameMind ▸ mind⟩

end Ethica.Proofs.III.HinderingImageTests
