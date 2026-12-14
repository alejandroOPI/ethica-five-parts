import Ethica.Proofs.UntilExcluded
import Ethica.Proofs.HinderingImageTests
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.III.UntilExcludedTests

open I II Imagery ImaginedAffection PowerVariation HelpfulImage HinderingImage UntilExcluded

section Marks
open ImageTrials ImageTests DispositionTests

/-- The initial token 6 disappears. A continually replaced
carrier keeps its stripe available at every later date. -/
theorem exchanged (m : Nat) :
    (∀ j, j ≤ m → presents d 3 stripe quiet 0 6 j 4) ∧
    (∀ j, 0 < j → ¬ d.event j 3 6) := by
  have initial : presents d 3 stripe quiet 0 6 0 4 :=
    (II.p17 d ground reg (hit 4 (.inl rfl)) (.inr rfl) ⟨(),.inl rfl⟩ (Nat.le_refl _)
      (clear 0 4)).mpr (fun _ key => ⟨6,(eventIff 0 6).mpr rfl,key⟩)
  have kept : keep d 3 stripe quiet 0 6 0 m 4 exchange := fun _ _ _ _ _ _ => by
    change 1 < 1 + 1
    decide
  have all := (persistsIff d ground reg (hit 4 (.inl rfl)) exchange initial kept
    (Nat.zero_le m)).mpr (fun j _ _ => clear j 4)
  exact ⟨fun j endAt => all j (Nat.zero_le _) endAt,fun j later => (changedToken j later).2.1⟩

/-- With the very same observer, requiring the original token
itself breaks retention for every faithful count of the marks. -/
theorem exhausted (b : Balance d 3 Eq) :
    presents d 3 Eq quiet 0 6 0 4 ∧ (∀ j, ¬ veto d 3 quiet j 4) ∧
    ¬ presents d 3 Eq quiet 0 6 1 4 ∧ ¬ keep d 3 Eq quiet 0 6 0 1 4 b := by
  obtain ⟨now,free,later⟩ := fading
  have off := later 1 (by decide)
  refine ⟨now,free,off,fun keep => off ?_⟩
  exact (persistsIff d ground reg (hit 4 (.inl rfl)) b now keep (by decide)).mpr
    (fun j _ _ => free j) 1 (by decide) (Nat.le_refl _)

end Marks

open HelpfulImageTests HinderingImageTests

/- Track one representative per nonempty class, releasing
yesterday's representative as today's enters. -/
open Classical in
private noncomputable def count (series : Trials o Nat) (n : Nat) (k : Test Nat Nat) : Nat :=
  if carries series 1 (signature ideas) n k then 1 else 0

noncomputable def ledger (series : Trials o Nat) : Balance series 1 (signature ideas) where
  count := count series
  incoming n := count series (n+1)
  outgoing := count series
  book n k := Nat.add_comm _ _
  visible n k := by unfold count; split <;> simp_all

private theorem retained (m : Nat) (oppose : Nat → Nat → Prop) :
    keep d 1 (signature ideas) oppose 1 3 3 m 2 (ledger d) := by
  intro j start _ _ k key
  obtain ⟨z,ev,_,yes⟩ := (image (j+1) (by omega)).2.2.2.2.2.2.2.1 k key
  exact Nat.lt_add_of_pos_right (((ledger d).visible _ _).mp ⟨z,ev,yes⟩)

theorem scarce (m) : limited d resource 3 m 2 := by
  refine ⟨1,1,1,by decide,?_,?_,?_⟩
  · intro j later _
    match j with
    | 0 | 1 | 2 => omega
    | 3 | _+4 => exact Nat.le_refl _
  · intro j later _ z ev dep
    rw [carrierOnly j (by omega) z ev dep]
    exact Nat.le_refl _
  · intro req rule
    change Rule 6 req at rule
    cases rule with
    | general _ _ _ bad => exact (bad rfl).elim
    | old => exact ⟨3,.inr rfl,Nat.le_refl _⟩
    | fresh => exact ⟨4,.inr rfl,Nat.le_refl _⟩

/-- In the absence of an exclusion, every finite interval from
idle recall onward retains the image and lacks both powers. -/
theorem throughout (m c) (early : 3 ≤ c) (late : c ≤ m) :
    presents d 1 (signature ideas) excludes 1 3 c 2 ∧ loss c ∧
    ¬ bodily (day c) account question 6 ∧ ¬ thinking (day c) account question 16 := by
  obtain ⟨current,gap⟩ := blocked d ground reg hit (ledger d) (image 3 (by decide))
    (retained m excludes) early late (by rintro _ _ _ ⟨_,_,bad⟩; exact bad)
    (small c) (analysis c) test (tested 2) (tested c) baseline (matched c) (scarce m)
  exact ⟨current,gap,gap.2.1.2,gap.2.2.1.2⟩

/-- Under the genuine exclusion the first interruption is at four
even when testing a much longer interval. The veto leaves both
powers unavailable on that day. -/
theorem first (m : Nat) (late : 4 ≤ m) :
    (∃ j z, 3 ≤ j ∧ j < m ∧ j+1 = 4 ∧ z = 7 ∧ d.event (j+1) 1 z ∧
      (d.during (j+1)).sees (ideas.idea z) ∧ against z 2) ∧ loss 4 := by
  refine ⟨?_,HinderingImageTests.persists.2.2.2.2.2.2⟩
  rcases interval d ground reg hit (ledger d) appears (retained m against) (by omega) with
    all|⟨j,z,start,last,prior,ev,see,stop⟩
  · exact (HinderingImageTests.persists.2.2.2.2.1 (all 4 (by decide) late)).elim
  have bound : j < 4 := Nat.lt_of_not_ge fun le =>
    HinderingImageTests.persists.2.2.2.2.1 (prior 4 (by decide) le)
  exact ⟨j,z,start,last,by omega,stop.1,ev,see,stop⟩

namespace Return

/-- Reorder the trials of III.12. The first fatigue reading
registers the carrier. The second also registers 7. The delay is
in the bodily event record, not a change in the dates of 7. -/
def series : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 | 4 => 4
  | _ => 0

def run : Trials o Nat where
  date n := d.date (series n)
  actual n := d.actual (series n)
  fidelity n := d.fidelity (series n)
  event n := if n = 3 then fun b z => d.event (series n) b z ∧ z ≠ 7
    else d.event (series n)

private theorem recorded {n z b} (ev : run.event n b z) : d.event (series n) b z := by
  simp only [run] at ev
  split at ev
  · exact ev.1
  · exact ev

private theorem registered : run.Registered account 1 := by
  refine ⟨?_,⟨0,3,hit.1,d.represented ground reg 1 3 hit.1⟩,fun no => (no rfl).elim⟩
  intro n
  exact ⟨fun _ _ mem event => (laws _).dated _ _ mem (recorded event),
    fun _ _ mem event => (laws _).active _ _ mem (recorded event),
    fun _ _ mem event => (laws _).stable _ _ mem (recorded event)⟩

private theorem oldHit : BodilyDispositions.contact run.event account run.date 0 1 2 3 := hit

private theorem finiteStock (n) : bounded run 1 n := by
  obtain ⟨stock,all⟩ := HelpfulImageTests.finiteStock (series n)
  exact ⟨stock,fun z ev => all z (recorded ev)⟩

private theorem finite (n) : DetectsOmissions run 1 n :=
  detectsOfBounded run (Witness.labelTests rfl) (finiteStock n)

private theorem link (n) : FiniteAnalysis frame (run.event n 1) :=
  narrowAnalysis (analysis (series n)) (fun _ ev => recorded ev)

private theorem trigger (n) (whenAt : n = 1 ∨ n = 3) :
    presents run 1 (signature ideas) against 0 3 n 2 := by
  have clear : ¬ veto run 1 against n 2 := by
    rintro ⟨z,ev,rfl,_⟩
    rcases whenAt with rfl|rfl
    · exact vetoed.2.1 ev
    · exact (show d.event 4 1 7 ∧ (7 : Nat) ≠ 7 from ev).2 rfl
  have carried : run.event n 1 4 := by
    rcases whenAt with rfl|rfl
    · exact ⟨rfl,.inr (.inl rfl),.inr (.inl rfl)⟩
    · exact ⟨⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩,by decide⟩
  apply (presentationIff run ground registered oldHit (Nat.zero_le _) clear (finite _)).mpr
  intro u dep
  refine ⟨4,carried,?_⟩
  simp only [IdeaOrder,ideas.faithful] at dep ⊢
  simpa [frame,edge] using dep

private theorem renewed (n) (whenAt : n = 1 ∨ n = 3) (k) (key : signature ideas 3 k) :
    (ledger run).outgoing n k < (ledger run).count n k + (ledger run).incoming n k := by
  have carries4 : run.event (n+1) 1 4 := by
    rcases whenAt with rfl|rfl
    · exact ⟨rfl,.inr (.inl rfl),.inl rfl⟩
    · exact ⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  obtain ⟨u,dep,seen⟩ := key
  refine Nat.lt_add_of_pos_right (((ledger run).visible (n+1) k).mp ⟨4,carries4,u,?_,seen⟩)
  simp only [IdeaOrder,ideas.faithful] at dep ⊢
  simpa [frame,edge] using dep

/-- Power can return with no exclusion at all if the available
resource increases. Carrier 4 and the image of 2 persist. -/
theorem ample :
    presents run 1 (signature ideas) against 0 3 1 2 ∧
    keep run 1 (signature ideas) against 0 3 1 2 2 (ledger run) ∧
    Constraint run (day 2) account question 1 2 6 4 ∧
    presents run 1 (signature ideas) against 0 3 2 2 ∧
    bodily (atTime run 2) account question 6 ∧ thinking (atTime run 2) account question 16 ∧
    (∀ j, 1 < j → j ≤ 2 → ¬ veto run 1 against j 2) ∧
    resource.limit (run.date 1) < resource.limit (run.date 2) ∧
    ¬ limited run resource 1 2 2 := by
  have retained : keep run 1 (signature ideas) against 0 3 1 2 2 (ledger run) := by
    intro j left right _
    exact renewed j (.inl (by omega))
  have free : ∀ j, 1 < j → j ≤ 2 → ¬ veto run 1 against j 2 := by
    rintro j left right ⟨_,ev,rfl,_⟩
    have eq : j = 2 := by omega
    subst j
    exact (by decide : Scene.recall ≠ Scene.fatigue) (recorded ev).2.2
  have start := trigger 1 (.inl rfl)
  have next := (persistsIff run ground registered oldHit (ledger run) start retained
    (by decide)).mpr free 2 (by decide) (by decide)
  have physical : bodily (atTime run 2) account question 6 := baseline
  have mental := (correspondence ground test (tested 2) 16).mpr ⟨6,baseline,rfl⟩
  refine ⟨start,retained,constraint run ground registered start (finite _) (link _) test
    (tested 2) (tested 3) baseline (matched 3) (tight 3 (by decide)),next,physical,
    mental,free,by decide,?_⟩
  intro bound
  obtain ⟨j,_,early,late,ev,_,stop⟩ := recovery run ground registered oldHit (ledger run)
    start retained (by decide) (finite _) (link _) test (tested 2) (tested 2) baseline
    (matched 2) (fun _ => competition run bound (by decide) (Nat.le_refl 2)) (.inl physical)
  exact free j early late ⟨_,ev,stop⟩

/-- Response 5 needs only the body. It can coexist with the
carrier 4 during ordinary recall but not on the smaller budget. -/
def reserve : Resource account o.subject 5 where
  load z := if z = 4 then 1 else 0
  cost _ := 1
  limit w := if w.2 = .fatigue ∨ w.2 = .base then 1 else 2
  joint := by
    intro w z y active works
    by_cases eq : z = 4
    · subst z
      have here : pattern w.2 := active.2
      have awake : w.2 ≠ .fatigue := works.2.2
      have notBase : w.2 ≠ .base := by
        intro eq
        rw [eq] at here
        simp [pattern] at here
      simp [awake,notBase]
    · rw [ite_eq_right eq]
      split <;> decide

private theorem budget : limited run reserve 3 5 2 := by
  refine ⟨1,1,1,by decide,?_,?_,?_⟩
  · intro j first last
    have cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with rfl|rfl|rfl <;> exact Nat.le_refl _
  · intro j first last z ev dep
    have cases : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases cases with rfl|rfl|rfl
    · rw [carrierOnly 4 (by decide) z (recorded ev) dep]
      exact Nat.le_refl _
    · rw [carrierOnly 4 (by decide) z (recorded ev) dep]
      exact Nat.le_refl _
    · have req : edge 2 z := dep.1
      have eq : z = 3 ∨ z = 4 := by unfold edge at req; omega
      have here : live (true,.base) z := (recorded ev).2.2
      rcases eq with rfl|rfl <;> simp [live,pattern] at here
  · exact fun req law => ⟨1,need 5 (.inl rfl) req law,Nat.le_refl _⟩

private theorem comparison (n : Nat) : control (atTime run n) (day 0) account panel 1 := by
  rintro _ _ (rfl|rfl) yes
  · refine ⟨(),?_,?_⟩
    · intro z ne act
      exact (ne act.2.1).elim
    · intro z ne act
      exact (ne act.2.1).elim
  · have bad : live (true,.base) 6 := yes
    simp [live] at bad

private theorem fatigued : TrialsOfPower (atTime run 3) account panel := by
  have ev : run.event 3 1 4 := ⟨⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩,by decide⟩
  refine ⟨⟨fun _ => registered.laws 3,⟨(),4,ev,run.represented ground registered _ _ ev⟩,
    fun no => (no rfl).elim⟩,?_,(power 4).remove⟩
  rintro _ ⟨rfl|rfl,_,active⟩
  · have here : live (true,.fatigue) 5 := occurs active
    simp [live] at here
  · have here : live (true,.fatigue) 6 := occurs active
    simp [live] at here

/-- A genuine recovery under continuing scarcity. While the
image lasts even the plain response is lost. The veto leaves
its marks intact at 4. Only at 5 can the load disappear and the
response and its thought return. No causal efficacy of the veto
is inferred from this temporal order. -/
theorem relief :
    presents run 1 (signature ideas) against 0 3 3 2 ∧
    limited run reserve 3 5 2 ∧ keep run 1 (signature ideas) against 0 3 3 5 2 (ledger run) ∧
    Constraint run (day 0) account panel 3 2 5 1 ∧
    covered run 1 (signature ideas) 3 4 ∧
    (¬ bodily (atTime run 4) account panel 5) ∧ (¬ thinking (atTime run 4) account panel 15) ∧
    (¬ run.event 5 1 4) ∧
    bodily (atTime run 5) account panel 5 ∧ thinking (atTime run 5) account panel 15 ∧
    ∃ j z, 3 < j ∧ j < 5 ∧ j = 4 ∧ z = 7 ∧ run.event j 1 z ∧
      (run.during j).sees (ideas.idea z) ∧ against z 2 := by
  have initial := trigger 3 (.inr rfl)
  have retained : keep run 1 (signature ideas) against 0 3 3 5 2 (ledger run) := by
    intro j left right image
    have eq : j = 3 ∨ j = 4 := by omega
    rcases eq with rfl|rfl
    · exact renewed 3 (.inr rfl)
    · exact (defeated run ground registered (now := 4) (show veto run 1 against 4 2 from vetoed.2.2.2.2) image).elim
  have ready := (actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩
  have thought := (correspondence ground need (power 0) 15).mpr ⟨5,ready,rfl⟩
  have cost := (blocked run ground registered oldHit (ledger run) initial retained
    (Nat.le_refl _) (by decide) (by intro j a b; omega) (finite _) (link _)
    need (power 0) fatigued ready (comparison 3) budget).2
  have pressure := pricedOfTests run (Witness.labelTests rfl) (finiteStock 5)
    initial.2.2.2.2.2.1 (competition run budget (by decide) (Nat.le_refl 5))
  obtain ⟨j,z,early,late,ev,seen,stop⟩ := markRecovery run ground registered oldHit (ledger run)
    initial retained (by decide) pressure (.inr (occurs thought.2.choose_spec))
  refine ⟨initial,budget,retained,cost,HinderingImageTests.persists.2.2.2.2.2.1,
    ?_,?_,?_,ready,thought,j,z,early,late,by omega,stop.1,ev,seen,stop⟩
  · rintro ⟨_,_,active⟩
    exact (show live (true,.fatigue) 5 from occurs active).2 rfl
  · rintro ⟨_,_,active⟩
    exact (show live (true,.fatigue) 15 from occurs active).2 rfl
  · intro ev
    have no : pattern .base := (recorded ev).2.2
    simp [pattern] at no

end Return
end Ethica.Proofs.III.UntilExcludedTests
