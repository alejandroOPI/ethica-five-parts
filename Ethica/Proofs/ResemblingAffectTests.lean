import Ethica.Proofs.ResemblingAffect
import Ethica.Proofs.AccidentalAffectTests
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.III.ResemblingAffectTests

open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect ResemblingAffect

section Learned
open AccidentalAffectTests

/-- The common feature of the two impressions supplies the cue.
The observer also sees another feature of the new impression. -/
def reading : Reading Nat Bool Nat where
  notices p j := (j = false ∧ (p = 14 ∨ p = 18)) ∨ (j = true ∧ p = 18)
  encodes x j k := x = k ∧ j = false

private theorem calibratedAt (z : Nat) (token : z = 4 ∨ z = 8) :
    calibrated ideas reading ink 2 z := by
  intro k
  have seen : reading.notices (ideas.idea z) false := by
    rcases token with rfl|rfl
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr rfl⟩
  exact ⟨fun mark => ⟨false,seen,mark.1,rfl⟩,
    fun ⟨_,_,key,_⟩ => ⟨key,.inl ⟨rfl,token⟩⟩⟩

/-- Neither impression is an immediate input into the tested
result. Without training, neither contact changes the power of
thinking on this test. -/
theorem neutral (b : Bool) :
    (∀ req, account.rule (topic b).effect req → ¬ req 4 ∧ ¬ req 8) ∧
    thinking (day 4) account (panel b) = thinking (day 3) account (panel b) ∧
    thinking (day 4) account (panel b) = thinking (day 6) account (panel b) := by
  refine ⟨?_,(ordinary b).unaffected,(similar b).unaffected⟩
  intro req rule
  have notUsed (z) (no : ¬ edge z (topic b).effect) : ¬ req z :=
    fun mem => no (account.produces _ _ rule z mem)
  exact ⟨notUsed 4 (by cases b <;> simp [edge,topic]),notUsed 8
    (by cases b <;> simp [edge,topic])⟩

/-- The transfer is to 9 despite the absence of 2 and 3. Credit
restricted to immediate inputs fails on precisely the same trial. -/
theorem transfer (b : Bool) :
    ¬ frame.holds (d.date 5) 2 ∧ ¬ frame.holds (d.date 5) 3 ∧
    reading.notices (ideas.idea 8) true ∧ ¬ reading.notices (ideas.idea 4) true ∧
    used ideas reading 2 4 false ∧ reading.notices (ideas.idea 8) false ∧
    Image d account ink excludes 1 5 2 ∧
    Incidental d account (panel b) ink excludes 0 4 6 1 5 9 8 (topic b) ∧
    (context d account (panel b) 0 5 (topic b).effect (fun _ => True)).attachment 9 b () ∧
    ¬ (context d account (panel b) 0 5 (topic b).effect
      (fun v => input account (d.date 5) v (topic b).effect)).attachment 9 b () := by
  have seen : reading.notices (ideas.idea 8) false := .inl ⟨rfl,.inr rfl⟩
  have select : ∀ j, used ideas reading 2 4 j → j = false := by
    rintro _ ⟨_,_,_,eq⟩
    exact eq
  obtain ⟨_,was,_,_,_,image,_,result,love,strict⟩ :=
    III.p16 d ground reg (mem 5 (by decide)) ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩
      (link 5 (.inr rfl)) (react 5 b) (learned b) (second b) (touch 1 (.inl rfl))
      (calibratedAt _ (.inl rfl)) (calibratedAt _ (.inr rfl)) select seen (clear _ _)
      (connection (.inr ⟨rfl,rfl⟩)) (show 5 ≠ 1 by decide)
  exact ⟨by change ¬ cue 5; simp [cue],by change 5 ≠ 1; decide,.inr ⟨rfl,rfl⟩,
    by simp [reading,ideas],was,seen,image,result,love,strict⟩

/-- The two panels follow a gain of thought 16 and a loss of
thought 17 respectively. No comparison of their weights is made. -/
theorem loveAndHate :
    (context d account (panel true) 0 5 6 (fun _ => True)).love 9 () ∧
    (context d account (panel false) 0 5 7 (fun _ => True)).hate 9 () :=
  ⟨(transfer true).2.2.2.2.2.2.2.2.1,(transfer false).2.2.2.2.2.2.2.2.1⟩

theorem ordinaryAttachment (b : Bool) :
    (context d account (panel b) 0 2 (topic b).effect (fun _ => True)).attachment 2 b () ∧
    ¬ (context d account (panel b) 0 2 (topic b).effect
      (fun v => input account (d.date 2) v (topic b).effect)).attachment 2 b () :=
  incidentalAttachment d ground reg (first b).off (ordinary b)

end Learned

section Compound
open ImageTrials DispositionTests ImageTests

def compound : Reading Nat Bool Bool where
  notices p g := g = false ∨ p = 26
  encodes _ g k := g = k

def marks (_ z : Nat) (k : Bool) := compound.notices (ideas.idea z) k

def both : Archive Nat Bool where
  met t x := t = 0 ∧ x = 4
  code _ _ := True
  nonempty _ := ⟨false,trivial⟩
  impacts _ _ := 1
  depth _ := 1
  erased _ _ _ := False

private theorem store : Memory d account both marks 0 1 := by
  refine ⟨by decide,?_,?_,fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id⟩
  · rintro _ ⟨_,rfl⟩
    exact ⟨6,hit 4 (.inl rfl)⟩
  · intro _ _ e ev k
    have eq : e = 6 := (eventIff 0 e).mp ev.1
    subst e
    exact iff_of_true (.inr rfl) trivial

private theorem current : contact d.event account d.date 1 3 5 9 := by
  have p := (profileIff (setting 1) 3 9).mpr ⟨rfl,rfl⟩
  have all := joint _ _ _ p
  obtain ⟨ev,_,req,law,mem,_,acts⟩ := p
  obtain ⟨_,_,five,_⟩ := all req law
  exact ⟨ev,by decide,req,law,mem,five,acts⟩

/-- With the same two contacts, a stripe suffices for recognition
if that is all one tracks. A second distinguishing mark can block
recognition even with an intact archive and no competing image. -/
theorem incomplete :
    Memory d account both marks 0 1 ∧
    used ideas compound 4 6 false ∧ compound.notices (ideas.idea 9) false ∧
    Image d account marks quiet 1 1 5 ∧ ¬ veto d 3 quiet 1 4 ∧
    presents d 3 stripe quiet 0 6 1 4 ∧
    ¬ (∀ k, both.code 4 k → marks 4 9 k) ∧ ¬ Image d account marks quiet 0 1 4 := by
  have cal (z) : calibrated ideas compound marks 4 z := by
    intro k
    refine ⟨fun on => ⟨k,on,rfl⟩,?_⟩
    rintro ⟨g,on,eq⟩
    exact (show g = k from eq) ▸ on
  have absent : ¬ compound.notices (ideas.idea 9) true := by simp [compound,ideas]
  have first := hit 4 (.inl rfl)
  have iff := copyIff d store ⟨rfl,rfl⟩ first (cal 6) (cal 9)
    (fun _ _ _ left right => Eq.trans left (Eq.symm right))
  refine ⟨store,⟨.inl rfl,false,rfl⟩,.inl rfl,
    ⟨9,current,(II.p17 d ground reg current (.inr rfl) ⟨false,.inl rfl⟩
      (Nat.le_refl _) (clear 1 5)).mpr (fun _ key => ⟨9,current.1,key⟩)⟩,
    clear _ _,(changedToken 1 (by decide)).1,
    fun copy => absent (iff.mp copy true ⟨.inr rfl,true,rfl⟩),?_⟩
  rintro ⟨u,ev,image⟩
  have eq : u = 6 := (eventIff 0 u).mp ev.1
  subst u
  have covered := (II.p17 d ground reg first (.inr rfl) (marks := marks 4)
    ⟨false,.inl rfl⟩ (by decide) (clear 1 4)).mp image
  obtain ⟨z,now,mark⟩ := covered true (.inr rfl)
  have eq : z = 9 := (eventIff 1 z).mp now
  subst z
  exact absent mark

end Compound
end Ethica.Proofs.III.ResemblingAffectTests
