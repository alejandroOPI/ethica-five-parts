import Ethica.Proofs.KindsOfAffect
import Ethica.Proofs.ResemblingAffectTests
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.III.KindsOfAffectTests

open I II PartII KindsOfAffect PowerVariation HelpfulImage RecalledAffect

section Visitors
open AccidentalAffectTests

/-- Test a class of finite bearers of attributes. Broadening the
question to include the second residue also picks up the recipient.
It leaves the answers for both visitors unchanged. -/
def test (broad : Bool) (_ : Unit) (z : Nat) :=
  z ≠ 0 ∧ ∃ a, frame.has z a ∧ (a % 5 = 1 ∨ broad = true ∧ a % 5 = 0)

def survey (up broad : Bool) : Survey d account (panel up) 0 up Bool Unit Nat where
  source b := if b then 2 else 9
  event b := if b then 4 else 8
  date b := if b then 2 else 5
  test := test broad
  marks := ink
  excludes := excludes
  ground := ground
  reg := reg
  need := need up
  prior := power 0 up
  trial _ := power _ up
  origin b := by
    cases b
    · exact ⟨4,6,1,topic up,rfl,(ResemblingAffectTests.transfer up).2.2.2.2.2.2.2.1⟩
    exact ⟨4,3,1,topic up,rfl,ordinary up⟩

private theorem rootOnly {u : Nat} (part : Involves frame 0 u) : u = 0 := by
  have zero : Substance frame 0 := by
    refine ⟨.inl rfl,?_⟩
    intro y h
    simp [frame,edge] at h
    exact h
  exact involvesSelf frame zero part

private theorem result (broad : Bool) (x : Nat) (finite : x = 1 ∨ x = 2 ∨ x = 9) :
    feature frame (test broad) x () ↔ x = 2 ∨ broad = true ∧ x = 1 := by
  constructor
  · rintro ⟨z,part,ne,a,has,hit⟩
    have eq : z = x := by
      cases part with
      | self => rfl
      | via first rest =>
        have zero : ∀ y, frame.needs x y → y = 0 := by
          rcases finite with rfl|rfl|rfl <;> simp [frame,edge]
        rw [zero _ first] at rest
        exact (ne (rootOnly rest)).elim
    change z = 0 ∨ z = a+1 at has
    cases broad <;> simp at hit ⊢ <;> omega
  rintro (rfl|⟨rfl,rfl⟩)
  · exact ⟨2,.self _,by decide,1,.inr rfl,.inl rfl⟩
  exact ⟨1,.self _,by decide,0,.inr rfl,.inr ⟨rfl,rfl⟩⟩

theorem species (up broad b : Bool) : (survey up broad).nature b () ↔ b = true := by
  change feature frame (test broad) (if b then 2 else 9) () ↔ _
  cases b <;> rw [result _ _ (by decide)] <;> simp

theorem shared (up broad : Bool) : (survey up broad).background () ↔ broad = true := by
  change feature frame (test broad) 1 () ↔ _
  rw [result _ _ (by decide)]
  simp

theorem clean (up broad : Bool) : (survey up broad).clean := by
  apply Survey.inherited
  · rintro b _ ⟨ne,a,has,hit⟩
    change (if b then 4 else 8) = 0 ∨ (if b then 4 else 8) = a+1 at has
    split at has <;> omega
  intro b z dep
  have cases : z = 0 ∨ z = 1 ∨ z = (survey up broad).source b := by
    cases b <;> simp [frame,edge,survey] at dep ⊢ <;> grind
  rcases cases with rfl|rfl|rfl
  · exact .inl (.via (y := 0) (.inl (.inl rfl)) (.self _))
  · exact .inl (.self _)
  exact .inr (.self _)

/-- The two sources give the same gain of 16 or loss of 17.
Even retaining which exercise changed cannot tell them apart. -/
theorem sameChange (up broad b : Bool) :
    (survey up broad).change b = (· = (topic up).effect) := by
  funext z
  apply propext
  constructor
  · intro delta
    cases up <;> exact delta.1.1
  rintro rfl
  cases b
  · exact (similar up).change.2.1
  exact (ordinary up).change.2.1

theorem classify (up broad : Bool) :
    Matching (survey up broad).nature (survey up broad).response ↔ broad = false := by
  rw [III.p56 _ (clean up broad)]
  refine ⟨fun all => ?_,fun narrow => ⟨fun b c _ =>
    (sameChange up broad b).trans (sameChange up broad c).symm,?_⟩⟩
  · have diff : (survey up broad).nature true ≠ (survey up broad).nature false := by
      intro same
      have law := iff_of_eq (congrFun same ())
      simp only [species] at law
      contradiction
    obtain hit|⟨⟨⟩,no,_⟩ := all.2 true false diff
    · exact (hit ((sameChange up broad true).trans (sameChange up broad false).symm)).elim
    cases broad
    · rfl
    exact (no ((shared _ _).mpr rfl)).elim
  intro b c diff
  exact .inr ⟨(),by simp [shared,narrow],fun eq => diff (funext fun ⟨⟩ => eq)⟩

theorem masked (up : Bool) :
    (survey up true).nature = (survey up false).nature ∧
    (survey up true).source true ≠ (survey up true).source false ∧
    (survey up true).response true = (survey up true).response false ∧
    ¬ Matching (survey up true).nature (survey up true).response ∧
    Matching (survey up false).nature (survey up false).response := by
  refine ⟨?_,show (2:Nat) ≠ 9 by decide,
    ((survey up true).agreement (clean _ _) true false).mpr
      ⟨(sameChange _ _ _).trans (sameChange _ _ _).symm,?_⟩,
    mt (classify up true).mp (by decide),(classify up false).mpr rfl⟩
  · funext b k
    cases k
    exact propext ((species _ _ _).trans (species _ _ _).symm)
  exact fun ⟨⟩ absent => (absent ((shared _ _).mpr rfl)).elim

end Visitors

section Means
open StrengthOfDesire StrengthOfDesire.Circuit StrengthOfDesireTests HelpfulImageTests

/-- One versus two conscious calls. Both go to the same operation
when the contributions share a means of preservation. -/
theorem pooled :
    thoughts d account panel 4 3 true ≠ thoughts d account panel 4 2 true ∧
    circuit.wants (means true) 4 3 true = circuit.wants (means true) 4 2 true := by
  have report (n) (le : 2 ≤ n) :=
    desires circuit (means true) (good 4 (by decide)) (good n le) true
  have hit (n) (le : 2 ≤ n) (e) :
      thoughts d account panel 4 n true e ↔ body d account panel n e := by
    rw [parallelChange ground need (power 4) (power n)]
    exact and_iff_left (at4 e)
  constructor
  · intro eq
    have gain := (hit 2 (by decide) 6).mpr ((at2 6).mpr (.inr rfl))
    rw [← eq] at gain
    exact (show (6:Nat) ≠ 5 by decide) ((at3 _).mp ((hit 3 (by decide) _).mp gain))
  funext u
  apply propext
  rw [(report 3 (by decide)).2,(report 2 (by decide)).2]
  constructor
  · rintro ⟨e,_,_,rfl⟩
    exact ⟨5,(hit 2 (by decide) _).mpr ((at2 _).mpr (.inl rfl)),useful _ _,rfl⟩
  rintro ⟨e,_,_,rfl⟩
  exact ⟨5,(hit 3 (by decide) _).mpr ((at3 _).mpr rfl),useful _ _,rfl⟩

end Means

end Ethica.Proofs.III.KindsOfAffectTests
