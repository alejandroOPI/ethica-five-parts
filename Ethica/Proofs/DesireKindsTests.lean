import Ethica.Proofs.DesireKinds
import Ethica.Proofs.AwarenessTests
import Ethica.Proofs.VariationTests

namespace Ethica.Proofs.III.DesireTests

open PartIII Desire StrivingTests VariationTests V

/-- In this interpretation the quantity of joy determines which
partner the subject faces. Both subjects receive the very same
distinctions. One acknowledges the partner, the other ignores it. -/
def invite (a : Unit → Affect) := some (a ()).joy

theorem twoSubjects :
    Matching effects.nature (effects.feeling .joy 1) ∧
    Matching effects.nature (effects.appetite .joy 1) ∧
    Matching effects.nature
      (fun z => Desire.directed play 1 (invite (effects.feeling .joy 1 z))) ∧
    ¬ Matching effects.nature
      (fun z => Desire.directed (style true) 1 (invite (effects.feeling .joy 1 z))) := by
  have fit := (fixedAndVariable .joy).2.1
  refine ⟨fit,(effects.kinds .joy 1).2, (objects play 1 laws fit invite).mpr ⟨?_,?_⟩,?_⟩
  · intro i j eq
    change some (1+i) = some (1+j) at eq
    rw [Nat.add_left_cancel (Option.some.inj eq)]
  · exact fun i j diff eq => diff (congrArg Prod.snd eq)
  · intro full
    have eq := (full 0 1).mp ((same _ _ laws _ _ _ _).mpr rfl)
    exact Nat.zero_ne_one (congrFun eq ())

/-- The effort is conscious on both interpretations. Even though the
same evidence leaves the partner unknown, a subject who ignores that
partner can identify the particular act. -/
theorem partnerHidden :
    ¬ (∀ t, reflected experience.here = reflected t → partner experience.here = partner t) ∧
    ∀ ignore : Bool,
      Recognizes (style ignore) experience state reflected observer.mind ∧
      ((∃ a, II.KnowsFrom reflected experience.here
        (fun t => Desire.directed (style ignore) observer.mind (partner t) a)) ↔ ignore = true) := by
  refine ⟨fun all => (by cases all (true,true) rfl),?_⟩
  intro ignore
  obtain ⟨aware,_,criterion⟩ := conscious (style ignore) experience state laws alive
    corresponds localEvidence canRemove ⟨2,rfl⟩ confused rfl partner
  refine ⟨aware,criterion.trans ?_⟩
  cases ignore
  · exact ⟨fun all => (by cases all (true,true) rfl),fun eq => (by cases eq)⟩
  · exact ⟨fun _ => rfl,fun _ _ _ => rfl⟩

/-- Any single encounter with a partner distinguishes the two styles.
Even arbitrarily many solitary responses cannot do so. -/
theorem stylesIff (available : Option Nat → Prop) :
    Matching (fun i => disposition (style i) 1)
      (fun i => sampled (style i) 1 available) ↔ ∃ y, available (some y) := by
  constructor
  · intro all
    apply Classical.byContradiction
    intro alone
    have eq : sampled (style true) 1 available = sampled (style false) 1 available := by
      funext c
      rcases c with ⟨_|y,ok⟩
      · exact (same _ _ laws _ _ none none).mpr rfl
      · exact (alone ⟨y,ok⟩).elim
    cases congrFun ((all true false).mp eq) (some 2)
  · rintro ⟨y,ok⟩ i j
    constructor
    · intro agree
      have eq := (same (style i) 1 laws (style j) 1 (some y) (some y)).mp
        (congrFun agree ⟨some y,ok⟩)
      cases i <;> cases j <;> first | rfl | cases eq
    · intro eq
      funext c
      exact (same _ _ laws _ _ c.val c.val).mpr (congrFun eq _)

/-- Allow every admissible interpretation instead of only the
two styles. Even seeing every joint act now leaves a gap. -/
theorem missingSolitary :
    Matching (fun i => disposition (style i) 1)
      (fun i => sampled (style i) 1 (· ≠ none)) ∧
    ¬ Matching (fun d : Dynamics living I.Witness.order Nat => disposition d 1)
      (fun d => sampled d 1 (· ≠ none)) := by
  have varied : disposition play 1 none ≠ disposition play 1 (some 2) := by
    intro eq
    cases eq
  exact ⟨(stylesIff _).mpr ⟨2,by decide⟩,fun all =>
    ((coverage play 1 laws _ ⟨_,_,varied⟩).mp all none) rfl⟩

/-- One person always acts alone. For each of n partners, one
further interpretation acknowledges precisely that partner.
Omitting even one meeting makes its specialist indistinguishable
from the solitary case. -/
def specialist (target : Option Nat) :=
  redirect play (fun c => if c = target then c else none)

theorem sharp (n : Nat) :
    let group := none :: (List.range n).map some
    let resolves := fun tests : List (Option Nat) =>
      ∀ i ∈ group, ∀ j ∈ group,
        sampled (specialist i) 1 (· ∈ tests) = sampled (specialist j) 1 (· ∈ tests) ↔
        disposition (specialist i) 1 = disposition (specialist j) 1
    (∃ tests, resolves tests ∧ tests.length = n) ∧
      ∀ tests, resolves tests → n ≤ tests.length := by
  intro group resolves
  have bound (tests : List (Option Nat)) (sep : resolves tests) : n ≤ tests.length := by
    have required (k : Nat) (mem : k ∈ List.range n) : some k ∈ tests := by
      apply Classical.byContradiction
      intro missing
      have agree : sampled (specialist none) 1 (· ∈ tests) =
          sampled (specialist (some k)) 1 (· ∈ tests) := by
        funext c
        apply (same _ _ laws _ _ c.val c.val).mpr
        have diff : c.val ≠ some k := fun eq => missing (eq ▸ c.property)
        rcases c with ⟨_|y,ok⟩
        · rfl
        · change some y ≠ some k at diff
          simp [disposition,specialist,redirect,diff]
      have eq := (sep none (by simp [group]) (some k)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k,mem,rfl⟩))).mp agree
      have impossible := congrArg Prod.snd (congrFun eq (some k))
      simp [disposition,specialist,redirect,play] at impossible
    have distinct : ((List.range n).map some).Nodup :=
      List.Pairwise.map _ (fun _ _ ne eq => ne (Option.some.inj eq)) List.nodup_range
    have size := distinct.length_le_of_subset (l₂ := tests) (by
      intro k mem
      obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
      exact required i hit)
    simpa using size
  obtain ⟨tests,short,yes⟩ := finiteTests laws specialist (fun _ => 1) group (by simp [group])
  have le : tests.length ≤ n := by simpa [group,Nat.lt_succ_iff] using short
  exact ⟨⟨tests,yes,Nat.le_antisymm le (bound tests yes)⟩,bound⟩

end Ethica.Proofs.III.DesireTests
