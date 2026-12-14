import Ethica.Proofs.ResistedBelief
import Ethica.Proofs.SelfError
import Ethica.Proofs.CertainValue

namespace Ethica.Proofs.IV

open I II III III.SharedTransition III.ResistedBelief III.OriginOfAction II.ConsequentIdeas
open SelfError GuidedLife RationalSources

variable {X A W O Y D J F Act L : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act}
  {m : Mechanism f Act L Prop} {j : Judgment W D Nat}
  {k : Nat} {w : W} {stock : J → W → F}

namespace MisplacedEsteem

/-- An endorsement based on the possible gains of a loved person
or the possible failures of a hated one, as in III.26S. -/
def favours (j : Judgment W D Nat) (w : W) (c : Channel Y) (tests : List Nat)
    (love : Bool) :=
  if love then adopts j w (c.response tests) else adopts j w (c.reverseResponse tests)

/-- Test a particular claim about what the other person can do.
At an untested level III.26S leaves the choice open. -/
theorem crossed {c : Channel Y} {tests : List Nat} {love : Bool}
    (policy : favours j w c tests love) (asked : k ∈ tests) :
    wrong j w (k ≤ ·) ↔
      ((k ≤ j.reality w) ↔ love = false) ∧
      ∃ v, j.signal w = j.signal v ∧ ((k ≤ j.reality v) ↔ love = true) := by
  simp only [wrong,estimate]
  cases love
  · have all := (enemyIff j w c tests).mp policy k asked
    rw [all]
    simp only [iff_true, Bool.false_eq_true, iff_false]
    constructor
    · intro bad
      have here : k ≤ j.reality w := Classical.byContradiction fun no =>
        bad ⟨fun ok => ok w rfl,fun yes => (no yes).elim⟩
      refine ⟨here,Classical.byContradiction fun none => bad ⟨fun _ => here,?_⟩⟩
      exact fun _ v eq => Classical.byContradiction fun off => none ⟨v,eq,off⟩
    rintro ⟨here,v,eq,no⟩ iff
    exact no (iff.mpr here v eq)
  · have some := (lovedIff j w c tests).mp policy k asked
    rw [some]
    simp only [iff_true, Bool.true_eq_false, iff_false]
    constructor
    · intro bad
      have no : ¬ k ≤ j.reality w := fun yes => bad (iff_of_true ⟨w,rfl,yes⟩ yes)
      exact ⟨no,Classical.byContradiction fun none => bad (iff_of_false none no)⟩
    rintro ⟨no,yes⟩ iff
    exact no (iff.mp yes)

/-- The mistaken answer blocks inference about the tested
threshold from the operative evidence. This includes all iterated
combinations of that evidence. -/
theorem blocked (bad : wrong j w (k ≤ ·)) {B R : Type} {remaining : R → W → B}
    (limited : ∀ v, j.signal w = j.signal v → readings remaining w = readings remaining v) :
    ¬ From remaining (fun v => k ≤ j.reality v) := by
  obtain ⟨v,same,verdict⟩ := j.supported w
  intro proof
  obtain ⟨read,law⟩ := factor.mp proof
  apply bad
  unfold estimate
  rw [verdict]
  exact ((law v).symm.trans ((congrArg read (limited v same)).symm.trans (law w))).to_iff

/-- What would repair this particular gap? The extra report
must distinguish the histories on opposite sides of the test
within the original signal, even if no exact rating is needed. -/
theorem repair {U : Type} (j : Judgment W D Nat) (extra : W → U) (k : Nat) (w : W) :
    Profiles.Settled (fun v => (j.signal v,extra v)) (fun v => k ≤ j.reality v) w ↔
      ∀ v, j.signal w = j.signal v → ¬ (k ≤ j.reality w ↔ k ≤ j.reality v) → extra w ≠ extra v := by
  constructor
  · exact fun known v same diff eq => diff (known v (Prod.ext same eq)).to_iff
  intro split v agree
  exact propext (Classical.byContradiction fun bad =>
    split v (congrArg Prod.fst agree) bad (congrArg Prod.snd agree))

/-- Irrespective of how the opinion arose, every numerical
misestimate gets at least one question about capacity wrong. -/
theorem witness (bad : estimate j w ≠ j.reality w) :
    ∃ n, wrong j w (n ≤ ·) ∧ openQuestion j w (n ≤ ·) ∧
      ¬ Profiles.Settled j.signal (fun v => n ≤ j.reality v) w := by
  let n := max (estimate j w) (j.reality w)
  have off : wrong j w (n ≤ ·) := by
    simp only [wrong,n]
    omega
  obtain ⟨v,same,verdict⟩ := j.supported w
  refine ⟨n,off,(errorOpens j w off).1,fun settled => off ?_⟩
  unfold estimate
  rw [verdict]
  exact (settled v same).symm.to_iff

/-- Conversely, retaining adequate rational evidence rules out
the mistaken answer as an unrefuted verdict in IV.27. -/
theorem excluded {K : Type} {b : EvidenceBook i W K} {can : (K → Prop) → Prop}
    {keys : K → Prop} (h : Ground f) (base : ∀ z, Reason o (stock z))
    (test : From stock (fun v => k ≤ j.reality v)) (bad : wrong j o.now (k ≤ ·))
    (fit : FullAccount.Fit b can o.now) (use : can keys)
    (read : ∀ v, b.agrees o.now v keys → view o o.now = view o v) :
    b.excluded can (fun v => (k ≤ j.reality v) = (k ≤ estimate j o.now)) o.now := by
  apply Classical.byContradiction
  intro unrefuted
  have correct := (CertainValue.assured h base test fit use read
    (fun _ => k ≤ estimate j o.now) unrefuted).1
  exact bad correct.to_iff

end MisplacedEsteem
open MisplacedEsteem

/-- IV.48. A biased selection on a tested level loses an answer
and the guidance of a specified exercise when that exercise
requires this very distinction and the signal replaces the
rational evidence. Keeping the old evidence is tested separately. -/
theorem p48 (h : Ground f) (op : Operation p t m)
    {c : Channel Y} {tests : List Nat} {love : Bool}
    (policy : favours j o.now c tests love) (asked : k ∈ tests)
    (actual : (k ≤ j.reality o.now) ↔ love = false)
    (alternative : ∃ v, j.signal o.now = j.signal v ∧ ((k ≤ j.reality v) ↔ love = true))
    (base : ∀ b, Reason o (stock b))
    {x : X} {l : L} (explains : From stock (account t m x l))
    (decides : ∀ u v, account t m x l u = account t m x l v →
      (k ≤ j.reality u ↔ k ≤ j.reality v)) :
    wrong j o.now (k ≤ ·) ∧ openQuestion j o.now (k ≤ ·) ∧ CanDoubt j o.now ∧
    Reason o (account t m x l) ∧ guides (readings stock) t m x l o.now ∧
    ¬ guides j.signal t m x l o.now ∧
    ∀ {R B : Type} (remaining : R → W → B),
      (∀ v, j.signal o.now = j.signal v → readings remaining o.now = readings remaining v) →
      ¬ From remaining (fun v => k ≤ j.reality v) := by
  have bad := (crossed policy asked).mpr ⟨actual,alternative⟩
  obtain ⟨openTest,_,doubt⟩ := errorOpens _ _ bad
  refine ⟨bad,openTest,doubt,origin base explains,
    (globalTest h op stock o.now).mp explains o.now,?_,fun _ limited => blocked bad limited⟩
  intro enough
  obtain ⟨v,same,verdict⟩ := j.supported o.now
  have equal := (inputsIff h op).mp enough v same
  apply bad
  unfold estimate
  rw [verdict]
  exact (decides _ _ equal).symm

end Ethica.Proofs.IV
