import Ethica.Proofs.Agreement
import Ethica.Proofs.PartKnowledge
import Ethica.Proofs.Regeneration
import Ethica.Proofs.WiderCapacity

namespace Ethica.Proofs.IV

open I II III II.BodilyDispositions II.PartKnowledge II.Regeneration WiderCapacity

namespace PreservingForm

variable {P X A W J K U M R : Type} {f : Frame X A W} {i : Ideas f}

/-- Lemma IV after II.13 allows a replacement at the interface.
Measure each role by one plus a count of transmissions. -/
def rhythm (p : Profile W X U M R) (slots : J → K → X)
    (count : (J → K → R) → P → Nat) (w : W) : Rhythm P :=
  ⟨fun j => count (p.form slots w) j + 1,fun _ => Nat.zero_lt_succ _⟩

/-- Regeneration still needs other bodies even when exchange
preserves the measured form. -/
theorem exchange {r : CausalAccount f} {body : X} {outside : X → Prop} {w v : W}
    {p : Profile W X U M R} {slots : J → K → X}
    (count : (J → K → R) → P → Nat) (h : Ground f) (post : Postulate r i body outside)
    (swap : p.Exchange slots w v) (live : f.holds v body) :
    Ratio (rhythm p slots count w) (rhythm p slots count v) ∧
      ManyIdeas r i v body outside := by
  refine ⟨fun j k => ?_,contributors h post live⟩
  simp only [rhythm,Profile.retained swap]

/-- An exercise may depend on just a few interfaces. -/
def balanced (a b : Rhythm P) (j k : P) :=
  a.runs j * b.runs k = b.runs j * a.runs k

def works (need : X → P → P → Prop) (a b : Rhythm P) (e : X) :=
  ∀ j k, need e j k → balanced a b j k

/-- Every split of roles into two nonempty groups is crossed
by some interface used in an available exercise. -/
def covers (available : X → Prop) (need : X → P → P → Prop) :=
  ∀ side : P → Prop, (∃ j, side j) → (∃ k, ¬ side k) →
    ∃ e j k, available e ∧ need e j k ∧ ¬ (side j ↔ side k)

private theorem chain {a b : Rhythm P} {j k l : P}
    (left : balanced a b j k) (right : balanced a b k l) : balanced a b j l := by
  unfold balanced at *
  apply Nat.eq_of_mul_eq_mul_right (a.moving k)
  calc
    _ = a.runs j * (a.runs k * b.runs l) := by ac_rfl
    _ = (a.runs j * b.runs k) * a.runs l := by rw [right,Nat.mul_assoc]
    _ = _ := by rw [left]; ac_rfl

theorem detect {available : X → Prop} {need : X → P → P → Prop}
    (connected : covers available need) {a b : Rhythm P}
    (all : ∀ e, available e → works need a b e) : Ratio a b := by
  intro j k
  apply Classical.byContradiction
  intro bad
  obtain ⟨e,u,v,hit,uses,split⟩ := connected (balanced a b j)
    ⟨j,Nat.mul_comm _ _⟩ ⟨k,bad⟩
  have uv := all e hit u v uses
  apply split
  refine ⟨fun ju => chain ju uv,fun jv => chain jv ?_⟩
  unfold balanced at *
  rw [Nat.mul_comm (a.runs v),Nat.mul_comm (b.runs v),uv]

/-- Without coverage double just one side of a missed cut. -/
theorem coverageIff (available : X → Prop) (need : X → P → P → Prop) :
    covers available need ↔ ∀ a b, (∀ e, available e → works need a b e) → Ratio a b := by
  classical
  refine ⟨fun h _ _ all => detect h all,?_⟩
  rintro distinguish side ⟨j,left⟩ ⟨k,right⟩
  apply Classical.byContradiction
  intro none
  let a : Rhythm P := ⟨fun _ => 1,fun _ => by decide⟩
  let b : Rhythm P := ⟨fun u => if side u then 2 else 1,by intro u; split <;> decide⟩
  have all (e) (hit : available e) : works need a b e := by
    intro u v use
    have eq : side u ↔ side v :=
      Classical.byContradiction fun ne => none ⟨e,u,v,hit,use,ne⟩
    simp [balanced,a,b,eq]
  have impossible := distinguish a b all j k
  simp [a,b,left,right] at impossible

/-- If every exercise individually covers every cut, a change
of ratio makes *all* the original exercises unavailable. -/
theorem total {need : X → P → P → Prop} {a b : Rhythm P} {e : X}
    (whole : covers (· = e) need) (loss : ¬ Ratio a b) : ¬ works need a b e :=
  fun ok => loss (detect whole (by rintro _ rfl; exact ok))

end PreservingForm

open PreservingForm

variable {P X A W S T O D F : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
    {r : CausalAccount f} {body : X}

/-- The criterion for losing a bodily perception needs no
independence hypothesis on the information it carries. The
later family can be empty. -/
theorem PreservingForm.bodilyIff (d : Trials o S) (later : Trials o T) (h : Ground f)
    (reg : d.Registered r body)
    (laws : ∀ s, Registration (later.during s) r (later.event s))
    (a b : Rhythm P) (need : X → P → P → Prop)
    (law : ∀ e, repertoire later.event body e ↔
      repertoire d.event body e ∧ works need a b e)
    (connected : covers (repertoire d.event body) need)
    : Ratio a b ↔ d.bodily body = later.bodily body := by
  obtain ⟨t,x,hit,felt⟩ := reg.felt
  have member := feltBody (event := d.event t) (d.during t)
    ⟨x,hit,felt⟩ (fun absent => reg.vary absent t)
  have image (y) : later.bodily body y ↔ ∃ e, repertoire later.event body e ∧ i.idea e = y := by
    constructor
    · rintro ⟨s,e,yes,_,rfl⟩
      exact ⟨e,⟨s,yes⟩,rfl⟩
    rintro ⟨e,⟨s,yes⟩,rfl⟩
    exact ⟨s,e,yes,II.p12 _ h (laws s) body member e yes,rfl⟩
  have keep (y) (yes : later.bodily body y) : d.bodily body y := by
    obtain ⟨e,success,rfl⟩ := (image y).mp yes
    exact (d.imageIff h reg _).mpr ⟨e,((law e).mp success).1,rfl⟩
  have still (ok : Ratio a b) : d.bodily body = later.bodily body := by
    funext y
    apply propext
    refine ⟨?_,keep y⟩
    intro yes
    obtain ⟨e,hit,rfl⟩ := (d.imageIff h reg _).mp yes
    exact (image _).mpr ⟨e,(law e).mpr ⟨hit,fun j k _ => ok j k⟩,rfl⟩
  refine ⟨still,fun eq => detect connected ?_⟩
  intro e hit
  have yes := (d.imageIff h reg _).mpr ⟨e,hit,rfl⟩
  rw [eq] at yes
  obtain ⟨z,used,identical⟩ := (image _).mp yes
  have same : z = e := by simpa only [i.faithful] using congrArg i.object identical
  exact same ▸ ((law z).mp used).2

/-- IV.39 under a local law of transmission, with supply held
fixed. The comparison concerns the original exercises alone.
A distinguishing test is needed to infer intellectual harm. -/
theorem p39 (d : Trials o S) (later : Trials o T) (h : Ground f)
    (reg : d.Registered r body)
    (laws : ∀ s, Registration (later.during s) r (later.event s))
    (a b : Rhythm P) (need : X → P → P → Prop)
    (law : ∀ e, repertoire later.event body e ↔
      repertoire d.event body e ∧ works need a b e)
    (connected : covers (repertoire d.event body) need)
    (test : X → D → F)
    (separate : ∀ e, repertoire d.event body e → ¬ works need a b e →
      ∃ u v, test (i.idea e) u ≠ test (i.idea e) v ∧
        ∀ z, repertoire later.event body z → test (i.idea z) u = test (i.idea z) v) :
    (Ratio a b ↔ d.bodily body = later.bodily body) ∧
    (¬ Ratio a b ↔ increase later d body test) := by
  have exactTest := bodilyIff d later h reg laws a b need law connected
  have keep (y) (yes : later.bodily body y) : d.bodily body y := by
    obtain ⟨s,e,success,_,rfl⟩ := yes
    exact (d.imageIff h reg _).mpr ⟨e,((law e).mp ⟨s,success⟩).1,rfl⟩
  have harm (loss : ¬ Ratio a b) : increase later d body test := by
    have lost : ∃ e, repertoire d.event body e ∧ ¬ works need a b e := by
      apply Classical.byContradiction
      exact fun none => loss (detect connected fun e hit =>
        Classical.byContradiction fun no => none ⟨e,hit,no⟩)
    obtain ⟨e,hit,no⟩ := lost
    obtain ⟨u,v,diff,same⟩ := separate e hit no
    refine strict later d body test keep u v ?_ ((d.imageIff h reg _).mpr ⟨e,hit,rfl⟩) diff
    intro y yes
    obtain ⟨s,z,used,_,rfl⟩ := yes
    exact same z ⟨s,used⟩
  have conflict (eq : d.bodily body = later.bodily body) (gain : increase later d body test) :
      False := by
    obtain ⟨q,on,off⟩ := gain.2
    exact off (retained d later body test (fun _ yes => eq ▸ yes) q on)
  exact ⟨exactTest,⟨harm,fun gain ok => conflict (exactTest.mp ok) gain⟩⟩

end Ethica.Proofs.IV
