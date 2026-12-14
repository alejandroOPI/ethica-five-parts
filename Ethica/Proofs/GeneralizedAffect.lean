import Ethica.Proofs.ResemblingAffect
import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.III
open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect ResemblingAffect

variable {X A W O K F G S : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {a : Topic X} {j : Judgment X S G} {x y e : X} {u n : Nat}

namespace GeneralizedAffect

/-- A co-experience from which an attachment to the stranger can be learned.
Only the feature for the class name supplies the cue. The observer can
notice many other things about the same individual. -/
structure Learning (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (a : Topic X) (j : Judgment X S G) (x : X) (F K : Type) where
  archive : Archive X K
  marks : X → X → K → Prop
  excludes : X → X → Prop
  q : Reading X F K
  label : G → F
  base : Nat
  t : Nat
  z : X
  met : archive.met t x
  other : archive.met t a.source
  hit : contact d.event r d.date t o.subject x z
  read : calibrated i q marks x z
  only : ∀ g, used i q x z g → g = label (j.reality x)
  felt : Felt d (atTime d base) r panel marks excludes t t a

namespace Learning
variable (l : Learning d r panel a j x F K)

/-- The observer's application of this one name agrees with what
is noticed in the impression. This allows both false positives
and false negatives with respect to actual membership. -/
def displays (y e : X) :=
  l.q.notices (i.idea e) (l.label (j.reality x)) ↔ j.interpret (j.signal y) = j.reality x

/-- A test does not require the class name to be applied, the old
marks to recur, or the test to yield a gain or loss. -/
structure Test (y : X) (n : Nat) (e : X) : Prop where
  store : Memory d r l.archive l.marks l.t n
  link : coupled d o.subject l.archive l.marks n x
  react : Responsive d (atTime d l.base) r panel l.archive l.marks l.excludes l.t n a
  controls : ∃ bare solo, Controls d r panel l.base bare solo n y e
  fresh : calibrated i l.q l.marks x e
  name : l.displays y e
  clear : ¬ veto d o.subject l.excludes n x
  via : relay d r l.archive l.marks n e a.source
  away : ¬ f.holds (d.date n) a.source

/-- The attachment is to the individual currently encountered. The
name actually enters the cue. The change is on the same exercise
and in the same direction as at training. -/
structure Response (y : X) (n : Nat) (e : X) : Prop where
  saw : (d.during n).sees (i.idea e)
  name : used i l.q x e (l.label (j.reality x))
  image : Image d r l.marks l.excludes l.t n x
  learned : ∃ bare solo,
    Incidental d r panel l.marks l.excludes l.base bare solo l.t n y e a
  attached : (context d r panel l.base n a.effect (fun _ => True)).attachment y a.helps ()
  strict : ¬ (context d r panel l.base n a.effect
    (fun v => input r (d.date n) v a.effect)).attachment y a.helps ()

/-- Reading a nonempty stored cue identifies the name in use on
the original impression without assuming accuracy for the stranger. -/
theorem originalName (store : Memory d r l.archive l.marks l.t n) :
    used i l.q x l.z (l.label (j.reality x)) := by
  obtain ⟨k,key⟩ := l.archive.nonempty x
  obtain ⟨g,seen,tag⟩ := (l.read k).mp ((store.code x l.met l.z l.hit k).mpr key)
  have here : used i l.q x l.z g := ⟨seen,k,tag⟩
  exact l.only g here ▸ here

/-- A single test suffices for anyone represented under that name,
including someone from outside the group. -/
theorem named (h : Ground f) (reg : d.Registered r o.subject)
    (test : l.Test y n e) (same : j.interpret (j.signal y) = j.reality x) :
    l.Response y n e := by
  obtain ⟨bare,solo,controls⟩ := test.controls
  have now := test.name.mpr same
  obtain ⟨_,old,saw,_,_,image,_,inc,love,strict⟩ :=
    III.p16 d h reg test.store l.met l.other test.link test.react l.felt controls l.hit
      l.read test.fresh l.only now test.clear test.via test.away
  exact ⟨saw,⟨now,old.2⟩,image,⟨bare,solo,inc⟩,love,strict⟩

/-- When other features cannot generate the same marks, copying this
cue on a fellow member's carrier is equivalent to naming them correctly.
Other routes to the feeling are left open. -/
theorem copiedIff (member : j.reality y = j.reality x)
    (store : Memory d r l.archive l.marks l.t n)
    (read : calibrated i l.q l.marks x e) (name : l.displays y e)
    (distinct : ∀ g b k, l.q.encodes x g k → l.q.encodes x b k → g = b) :
    (∀ k, l.archive.code x k → l.marks x e k) ↔ Accurate j y := by
  unfold displays at name
  rw [copyIff d store l.met l.hit l.read read distinct,Accurate,member,← name]
  constructor
  · exact fun all => all _ (l.originalName store)
  · intro seen g tag
    rw [l.only g tag]
    exact seen

end Learning
end GeneralizedAffect
open GeneralizedAffect

/-- III.46. Test the stranger first, using the impression from
training. Extend to all members given the opportunity to test
each in turn and accuracy on that group alone. Dates index
separate trials, with no requirement of simultaneous feeling. -/
theorem p46 (l : Learning d r panel a j x F K)
    (h : Ground f) (reg : d.Registered r o.subject)
    (foreign : j.reality x ≠ j.reality o.subject)
    (first : l.Test x u l.z)
    (available : ∀ y, y ≠ x → j.reality y = j.reality x →
      ∃ n e, u < n ∧ l.Test y n e)
    (recognize : ∀ y, y ≠ x → j.reality y = j.reality x → Accurate j y) :
    l.Response x u l.z ∧
    (∀ y, j.reality y = j.reality x →
      ∃ n e, u ≤ n ∧ l.Response y n e) ∧
    (Accurate j o.subject → j.interpret (j.signal o.subject) ≠ j.reality x) := by
  have named := first.name.mp (l.originalName first.store).1
  have original := l.named h reg first named
  refine ⟨original,?_,fun own eq => foreign (eq.symm.trans own)⟩
  intro y member
  by_cases eq : y = x
  · subst y
    exact ⟨_,_,Nat.le_refl _,original⟩
  obtain ⟨n,e,after,test⟩ := available y eq member
  exact ⟨n,e,Nat.le_of_lt after,l.named h reg test ((recognize y eq member).trans member)⟩

end Ethica.Proofs.III
