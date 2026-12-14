import Ethica.Proofs.AwareEffort
import Ethica.Proofs.HelpfulImage

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation HelpfulImage

variable {X A W O B S N Act K V M : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K V} {out : Output X K V}
  {d : Trials o Nat} {before : Trials o S} {n j : Nat} {e x y z : X}
  {marks : X → M → Prop} {excludes : X → X → Prop} {signal : W → B}

namespace PursuingImages

/-- A thought is either the stated carrier, or actually uses the
carrier in an exercised rule. Other contributors are allowed. -/
def uses (r : CausalAccount f) (w : W) (z y : X) :=
  z = y ∨ IdeaEvents.input r w z y

/-- A mark of the original impression figuring in this effect of
thought, in a component of the specified collection. No causal
path from the mind or even presence of the whole image is required. -/
def involved (d : Trials o Nat) (r : CausalAccount f) (members : X → Prop)
    (marks : X → M → Prop) (n : Nat) (a : M) (y : X) :=
  ∃ z, d.event n o.subject z ∧ marks z a ∧ members (i.idea z) ∧
    uses r (d.date n) (i.idea z) y

/-- An upper bound on the part of the panel which can be accounted
for without one specified mark in this collection. This need not
map an effect to itself. The comparison takes place before testing
any standing supplies or selecting any effort. -/
def bound (d : Trials o Nat) (before : Trials o S) (r : CausalAccount f)
    (panel members : X → Prop) (marks : X → M → Prop) (e : X) (n : Nat) :=
  ∀ a, marks e a → ∀ k, III.Fits (fun y => thinking (atTime d n) r panel y ∧
    ¬ involved d r members marks n a y) k → III.Fits (thinking before r panel) k

/-- One way to check the bound. Each new effect uses a carrier
of each characteristic mark. Distinct marks can have distinct
carriers. -/
theorem byAdded (all : ∀ y, new (thinking before r panel) (thinking (atTime d n) r panel) y →
    ∀ a, marks e a → involved d r members marks n a y) :
    bound d before r panel members marks e n := by
  rintro a key k ⟨ys,ok,inj⟩
  exact ⟨ys,fun u => Classical.byContradiction fun no =>
    (ok u).2 (all _ ⟨(ok u).1,no⟩ a key),inj⟩

theorem neededMark (gain : moreWays (thinking before r panel) (thinking (atTime d n) r panel))
    (small : bound d before r panel members marks e n) {a : M} (key : marks e a) :
    ∃ y, thinking (atTime d n) r panel y ∧ involved d r members marks n a y := by
  obtain ⟨k,⟨ys,ok,inj⟩,no⟩ := gain
  apply Classical.byContradiction
  intro none
  exact no (small a key k ⟨ys,fun u => ⟨ok u,fun yes => none ⟨_,ok u,yes⟩⟩,inj⟩)

/-- An exercised contribution of the mind directed to a particular
idea. Its recipient is that idea or supplies it through intermediate
modes. The idea itself supplies the mind in return. -/
def toward (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K V)
    (out : Output X K V) (x z : X) (w : W) :=
  ∃ y k, route q out x y k ∧ (y = z ∨ Path (Link q) y z) ∧
    Path (Link q) z x ∧ exercise q t m out x y k w 0

/-- The irreducibility premise on z can be weakened to an actual
return path. The first path follows already by III.6. The same
exercise is available through every finite horizon in the sense
of III.9, without requiring a fixed answer to the test. -/
theorem direct (h : Ground f) (op : Operation p t m) {w : W}
    (law : Laws q nature world out x members)
    (aware : conscious q nature t m out x signal w)
    (seen : members z) (back : Path (Link q) z x) :
    toward q t m out x z w ∧ ∀ v, signal w = signal v →
      q.present z v 0 ∧ ∀ j, ∃ u, nature x v = nature x u ∧
        ∀ l, l ≤ j → q.present z u l := by
  have fromMind := reaches law.supply law.needed z seen
  obtain ⟨_,_,_,all⟩ := aware
  obtain ⟨y,edge,tail⟩ : ∃ y, Link q x y ∧ (y = z ∨ Path (Link q) y z) := by
    cases fromMind with
    | edge first => exact ⟨_,first,.inl rfl⟩
    | step first rest => exact ⟨_,first,.inr rest⟩
  obtain ⟨k,key⟩ := law.register y edge
  have ret : Path (Link q) y x := by
    rcases tail with rfl|path
    · exact back
    · exact joinPath path back
  have via : route q out x y k := ⟨⟨edge,ret⟩,key⟩
  have each (v) (same : signal w = signal v) :=
    onRoute h op law.returning via (all v same).1.1
  refine ⟨⟨y,k,via,tail,back,(each w rfl).1⟩,fun v same =>
    ⟨transmits law.dates fromMind v 0 (each v same).1.1,fun j => ?_⟩⟩
  obtain ⟨_,_,_,steps⟩ := (each v same).2
  obtain ⟨u,own,_,full⟩ := steps j
  exact ⟨u,own,fun l le => transmits law.dates fromMind u l (full l le).2.1⟩

/-- The demand concerns support of the current carriers of the
marks. A contrary affection can still prevent the next appearance.
A route to one helpful thought alone may miss the rest of the image. -/
def pursuit (d : Trials o Nat) (q : Scope f Nat) (t : History f W Act)
    (m : Mechanism f Act K V) (out : Output X K V) (marks : X → M → Prop)
    (e : X) (n : Nat) :=
  ∀ a, marks e a → ∃ z, d.event n o.subject z ∧ marks z a ∧
    toward q t m out (i.idea o.subject) (i.idea z) (d.date n)

/-- Even every instance of III.9 can coexist with failure of
pursuit when all the possible carriers of one mark lack a return. -/
theorem missing {a : M} (key : marks e a)
    (off : ∀ z, d.event n o.subject z → marks z a →
      ¬ Path (Link q) (i.idea z) (i.idea o.subject)) :
    ¬ pursuit d q t m out marks e n := by
  intro yes
  obtain ⟨z,event,mark,_,_,_,_,path,_⟩ := yes a key
  exact off z event mark path

/-- If the mind continues, its contribution still reaches the
idea of each supported carrier. To infer another presentation by
II.17, dates of ideas must agree with actual occurrences, the body
must still participate in producing those occurrences, and they
must still be recorded as affections. A veto defeats presentation
even when all these conditions hold. -/
theorem continues {l : Nat} (h : Ground f) (dates : DatedLaws q)
    (reg : d.Registered r o.subject) (effort : pursuit d q t m out marks e n)
    (start : BodilyDispositions.contact d.event r d.date j o.subject x e)
    (marked : ∃ a, marks e a) (later : j ≤ l)
    (living : q.present (i.idea o.subject) (d.date l) 0)
    (sync : ∀ z, d.event n o.subject z →
      q.present (i.idea z) (d.date l) 0 → f.holds (d.date l) (i.idea z))
    (need : ∀ z, d.event n o.subject z → ∀ req, r.rule z req → req o.subject)
    (record : ∀ z, d.event n o.subject z → IdeaEvents.input r (d.date l) o.subject z →
      d.event l o.subject z) :
    presents d o.subject marks excludes j e l x ↔ ¬ veto d o.subject excludes l x := by
  constructor
  · exact fun yes stop => defeated d h reg stop yes
  intro clear
  apply (II.p17 d h reg start (.inr rfl) marked later clear).mpr
  intro a key
  obtain ⟨z,thenHit,mark,y,k,via,tail,_,_⟩ := effort a key
  have on := dates.transmits _ _ via.1.1.2.2.1 _ _ living
  have arrives : q.present (i.idea z) (d.date l) 0 :=
    tail.elim (fun eq => eq ▸ on) (fun path => transmits dates path _ _ on)
  obtain ⟨req,rule,acts⟩ := r.covers _ z (d.fidelity _ _ (sync z thenHit arrives))
  exact ⟨z,record z thenHit ⟨req,rule,need z thenHit req rule,acts⟩,mark⟩

end PursuingImages

open PursuingImages

/-- III.12, last inference. A gain in the number of producible
thoughts forces an actual use of each mark when the remaining
effects fit the old capacity. Minimality of the internally supplied
collection gives a return through each of these ideas. The proof
never orders efforts by pleasure or by an appraisal of alternatives. -/
theorem pursueImage (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (aware : conscious q nature t m out (i.idea o.subject) signal (d.date n))
    (image : presents d o.subject marks excludes j e n x)
    (gain : moreWays (thinking before r panel) (thinking (atTime d n) r panel))
    (small : bound d before r panel members marks e n)
    (minimal : ∀ z, members z → indispensable q members z) :
    pursuit d q t m out marks e n ∧
    ∃ a z y, marks e a ∧ marks z a ∧ d.event n o.subject z ∧
      thinking (atTime d n) r panel y ∧ PursuingImages.uses r (d.date n) (i.idea z) y ∧
      toward q t m out (i.idea o.subject) (i.idea z) (d.date n) := by
  have work (a) (key : marks e a) :
      ∃ z y, marks z a ∧ d.event n o.subject z ∧ thinking (atTime d n) r panel y ∧
        PursuingImages.uses r (d.date n) (i.idea z) y ∧
        toward q t m out (i.idea o.subject) (i.idea z) (d.date n) := by
    obtain ⟨y,act,z,event,mark,inside,used⟩ := neededMark gain small key
    have ret := reaches law.supply (minimal _ inside) _ law.own
    exact ⟨z,y,mark,event,act,used,(direct h op law aware inside ret).1⟩
  obtain ⟨_,_,_,_,_,_,⟨a,key⟩,_⟩ := image
  obtain ⟨z,y,mark,event,act,used,effort⟩ := work a key
  refine ⟨fun b kb => ?_,a,z,y,key,mark,event,act,used,effort⟩
  obtain ⟨u,_,yes,hit,_,_,towards⟩ := work b kb
  exact ⟨u,hit,yes,towards⟩

end Ethica.Proofs.III
