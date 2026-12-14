import Ethica.Proofs.DesiringLife
import Ethica.Proofs.Agency

namespace Ethica.Proofs.IV

open I II III PartIII III.ActualEssence III.AwareEffort SelfPreservation

variable {X A W N Act K T : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f Nat} {t : History f W Act} {m : Mechanism f Act K Prop}
  {out : Output X K Prop} {x : X} {members : X → Prop} {nature : X → W → N}
  {world : World X} {w v : W}
  (h : Ground f) (op : Operation p t m) (law : Laws q nature world out x members)
  (back : ∀ k, returnsOn q out x k)

namespace FirstVirtue

/-- Fix an exercise of a power. Which live histories preserve
this entire description of the subject? Earlier uses strict
inclusion in the direction of the less demanding description. -/
def same {D : Type} (q : Scope f Nat) (x : X) (what : W → D) (w v : W) :=
  q.present x v 0 ∧ what w = what v

theorem invariant (self : W → T) (eq : self w = self v) :
    own q t m x self w = own q t m x self v := by
  unfold own
  rw [eq]

include h op law back in
/-- Knowing the positive answers recovers the full returning
profile. In particular the subject can issue negative orders too.
The inference uses the two truth values and uniqueness of the act. -/
theorem recover (left : q.present x w 0) (right : q.present x v 0) :
    effort q t m out x w = effort q t m out x v ↔
    striving q t m out x w = striving q t m out x v := by
  constructor
  · intro eq
    obtain ⟨a,first,only,measure,_⟩ := (III.p7 h op law.dates
      law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) left).2
    obtain ⟨b,last,unique,read,_⟩ := (III.p7 h op law.dates
      law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) right).2
    have agree (k : K) : m.test a k = m.test b k := by
      apply propext
      constructor
      · intro yes
        have pos := (output (back k)).mpr (show Readout t m w x k True from
          ⟨a,first,eq_true yes⟩)
        rw [eq] at pos
        obtain ⟨z,hit,val⟩ := (output (back k)).mp pos
        exact of_eq_true (unique z hit ▸ val)
      intro yes
      have pos := (output (back k)).mpr (show Readout t m v x k True from
        ⟨b,last,eq_true yes⟩)
      rw [← eq] at pos
      obtain ⟨z,hit,val⟩ := (output (back k)).mp pos
      exact of_eq_true (only z hit ▸ val)
    rw [measure,read]
    funext y k r
    unfold marks
    rw [agree k]
  intro eq
  unfold effort
  rw [eq]

/-- The self-description suffices to settle each test, even if
it does not settle every input used to compute the answer. -/
def stable (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K Prop)
    (x : X) (self : W → T) :=
  ∀ w v, q.present x w 0 → q.present x v 0 → self w = self v →
    ∀ k, Readout t m w x k True → Readout t m v x k True

include h op law back in
theorem faithful (self : W → T) (enough : stable q t m x self)
    (here : q.present x w 0) :
    own q t m x self w = effort q t m out x w := by
  funext k
  rw [propext (ownIff h op law self (back k))]
  exact propext ⟨fun yes => yes w here rfl,fun yes v live eq =>
    (output (back k)).mpr (enough w v here live eq k ((output (back k)).mp yes))⟩

include h op law back in
/-- An exact boundary for the identification. It is enough for
the subject description to settle the answers. The converse uses
constancy of own power under the same description. -/
theorem sameIff (self : W → T) :
    (∀ w, q.present x w 0 →
      same q x (own q t m x self) w = same q x (striving q t m out x) w) ↔
      stable q t m x self := by
  constructor
  · intro all w v left right eq k yes
    have hit : same q x (own q t m x self) w v := ⟨right,invariant self eq⟩
    rw [all w left] at hit
    have act := (recover h op law back left right).mpr hit.2
    exact (output (back k)).mp (act ▸ (output (back k)).mpr yes)
  intro enough w left
  funext v
  apply propext
  refine and_congr_right fun right => ?_
  rw [faithful h op law back self enough left,faithful h op law back self enough right]
  exact recover h op law back left right

include h op law in
/-- Each individual exercise credited to the subject entails an
actual contribution on the same route. A present-life test, if
there is one, gives such an exercise in every live history. -/
theorem foundation (self : W → T) (here : q.present x w 0)
    {k : K} (returns : returnsOn q out x k) :
    (own q t m x self w k → effort q t m out x w k) ∧
    (RecordsLife q t m x 0 k True → own q t m x self w k) := by
  rw [ownIff h op law self returns]
  refine ⟨fun yes => yes w here rfl,fun record v live _ => ?_⟩
  obtain ⟨_,_,only,_⟩ := (III.p7 h op law.dates
    law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) live).2
  exact (DesiringLife.recorded live only record returns).2

end FirstVirtue

open FirstVirtue

include h op law back in
/-- IV.22 on the full power exercised by this person. IV.20's
input control is sufficient only on tests with positive answers.
The identification excludes strict conceptual priority. -/
theorem p22 (self : W → T)
    (sufficient : ∀ v, q.present x v 0 → ∀ k, effort q t m out x v k →
      SelfPreservation.controls q t m x self v k)
    (here : q.present x w 0) :
    same q x (own q t m x self) w = same q x (striving q t m out x) w ∧
    ¬ Earlier (same q x (own q t m x self) w) (same q x (striving q t m out x) w) ∧
    (∀ k, own q t m x self w k ↔ effort q t m out x w k) ∧
    ∃ y k b, striving q t m out x w y k b ∧ f.cause x y ∧ q.present y w 0 := by
  have stable : FirstVirtue.stable q t m x self := by
    intro u v left right eq k yes
    have good := (output (back k)).mpr yes
    have mine := supported h op self (back k) good (sufficient u left k good)
    exact (output (back k)).mp ((ownIff h op law self (back k)).mp mine v right eq)
  have equal := (sameIff h op law back self).mpr stable w here
  obtain ⟨y,k,b,action,_,cause,_,present⟩ := (III.p7 h op law.dates
    law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) here).1
  refine ⟨equal,?_,fun j => ?_,y,k,b,action,cause,present⟩
  · rw [equal]
    rintro ⟨_,_,yes,no⟩
    exact no yes
  rw [faithful h op law back self stable here]

namespace FirstVirtue

/-- A condition holds at this trial and fixes every exercise
credited to the subject. No condition admitting strictly more
live histories does as much. -/
def first (q : Scope f Nat) (x : X) (powers : W → K → Prop)
    (w : W) (condition : W → Prop) :=
  let enough := fun C : W → Prop => C w ∧ ∀ v, C v →
    q.present x v 0 ∧ ∀ k, powers w k ↔ powers v k
  enough condition ∧ ∀ C, enough C → ¬ Earlier C condition

include h op law back in
/-- IV.22C. Uniqueness up to extension, among conditions fixing
the entire disposition. Existence itself is exercised on the
same returning test wherever the condition holds. -/
theorem corollary (self : W → T)
    (sufficient : ∀ v, q.present x v 0 → ∀ k, effort q t m out x v k →
      SelfPreservation.controls q t m x self v k)
    (here : q.present x w 0) {j : K} (life : RecordsLife q t m x 0 j True) :
    (∀ C, first q x (own q t m x self) w C ↔
      C = same q x (striving q t m out x) w) ∧
    ∀ v, same q x (striving q t m out x) w v →
      own q t m x self v j ∧ effort q t m out x v j := by
  have matchPower := (IV.p22 h op law back self sufficient here).1
  constructor
  · intro C
    rw [← matchPower]
    constructor
    · rintro ⟨⟨_,covers⟩,least⟩
      have sub : ∀ v, C v → same q x (own q t m x self) w v := fun v yes =>
        ⟨(covers v yes).1,funext fun k => propext ((covers v yes).2 k)⟩
      have no := least (same q x (own q t m x self) w)
        ⟨⟨here,rfl⟩,fun _ yes => ⟨yes.1,fun k => Iff.of_eq (congrFun yes.2 k)⟩⟩
      exact funext fun v => propext ⟨sub v,fun yes => Classical.byContradiction fun missing =>
        no ⟨sub,v,yes,missing⟩⟩
    rintro rfl
    refine ⟨⟨⟨here,rfl⟩,fun _ yes => ⟨yes.1,fun k => Iff.of_eq (congrFun yes.2 k)⟩⟩,?_⟩
    rintro D ⟨_,covers⟩ ⟨_,v,hit,miss⟩
    exact miss ⟨(covers v hit).1,funext fun k => propext ((covers v hit).2 k)⟩
  intro v yes
  obtain ⟨supports,has⟩ := foundation h op law self yes.1 (back j)
  exact ⟨has life,supports (has life)⟩

end FirstVirtue

end Ethica.Proofs.IV
