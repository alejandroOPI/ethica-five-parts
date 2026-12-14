import Ethica.Proofs.FirstVirtue

namespace Ethica.Proofs.IV

open I II III PartIII III.ActualEssence III.AwareEffort III.OriginOfAction
open SelfPreservation NecessityOfReason

variable {X A W N Act K T E : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f Nat} {t : History f W Act} {m : Mechanism f Act K Prop}
  {out : Output X K Prop} {x : X} {members : X → Prop} {nature : X → W → N}
  {world : World X} {w : W}
  (h : Ground f) (op : Operation p t m) (law : Laws q nature world out x members)

namespace OtherEnds

include h op in
/-- Losing an actual response on any return requires variation
among the causes used on that test. A change of purpose alone
does not identify which input changed, or establish causation. -/
theorem changed {v : W} {y : X} {k : K} {b : Prop}
    (yes : striving q t m out x w y k b) (no : ¬ striving q t m out x v y k b) :
    ∃ z j, f.cause z x ∧ m.uses (z,j) (x,k) ∧
      ∃ a, ¬ (Readout t m w z j a ↔ Readout t m v z j a) := by
  obtain ⟨s,eq,via,toY,read⟩ := yes
  change s = x at eq
  subst s
  have fixed := (necessaryIff h op (expressed op x k) w b).mpr
    ((readIff h op _ _ _ _).mp read)
  apply Classical.byContradiction
  intro none
  refine no ⟨_,rfl,via,toY,(readIff h op _ _ _ _).mpr (fixed v ?_)⟩
  exact fun z j edge a => Classical.byContradiction fun diff =>
    none ⟨z,j,m.causal _ _ edge,edge,a,diff⟩

include h op law in
/-- III.7 gives one direction without an independence assumption.
Where returning contributions separate realized acts, another
thing's exercise fails to suffice exactly if the two exercises
can come apart. Numerical distinctness does not supply this. -/
theorem byEssence (here : q.present x w 0) {a : Act} (act : t.acts w x a) :
    (∀ v, q.present x v 0 → t.acts v x a →
      striving q t m out x v = striving q t m out x w) ∧
    (separates q t m out x 0 a → ∀ y b,
      (¬ ∀ v, q.present x v 0 → t.acts v y b →
        striving q t m out x v = striving q t m out x w) ↔
      ∃ v, q.present x v 0 ∧ t.acts v y b ∧ ¬ t.acts v x a) := by
  have actual {v} (live : q.present x v 0) := (III.p7 h op law.dates
    law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) live).2
  obtain ⟨c,_,only,read,_,id,_⟩ := actual here
  have eq := only a act
  subst c
  have enough (v : W) (live : q.present x v 0) (same : t.acts v x a) :
      striving q t m out x v = striving q t m out x w := by
    obtain ⟨_,_,unique,measure,_⟩ := actual live
    rw [read,measure,unique a same]
  refine ⟨enough,fun sep y b => ⟨?_,?_⟩⟩
  · intro no
    exact Classical.byContradiction fun none => no fun v live hit =>
      enough v live (Classical.byContradiction fun off => none ⟨v,live,hit,off⟩)
  rintro ⟨v,live,yes,off⟩ covers
  obtain ⟨d,hit,_,measure,_⟩ := actual live
  have same := ((id.mpr sep) d ⟨v,live,hit⟩).mp (measure.symm.trans (covers v live yes))
  exact off (same ▸ hit)

include h op law in
/-- IV.22C tests the second argument. A purpose can pass the
test of being first exactly if, on live histories, it singles
out the entire affirmative answer pattern. Distinct bearers
need not be distinguished by this test of extensions. -/
theorem basisIff (back : ∀ k, returnsOn q out x k) (self : W → T)
    (sufficient : ∀ v, q.present x v 0 → ∀ k, effort q t m out x v k →
      SelfPreservation.controls q t m x self v k)
    (here : q.present x w 0) {j : K} (life : RecordsLife q t m x 0 j True)
    (purpose : W → Prop) :
    FirstVirtue.first q x (own q t m x self) w (fun v => q.present x v 0 ∧ purpose v) ↔
      ∀ v, q.present x v 0 → (purpose v ↔
        ∀ k, Readout t m w x k True ↔ Readout t m v x k True) := by
  rw [(FirstVirtue.corollary h op law back self sufficient here life).1]
  have answers (v : W) (live : q.present x v 0) :
      striving q t m out x w = striving q t m out x v ↔
        ∀ k, Readout t m w x k True ↔ Readout t m v x k True := by
    rw [← FirstVirtue.recover h op law back here live]
    constructor
    · intro eq k
      rw [← output (back k),← output (back k),eq]
    exact fun eq => funext fun k => propext ((output (back k)).trans
      ((eq k).trans (output (back k)).symm))
  constructor
  · intro eq v live
    exact ((and_iff_right live).symm.trans (Iff.of_eq (congrFun eq v))).trans
      ((and_iff_right live).trans (answers v live))
  exact fun eq => funext fun v => propext (and_congr_right fun live =>
    (eq v live).trans (answers v live).symm)

end OtherEnds

include h op law in
/-- IV.25. Compare occasions while this subject lives. An end
in IV.D7 can be an appetite for a particular means. The very
same route supports the subject through all these comparisons.
Its exercise can persist with a changed answer and with no
affirmative exercise at all. -/
theorem p25 (occasion : E → W) (alive : ∀ e, q.present x (occasion e) 0) :
    ∃ y k, x ≠ y ∧ route q out x y k ∧
      (∀ e, indefinite q nature t m out x y k (occasion e)) ∧
      ∀ purpose : E → Prop,
        ¬ decisive purpose (fun e => indefinite q nature t m out x y k (occasion e)) ∧
        ∀ z j b, decisive purpose (fun e => striving q t m out x (occasion e) z j b) →
          ∃ e d, purpose e ∧ ¬ purpose d ∧
            striving q t m out x (occasion e) z j b ∧
            ¬ striving q t m out x (occasion d) z j b ∧
            ∃ u i, f.cause u x ∧ m.uses (u,i) (x,j) ∧
              ∃ a, ¬ (Readout t m (occasion e) u i a ↔ Readout t m (occasion d) u i a) := by
  obtain ⟨y,k,via⟩ := hasRoute law.returning
  have current := fun e => onRoute h op law.returning via (alive e)
  refine ⟨y,k,via.1.1.1,via,current,fun purpose => ⟨?_,?_⟩⟩
  · rintro ⟨_,e,_,_,_,no⟩
    exact no (current e)
  rintro z j b ⟨e,d,goal,drop,yes,no⟩
  exact ⟨e,d,goal,drop,yes,no,OtherEnds.changed h op yes no⟩

end Ethica.Proofs.IV
