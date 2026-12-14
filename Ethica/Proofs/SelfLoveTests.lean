import Ethica.Proofs.SelfLove
import Ethica.Proofs.FormalCauseTests

namespace Ethica.Proofs.V.SelfLoveTests

open I I.Witness III.StrivingTests InsightTests FormalTests ReferenceTests

/-- Keep articulation and efficacy, but let every object express
every attribute. The ground still has infinitely many attributes
while all of their extensions coincide. -/
theorem coincidentPowers :
    let express := fun (_ _ : Nat) => True
    Ground frame ∧ PartI.InfinitelyMany (frame.has 0) ∧
    (∀ x s, Substance frame s → frame.inside x s → ∃ a, express x a) ∧
    (∀ s x a, Substance frame s → frame.has s a → express x a → frame.cause s x) ∧
    ¬ PartI.InfinitelyMany (fun q => ∃ a, extent frame express 0 a = q) := by
  intro express
  refine ⟨ground,⟨id,fun _ => Or.inl rfl,fun _ _ eq => eq⟩,fun _ _ _ _ => ⟨0,trivial⟩,
    fun _ _ _ sub _ _ => Or.inl (only sub),?_⟩
  rintro ⟨seq,member,unique⟩
  have all (n) : seq n = fun _ => True := by
    obtain ⟨a,ha⟩ := member n
    rw [← ha]
    exact funext fun _ => propext ⟨fun _ => trivial,fun _ => ⟨Or.inl rfl,trivial,Or.inl rfl⟩⟩
  exact Nat.zero_ne_one (unique 0 1 ((all 0).trans (all 1).symm))

/-- A coarser report may still be right about the self-cause
while missing individual expressions of its power. -/
def isOrigin (x : Nat) := x = 0

theorem partialReport :
    PartI.InfinitelyMany (selfKnowledge play broad ideas 0) ∧
    intellectualLove play (fun _ : Unit => id) 0 ideas.idea () 0 ∧
    intellectualLove play (fun _ : Unit => id) 0 isOrigin () 0 ∧
    ¬ intellectualLove play (fun _ : Unit => id) 0 isOrigin () 2 := by
  obtain ⟨g,r,_,_,_,_,love,_,inf,_⟩ := p35 play embodied ideas
  have many := inf (differentOfGrowth (growthOfDistinctive InsightTests.privateEffects))
  rw [only r.1.1.1] at love many
  have atZero (y : Nat) : creditedInsight play (fun _ : Unit => id) 0 () 0 y ↔ y = 0 := by
    constructor
    · intro yes
      have eq := congrArg Prod.fst (congrFun yes.2 none)
      change 0 = y at eq
      exact eq.symm
    · rintro rfl
      exact ⟨Or.inl rfl,rfl⟩
  refine ⟨many,love,?_,?_⟩
  · apply (possessionIff _ _ _).mpr
    apply (III.judgedIff _ _ _).mpr
    exact ⟨(atZero 0).mpr rfl,fun y z same =>
      (propext (atZero y)).trans (same.trans (propext (atZero z)).symm)⟩
  · intro yes
    obtain ⟨here,reads⟩ := (III.judgedIff _ _ _).mp ((possessionIff _ _ _).mp yes)
    have same : isOrigin 2 = isOrigin 4 := by simp [isOrigin]
    have credit := Eq.mp (reads 2 4 same) here
    exact (by decide : (2 : Nat) ≠ 4) (congrArg Prod.fst (congrFun credit.2 none))

/-- Restrict the topic family to exactly the one recoverable
from the first bit. There is no missing act in this family. -/
theorem completeHere :
    humanAct play subject minds 0 = divineAct play subject broad ideas 0 ∧
    ∀ s, ∃ answer, humanAct play subject minds 0 () s answer := by
  obtain ⟨_,included,criterion,_,_⟩ := p36 play subject minds records embodied (distinctActual.onTopics play _) aspects basic
  have full k := (criterion k).mpr (studies k)
  refine ⟨?_,full ()⟩
  funext k s answer
  apply propext
  refine ⟨included k s answer,fun divine => ?_⟩
  obtain ⟨q,here⟩ := full k s
  have each := divineActIff play subject embodied ideas basic k s
  rw [(each answer).mp divine,← (each q).mp (included _ _ _ here)]
  exact here

abbrev Case := Bool × Nat

def finiteMind (s : Case) := minds (s.1,false)

def lives (s : Case) : Biography (finiteMind s) := records (s.1,false)

theorem distinctModes : contrast play broad :=
  ⟨1,2,4,fun sub => (by decide : (2 : Nat) ≠ 0) (only sub),
    fun sub => (by decide : (4 : Nat) ≠ 0) (only sub),Or.inl rfl,Or.inl rfl,(by decide : 2 ≠ 4)⟩

theorem alternatives : responseContrast play broad := distinctModes.responses play distinctActual

def visible (s : Case) := s.1 = true

def hidden (n : Nat) (s : Case) := s.2 ≠ n+1

/-- In the same infinite family there is both an available,
nonconstant answer and an infinity of unavailable answers. -/
theorem properPart :
    (∃ k : Inquiry broad Case,
      humanAct play Inquiry.select finiteMind 0 k (true,0) visible ∧
      divineAct play Inquiry.select broad ideas 0 k (true,0) visible) ∧
    ¬ visible (false,0) ∧
    PartI.InfinitelyMany (fun q : Case → Prop =>
      (∃ k : Inquiry broad Case, divineAct play Inquiry.select broad ideas 0 k (true,0) q) ∧
      ¬ ∃ k : Inquiry broad Case, humanAct play Inquiry.select finiteMind 0 k (true,0) q) := by
  have range := rangeOfActs play finiteMind embodied basic alternatives (true,0)
  have reads : PartII.Determines (coreView play finiteMind) visible := by
    intro u v same
    have eq : (finiteMind u).body = (finiteMind v).body := by
      rw [← (II.bodyReport _ ground).1,← (II.bodyReport (finiteMind v) ground).1]
      exact congrArg Prod.fst (congrFun same none)
    rcases u with ⟨_|_,m⟩ <;> rcases v with ⟨_|_,n⟩ <;>
      simp [finiteMind,minds,reader,visible] at eq ⊢
  obtain ⟨k,act⟩ := (range visible).2.mpr ⟨rfl,reads⟩
  have part := (p36 play Inquiry.select finiteMind lives embodied (distinctActual.onTopics play _)
    (inquiries broad Case) basic).2.1
  refine ⟨⟨k,act,part _ _ _ act⟩,Bool.false_ne_true,hidden,fun n => ?_,?_⟩
  · refine ⟨(range _).1.mpr (Nat.zero_ne_add_one _),fun human => ?_⟩
    have same := ((range _).2.mp human).2 (true,0) (true,n+1) rfl
    exact (Eq.mp same (Nat.zero_ne_add_one n)) rfl
  · intro n m equal
    apply Classical.byContradiction
    intro ne
    have yes : hidden m (true,n+1) := fun same => ne (Nat.succ.inj same)
    exact (Eq.mpr (congrFun equal (true,n+1)) yes) rfl

theorem distinctRules :
    ∃ q, humanAct play subject minds 0 () (true,false) q ∧
      divineAct play subject broad ideas 0 () (true,false) q ∧
      ∃ first second : (Option Nat → Claim) → Prop,
        (∀ t, first (coreView play minds t) = q t) ∧
        (∀ t, second (coreView play minds t) = q t) ∧ first ≠ second := by
  obtain ⟨q,act⟩ := completeHere.2 (true,false)
  have shared := act
  rw [completeHere.1] at shared
  have usable : explainedBy (coreView play minds) q := by
    rw [sameAct play subject minds embodied basic] at act
    rw [samePower play minds embodied basic]
    exact act.2
  have absent : ¬ ∀ u, ∃ t, coreView play minds t = u := by
    intro all
    obtain ⟨t,same⟩ := all (fun c => (0,c))
    have zero : (minds t).body = 0 := by
      rw [← (II.bodyReport _ ground).1]
      exact congrArg Prod.fst (congrFun same none)
    exact (II.bodyReport _ ground).2.2.2 (zero.symm ▸ sub)
  refine ⟨q,act,shared,?_⟩
  have notUnique := mt (uniqueInterpretation _ _ usable).mp absent
  rw [Classical.not_forall] at notUnique
  obtain ⟨first,notFirst⟩ := notUnique
  obtain ⟨second,notBoth⟩ := Classical.not_forall.mp notFirst
  obtain ⟨one,notSame⟩ := Classical.not_imp.mp notBoth
  exact ⟨first,second,one,Classical.not_imp.mp notSame⟩

end Ethica.Proofs.V.SelfLoveTests
