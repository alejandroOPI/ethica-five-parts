import Ethica.Proofs.Comparative
import Ethica.Proofs.ExternalDestruction

namespace Ethica.Proofs.IV.ExternalAscent

open I II III.ExternalDestruction PartIII

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {nature : X → W → N} {world : World X} {r : PowerOrder X}
  {singular : X → Prop} {x : X} {a : Nat → X}

/-- The selected elements are external to the original individual.
Each has an actual dated exercise against the preceding element of
the full chain, which may have been skipped in the selection. -/
def externalStep (q : Scope f Nat) (nature : X → W → N) (world : World X)
    (x : X) (a : Nat → X) (k : Nat) :=
  ¬ world.internalTo (a (k+1)) x ∧
  world.canDestroy (a (k+1)) (a k) ∧
  ∃ w now later e, now < later ∧ q.present (a (k+1)) w now ∧
    Link q (a (k+1)) e ∧ q.present e w now ∧ Loss q (a k) w now later ∧
    ¬ intrinsic q nature (a k) w now (a (k+1))

/-- III.5 prevents both members of any adjacent pair from being
parts of a common subject, even a third one. -/
theorem eitherOutside (apart : E3P5 world)
    (step : ∀ n, world.canDestroy (a (n+1)) (a n)) (z : X) (n : Nat) :
    ¬ world.internalTo (a n) z ∨ ¬ world.internalTo (a (n+1)) z := by
  by_cases first : world.internalTo (a n) z
  · exact .inr fun second => apart _ _ (step n) ⟨z,second,first⟩
  exact .inl first

/-- Keep one element from each pair following the initial element.
This is a subsequence in the power order, not necessarily a new
chain of destructive moves. -/
theorem select (up : Ascent r singular x a) (pick : Nat → Nat)
    (bound : ∀ n, 2*n ≤ pick n ∧ pick n ≤ 2*n+1) :
    ∃ b, Ascent r singular x b ∧
      (∀ n, b (n+1) = a (pick n+1)) ∧ ∀ n, r.less (a n) (b (n+1)) := by
  let idx : Nat → Nat := fun k => match k with
    | 0 => 0
    | n+1 => pick n + 1
  have inc (i j) (lt : i < j) : idx i < idx j := by
    cases i with
    | zero => cases j <;> simp_all [idx]
    | succ m =>
      cases j with
      | zero => omega
      | succ n =>
        have one := bound m
        have two := bound n
        simp only [idx]
        omega
  refine ⟨fun n => a (idx n),
    ⟨up.start,fun _ => up.members _,fun i j lt => up.increasing _ _ (inc i j lt),?_,
      fun n => up.above (pick n)⟩,fun _ => rfl,?_⟩
  · intro i j eq
    have same := up.distinct _ _ eq
    rcases Nat.lt_trichotomy i j with lt|yes|gt
    · exact (Nat.ne_of_lt (inc i j lt) same).elim
    · exact yes
    exact (Nat.ne_of_lt (inc j i gt) same.symm).elim
  intro n
  exact up.increasing n (pick n+1) (by have := bound n; omega)

/-- IV.3 with the destructive axiom and III.4–5's account of that
capacity. The original person's own constituents need not be finite
or individually weaker. There are cofinally many outsiders. -/
theorem outsiders (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (exercise : Exercise q nature world)
    (ax : Destructive r singular world.canDestroy) (person : singular x) :
    ∃ a b, ∃ pick : Nat → Nat, Ascent r singular x a ∧ Ascent r singular x b ∧
      (∀ n, world.canDestroy (a (n+1)) (a n)) ∧
      ∀ n, 2*n ≤ pick n ∧ pick n ≤ 2*n+1 ∧ b (n+1) = a (pick n+1) ∧
        r.less (a n) (b (n+1)) ∧ externalStep q nature world x a (pick n) := by
  obtain ⟨a,up,step⟩ :=
    (IV.p3 r singular (strongerOfDestructive _ _ ax) x person).2.2 _ ax
  have apart := (III.p5 h laws live exercise).2
  have pair (n : Nat) : ∃ k, (2*n ≤ k ∧ k ≤ 2*n+1) ∧ ¬ world.internalTo (a (k+1)) x := by
    rcases eitherOutside apart step x (2*n+1) with first|second
    · exact ⟨2*n,by omega,first⟩
    exact ⟨2*n+1,by omega,second⟩
  let pick := fun n => Classical.choose (pair n)
  have bounds (n) : 2*n ≤ pick n ∧ pick n ≤ 2*n+1 := (Classical.choose_spec (pair n)).1
  obtain ⟨b,higher,record,beyond⟩ := select up pick bounds
  refine ⟨a,b,pick,up,higher,step,fun n =>
    ⟨(bounds n).1,(bounds n).2,record n,beyond n,(Classical.choose_spec (pair n)).2,
      step (pick n),?_⟩⟩
  obtain ⟨w,start,finish,e,lt,mode,here,source,cause,cut,renew,_⟩ :=
    exercise.witness _ _ (step (pick n))
  have hit := laws.transmits _ _ cause.2.2.1 _ _ source
  have loss : Loss q (a (pick n)) w start finish :=
    ⟨here,(cutsIff h laws (fun v => live v finish) mode).mp cut _ rfl here hit⟩
  exact ⟨w,start,finish,e,lt,source,cause,hit,loss,
    (III.p4 h laws (live w start) mode.1 loss (Nat.le_of_lt lt) (renew w)).2 _ _ source cause cut⟩

end Ethica.Proofs.IV.ExternalAscent
