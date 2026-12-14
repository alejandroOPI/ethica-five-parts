import Ethica.Proofs.NecessityOfReason
import Ethica.Proofs.Certainty
import Ethica.Proofs.Loss
import Ethica.Proofs.NecessityOfReasonTests
import Ethica.Proofs.CertaintyTests
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.IV

open I II PartII II.LocalKinds II.NecessityOfReason II.Certainty II.Form

variable {X A W Act L D V K U O S : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {l : Mechanism f Act L D}
  {x : X} {k : L} {target : W → V} {b : EvidenceBook i W K}
  {can : (K → Prop) → Prop} {domains : U → W → Prop} {o : Observer i O}
  {report : O → V} {w v : W} {c : III.Scene S}

namespace ReasonTime

def answer (o : Observer i O) (report : O → V) (w : W) :=
  report (o.view (i.idea o.subject) w)

/-- Local access to a rational derivation. An answer is admitted only if
the available evidence does not exclude it. No correctness premise. -/
structure Reading (o : Observer i O) (b : EvidenceBook i W K)
    (can : (K → Prop) → Prop) (domains : U → W → Prop)
    (target : W → V) (report : O → V) (w : W) : Prop where
  fit : FullAccount.Fit b can w
  evidence : ∃ stock, can stock ∧ Origin b stock domains w .reason target ∧
    ∀ z, o.view (i.idea o.subject) w = o.view (i.idea o.subject) z → b.agrees w z stock
  admitted : ¬ b.excluded can (fun z => target z = answer o report w) w

/-- II.41's local truth lemma and II.43. The report survives every
reflection, including when unrelated parts of the view vary by date. -/
theorem Reading.certain (r : Reading o b can domains target report w) (h : Ground f) :
    right o report target w ∧ ¬ doubt o report target w ∧
    ∀ (a : Display o) n, a.knowsAgain (right o report target) n w := by
  obtain ⟨stock,use,route,access⟩ := r.evidence
  have high : Kind.reason ≠ .imagination := by intro eq; cases eq
  have yes : right o report target w := route.unrefuted h r.fit use high r.admitted
  have clear : Profiles.Settled (o.view (i.idea o.subject)) target w :=
    fun z same => route.fixed h high z (access z same)
  refine ⟨yes,?_,fun a n => (reflectionIff a report target n w).mpr ⟨yes,clear⟩⟩
  rintro ⟨z,same,ne⟩
  exact ne (Eq.trans yes (clear z same))

/-- II.44C2 provides a single local rule for all histories. This step
does not require a second rational derivation at the other date. -/
theorem Reading.transfer (r : Reading o b can domains target report w)
    (h : Ground f) (op : Operation p t l)
    (read : ConstitutiveAnswer.expresses t l x k target)
    (same : inputs t l x k w v) :
    required t l x k target v (answer o report w) := by
  obtain ⟨stock,use,route,_⟩ := r.evidence
  obtain ⟨_,_,rule,_,_,_,localRule,table,_,accepted⟩ :=
    timeless h op read r.fit route use
  apply (table v _).mpr
  exact (localRule (Readout t l w) (Readout t l v) same).symm.trans
    ((accepted _).mp r.admitted)

/-- Interpret "insofar as" on a panel of bodily modifications. Each
modification has its own condition on the object's content. It is
available when that condition is known at the indicated depth. -/
def responds (c : III.Scene S) (a : Display o) (target : W → V)
    (test : c.a.Entity → V → Prop) (w : W) (s : S) (depth : c.a.Entity → Nat) :=
  ∀ e, c.activity s e ↔ a.knowsAgain (fun z => test e (target z)) (depth e) w

theorem Reading.events (r : Reading o b can domains target report w)
    (h : Ground f) {a : Display o} {test : c.a.Entity → V → Prop}
    {s : S} {depth : c.a.Entity → Nat} (law : responds c a target test w s depth) (e) :
    c.activity s e ↔ test e (answer o report w) := by
  rw [law e,a.iterated]
  have yes := (a.iterated _ (depth e) w).mp ((r.certain h).2.2 a (depth e))
  constructor
  · intro known
    exact Eq.mpr (congrArg (test e) (yes w rfl)) (known w rfl)
  · intro hit z same
    have eq : answer o report w = target z :=
      (congrArg report same).trans (yes z same)
    exact Eq.mp (congrArg (test e) eq) hit

end ReasonTime

open ReasonTime

/-- IV.62. Compare any two presentations of one object, including past,
present and future. Only the causal inputs of the selected test are
matched. Neither the whole history nor the reflection depths need agree.
III's bodily comparison and parallel scales give the full transition. -/
theorem reasonTime62 (h : Ground f) (op : Operation p t l)
    (read : ConstitutiveAnswer.expresses t l x k target)
    (first : Reading o b can domains target report w)
    (second : Reading o b can domains target report v)
    (same : inputs t l x k w v)
    {a a' : Display o} {test : c.a.Entity → V → Prop}
    {s s' : S} {depth depth' : c.a.Entity → Nat}
    (left : responds c a target test w s depth)
    (rightAct : responds c a' target test v s' depth') :
    required t l x k target v (answer o report w) ∧
    answer o report w = answer o report v ∧
    (∀ (d : Display o) n, d.knowsAgain (right o report target) n w ∧
      d.knowsAgain (right o report target) n v) ∧
    c.activity s = c.activity s' ∧
    c.transition c.a.neutral s = c.transition c.a.neutral s' := by
  have necessary := first.transfer h op read same
  have eq : answer o report w = answer o report v :=
    ((necessaryIff h op read v _).mp necessary).symm.trans (second.certain h).1.symm
  have events : c.activity s = c.activity s' := by
    funext e
    exact propext (by rw [first.events h left,second.events h rightAct,eq])
  have body : c.a.body s = c.a.body s' :=
    Nat.le_antisymm (c.bodyOrder (events ▸ c.sameActivity s'))
      (c.bodyOrder (events ▸ c.sameActivity s))
  have mind := (III.parallelScales c.a.toMeasures s s').2.2.mp body
  refine ⟨necessary,eq,fun d n => ⟨(first.certain h).2.2 d n,(second.certain h).2.2 d n⟩,
    events,?_⟩
  unfold III.Scene.transition
  rw [mind]

end Ethica.Proofs.IV

namespace Ethica.Proofs.IV.ReasonTimeTests

open I II PartII ReasonTime II.DurationKnowledgeTests II.ConstitutiveAnswerTests
open II.NecessityOfReason II.EncounterJudgment
open III.EndeavourTests (good)

/-- An entry classifies the first coordinate while leaving the second
unread. The latter still influences another test on the very same act. -/
def ledger : EvidenceBook ideas World Unit :=
  ⟨fun w _ => ideas.idea (if w.1 then 3 else 8),fun w _ => if w.1 then 3 else 8⟩

def classes (b : Bool) (w : World) := w.1 = b

theorem reading (w : World) :
    Reading observer ledger (alone ()) classes target CertaintyTests.answer w := by
  have fitAt : FullAccount.Fit ledger (alone ()) w :=
    FullAccount.coded ledger _ _ fit.analysis (fun _ => rfl)
  refine ⟨fitAt,⟨fun _ => True,fun _ _ => rfl,?_,?_⟩,?_⟩
  · apply LocalKinds.Origin.prior
    refine .relative target (id : Bool → Bool) (fun v => ⟨v.1,rfl⟩) ?_ ?_
    · intro b s t hs ht
      change (s.1 = true) = (t.1 = true)
      rw [(show s.1 = t.1 from hs.trans ht.symm)]
    · intro b s t hs same
      have eq := congrFun same ⟨(),trivial⟩
      change (if s.1 then 3 else 8 : Nat) = (if t.1 then 3 else 8) at eq
      have bit : s.1 = t.1 := by
        cases h₁ : s.1 <;> cases h₂ : t.1 <;> simp_all
      exact bit.symm.trans hs
  · intro v same _ _
    change (if w.1 then 3 else 8 : Nat) = (if v.1 then 3 else 8)
    have bit := congrArg Prod.fst same
    rw [show w.1 = v.1 from bit]
  · rintro ⟨ks,use,deny⟩
    exact deny w (FullAccount.consulted _ _ _ ground fitAt ks use) rfl

def test (e : Nat) (p : Prop) := e = 2 ∧ p

theorem response (w : World) (tag : Bool) (n : Nat) :
    responds good CertaintyTests.display target test w (w.1,tag) (fun _ => n) := by
  intro e
  rw [Form.Display.iterated]
  have actual : good.activity (w.1,tag) e ↔ test e (target w) := by
    rcases w with ⟨bit,time⟩
    cases bit
    · exact ⟨fun hit => (hit.1 rfl).elim,fun hit => (Bool.false_ne_true hit.2).elim⟩
    · exact ⟨fun hit => ⟨hit,rfl⟩,And.left⟩
  rw [actual]
  refine ⟨fun hit v same => ⟨hit.1,?_⟩,fun known => known w rfl⟩
  have bit := congrArg Prod.fst same
  exact (show w.1 = v.1 from bit).symm.trans hit.2

theorem matched (b : Bool) (n m : Nat) :
    inputs history mechanism 12 false (b,n) (b,m) := by
  rintro _ _ ⟨_,eq⟩ z
  cases eq
  change (∃ a : Act, a = value (b,n) 15 ∧ a false = z) ↔
    (∃ a : Act, a = value (b,m) 15 ∧ a false = z)
  simp only [exists_eq_left]
  exact Iff.rfl

/-- All three tenses relative to an arbitrary reference date. The scene
tags and depths may differ. There is a genuine gain of one unit. -/
theorem allDates (n m : Nat) :
    good.transition good.a.neutral (true,false) = good.transition good.a.neutral (true,true) ∧
    (good.transition good.a.neutral (true,true)).joy = 1 ∧
    required history mechanism 12 false target (true,m) (answer observer CertaintyTests.answer (true,n)) := by
  have result := reasonTime62 ground operation NecessityOfReasonTests.expressed
    (reading (true,n)) (reading (true,m)) (matched true n m)
    (response _ false n) (response _ true m)
  exact ⟨result.2.2.2.2,rfl,result.1⟩

/-- With the same reason, laws, event test and baseline, two fully
certain readings can have unequal force if the relevant causes change. -/
theorem changedInput :
    Reading observer ledger (alone ()) classes target CertaintyTests.answer (true,0) ∧
    Reading observer ledger (alone ()) classes target CertaintyTests.answer (false,1) ∧
    responds good CertaintyTests.display target test (true,0) (true,false) (fun _ => 0) ∧
    responds good CertaintyTests.display target test (false,1) (false,true) (fun _ => 1) ∧
    ¬ inputs history mechanism 12 false (true,0) (false,1) ∧
    good.transition good.a.neutral (true,false) ≠ good.transition good.a.neutral (false,true) := by
  have diff : good.transition good.a.neutral (true,false) ≠
      good.transition good.a.neutral (false,true) :=
    fun eq => Nat.one_ne_zero (congrArg PartIII.Affect.joy eq)
  refine ⟨reading _,reading _,response (true,0) _ _,response (false,1) _ _,fun same => ?_,diff⟩
  exact diff (reasonTime62 ground operation NecessityOfReasonTests.expressed
    (reading (true,0)) (reading (false,1)) same
    (response _ false 0) (response _ true 1)).2.2.2.2

/-- A present-only response. The same true answer is necessary at both
dates, yet the extra temporal condition removes the gain at date one. -/
def datedTest (n : Nat) (e : Nat) (p : Prop) := test e p ∧ n = 0

theorem dateSensitive :
    Reading observer ledger (alone ()) classes target CertaintyTests.answer (true,0) ∧
    Reading observer ledger (alone ()) classes target CertaintyTests.answer (true,1) ∧
    inputs history mechanism 12 false (true,0) (true,1) ∧
    required history mechanism 12 false target (true,1)
      (answer observer CertaintyTests.answer (true,0)) ∧
    responds good CertaintyTests.display target (datedTest 0) (true,0) (true,false) (fun _ => 0) ∧
    responds good CertaintyTests.display target (datedTest 1) (true,1) (false,true) (fun _ => 1) ∧
    good.transition good.a.neutral (true,false) ≠ good.transition good.a.neutral (false,true) := by
  refine ⟨reading _,reading _,matched _ _ _,(allDates 0 1).2.2,?_,?_,fun eq =>
    Nat.one_ne_zero (congrArg PartIII.Affect.joy eq)⟩
  · intro e
    simpa only [datedTest,and_true] using response (true,0) false 0 e
  · intro e
    rw [Form.Display.iterated]
    exact ⟨fun hit => (hit.1 rfl).elim,fun known => (Nat.one_ne_zero (known _ rfl).2).elim⟩

end Ethica.Proofs.IV.ReasonTimeTests
