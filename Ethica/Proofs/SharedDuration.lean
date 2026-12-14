import Ethica.Proofs.ExternalDestruction
import Ethica.Proofs.ExternalDuration

namespace Ethica.Proofs.IV.HumanLimits
open I II III III.ExternalDestruction

variable {X A W Act K V : Type} {f : Frame X A W}
  {q : Scope f Nat} {p : Production f} {t : History f W Act} {m : Mechanism f Act K V}
  {x y : X} {w v : W} {now later : Nat}

/-- Compare the whole answer of the individual, including
answers that do not contribute to its own preservation. -/
abbrev answers (t : History f W Act) (m : Mechanism f Act K V) (x : X) (w : W) :=
  Readout t m w x

/-- Even the end of this life would have to be intelligible
from its nature alone. This is only a necessary condition on
having no passive changes. -/
def alone {N : Type} (q : Scope f Nat) (nature : X → W → N) (x : X) :=
  ∀ w n l, n ≤ l → Loss q x w n l → AccountsFor q nature x w n l (fun _ => False)

/-- Equality of every answer carries the act itself across histories. -/
theorem sameAct (h : Ground f) (op : Operation p t m) {w v : W}
    (same : answers t m x w = answers t m x v) {a : Act} (act : t.acts w x a) :
    t.acts v x a := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨b,active,only⟩ := (all v x).2
  have eq : a = b := by
    apply op.separate
    intro k
    have yes : answers t m x w k (m.test a k) := ⟨a,act,rfl⟩
    rw [same] at yes
    obtain ⟨u,on,key⟩ := yes
    exact key.symm.trans (congrArg (fun z => m.test z k) (only u on))
  subst b
  exact active.1

/-- Read the subject together with selected other agents. Use I.33's
record of observed tests. No schedule is included in the record. -/
def jointReport (t : History f W Act) (m : Mechanism f Act K V) (x : X) (others : X → Prop) :=
  I.record t m (fun j => j.1 = x ∨ others j.1)

theorem jointIff {others : X → Prop} :
    jointReport t m x others w = jointReport t m x others v ↔
      answers t m x w = answers t m x v ∧
      ∀ y, others y → answers t m y w = answers t m y v := by
  constructor
  · intro eq
    have atActor (a) (key : a = x ∨ others a) : answers t m a w = answers t m a v := by
      funext k z
      have same := congrFun (congrFun (congrFun eq a) k) z
      change ((a = x ∨ others a) ∧ Readout t m w a k z) =
        ((a = x ∨ others a) ∧ Readout t m v a k z) at same
      simpa only [key,true_and] using same
    exact ⟨atActor _ (.inl rfl),fun y hit => atActor y (.inr hit)⟩
  rintro ⟨own,other⟩
  funext y k z
  apply propext
  apply and_congr_right
  rintro (rfl|hit)
  · exact (congrFun (congrFun own k) z).to_iff
  · exact (congrFun (congrFun (other y hit) k) z).to_iff

/-- A single observable act encoding a lifetime would settle
even the end of life from that individual's answers alone. -/
theorem aloneOfReading (h : Ground f) (op : Operation p t m)
    (read : DurationKnowledge.reads t q x) : alone q (answers t m) x := by
  obtain ⟨decode,record⟩ := read
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  intro u n l _ loss v _ same _ yes
  obtain ⟨a,does,_⟩ := (all u x).2
  have again := sameAct h op same does.1
  exact loss.2 (Eq.mpr (congrFun ((record u a does.1).trans (record v a again).symm) l) yes)

/-- A complete joint reading of duration accounts in particular
for each loss in the sense of III.4. -/
theorem accounts {others : X → Prop}
    (schedule : KnowsDuration q (jointReport t m x others) x w) (loss : Loss q x w now later) :
    AccountsFor q (answers t m) x w now later others :=
  fun v _ same rest here => loss.2 ((schedule v (jointIff.mpr ⟨same,rest⟩) later).mpr here)

/-- Among lives sharing a starting date, explaining each later
loss and determining the whole subsequent schedule are equivalent.
The explanation is required at each possible loss, in both lives. -/
theorem accountsIff (others : X → Prop) (now : Nat) :
    (∀ w n, now ≤ n → Loss q x w now n →
      AccountsFor q (answers t m) x w now n others) ↔
    ∀ w v, q.present x w now → q.present x v now →
      jointReport t m x others w = jointReport t m x others v →
      ∀ n, now ≤ n → (q.present x w n ↔ q.present x v n) := by
  constructor
  · intro explain w v first second agree n le
    obtain ⟨own,rest⟩ := jointIff.mp agree
    constructor
    · intro yes
      exact Classical.byContradiction fun no =>
        explain v n le ⟨second,no⟩ w first own.symm (fun z hit => (rest z hit).symm) yes
    · intro yes
      exact Classical.byContradiction fun no =>
        explain w n le ⟨first,no⟩ v second own rest yes
  intro all w n le loss v here same rest yes
  exact loss.2 ((all w v loss.1 here (jointIff.mpr ⟨same,rest⟩) n le).mpr yes)

/-- A differing answer requires a differing input and a whole
regress of variation. It cannot pass through any actor whose
answers are unchanged, even at a different test. -/
theorem changingChain (h : Ground f) (op : Operation p t m)
    (diff : answers t m y w ≠ answers t m y v) :
    ¬ SameInputs t m w v y ∧
      ∃ c : Nat → X × K, (c 0).1 = y ∧ ∀ n, m.uses (c (n+1)) (c n) ∧
        Varies t m w v (c n) ∧ answers t m (c n).1 w ≠ answers t m (c n).1 v := by
  obtain ⟨_,rt,all⟩ := I.totalOperation h p op
  have source := (rt.1.2 _ (t.divine w).1).trans (rt.1.2 _ (t.divine v).1).symm
  have someTest : ∃ k, Varies t m w v (y,k) := by
    apply Classical.byContradiction
    intro none
    exact diff (funext fun k => funext fun z => propext
      ((Classical.byContradiction fun bad => none ⟨k,bad⟩ :
        ∀ a, Readout t m w y k a ↔ Readout t m v y k a) z))
  obtain ⟨k,test⟩ := someTest
  obtain ⟨c,start,steps⟩ := traceFrom op.law source all test
  refine ⟨?_,c,congrArg Prod.fst start,fun n => ⟨(steps n).1,(steps n).2,?_⟩⟩
  · intro same
    have edge := (steps 0).1
    rw [start] at edge
    exact (steps 1).2 (same k _ _ edge)
  · intro eq
    exact (steps n).2 (fun z => (congrFun (congrFun eq (c n).2) z).to_iff)

/-- The first actor belongs to the proposed explanation. Every
actor on the resulting chain avoids the designated fixed set. -/
def apartTrace (t : History f W Act) (m : Mechanism f Act K V) (w v : W)
    (others fixed : X → Prop) :=
  ∃ y, others y ∧ ¬ SameInputs t m w v y ∧
    ∃ c : Nat → X × K, (c 0).1 = y ∧ ∀ n, m.uses (c (n+1)) (c n) ∧
      Varies t m w v (c n) ∧ ¬ fixed (c n).1

theorem needsTrace (h : Ground f) (op : Operation p t m) {others fixed : X → Prop}
    (enough : AccountsFor q (answers t m) x w now later others)
    (first : q.present x v now) (last : q.present x v later)
    (same : answers t m x w = answers t m x v)
    (stable : ∀ a, fixed a → answers t m a w = answers t m a v) :
    apartTrace t m w v others fixed := by
  have someChange : ∃ y, others y ∧ answers t m y w ≠ answers t m y v := by
    apply Classical.byContradiction
    intro none
    exact enough v first same (fun a key => Classical.byContradiction fun diff =>
      none ⟨a,key,diff⟩) last
  obtain ⟨y,key,diff⟩ := someChange
  obtain ⟨inputs,c,start,path⟩ := changingChain h op diff
  exact ⟨y,key,inputs,c,start,fun n => ⟨(path n).1,(path n).2.1,
    fun held => (path n).2.2 (stable _ held)⟩⟩

/-- With the IV.4 reading of nature as the answers of an act,
III.4 keeps both the subject and a supplier fixed. Any sufficient
explanation of this loss must reach a changing chain avoiding both.
One comparison works for every proposed set of additional agents. -/
theorem outsideBoth (h : Ground f) (op : Operation p t m) (laws : DatedLaws q)
    (live : LiveAt q w now) (finite : ¬ Substance f x)
    (loss : Loss q x w now later) (le : now ≤ later)
    (step : ∀ z, Link q z x → q.present z w now →
      renews q (answers t m) x z w now) :
    ¬ DurationKnowledge.reads t q x ∧
    ∃ z v, Link q z x ∧ q.present z w now ∧ q.present z v later ∧
      q.present x v later ∧ answers t m x w = answers t m x v ∧
      answers t m z w = answers t m z v ∧
      ∀ others, AccountsFor q (answers t m) x w now later others →
        apartTrace t m w v others (fun a => a = x ∨ a = z) := by
  obtain ⟨⟨z,v,edge,on,_,_,same,fixed,early,late,alive,_⟩,_⟩ :=
    III.p4 h laws live finite loss le step
  have first := laws.transmits _ _ edge.2.2.1 _ _ early
  refine ⟨fun read => aloneOfReading h op read w now later le loss v first same
    (fun _ no => no.elim) alive,z,v,edge,on,late,alive,same,fixed,fun _ enough =>
      needsTrace h op enough first alive same ?_⟩
  rintro _ (rfl|rfl)
  · exact same
  · exact fixed

end Ethica.Proofs.IV.HumanLimits
