import Ethica.Proofs.ImaginedAffection
import Ethica.Proofs.Imitation

namespace Ethica.Proofs.III

open I II PartII PartIII Affect Imagery ImaginedAffection BodilyDispositions

variable {X A W O F : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {r : CausalAccount f} {d : Trials o Nat} {j n : Nat} {x y u e : X}
  {excludes : X → X → Prop} {mark : F → X} {inhibit : F → Prop}

namespace FellowFeeling

/-- Each movement can have several alternative rules. One rule
can require some signs to be present and others absent. A rule
book describes the body's possible responses before any particular
image is selected. The resulting signs of joy and pain are not
fields of the book. -/
structure Constitution (F : Type) where
  body : Disposition F
  rule : body.a.Entity → (F → Prop) → (F → Prop) → Prop
  realizes : ∀ input a, body.available input a ↔
    ∃ need block, rule a need block ∧
      (∀ k, need k → input k) ∧ (∀ k, block k → ¬ input k)

namespace Constitution

variable (p q : Constitution F)

/-- Match movements with movements whose rules are at most as
demanding. The map is independent of the question and of whether
the particular movement is ever made. -/
def simulates :=
  ∃ send : p.body.a.Entity → q.body.a.Entity, Function.Injective send ∧
    ∀ a need block, p.rule a need block → ∃ pos neg, q.rule (send a) pos neg ∧
      (∀ k, pos k → need k) ∧ (∀ k, neg k → block k)

def alike := p.simulates q ∧ q.simulates p

def tests (k : F) :=
  ∃ a need block, p.rule a need block ∧ (need k ∨ block k)

theorem transfer (matched : p.simulates q) (input : F → Prop) :
    EmbedsEvents (p.body.available input) (q.body.available input) := by
  obtain ⟨send,inj,forward⟩ := matched
  refine ⟨send,?_,fun _ _ _ _ same => inj same⟩
  intro a yes
  obtain ⟨need,block,rule,on,off⟩ := (p.realizes input a).mp yes
  obtain ⟨pos,neg,ok,left,right⟩ := forward a need block rule
  exact (q.realizes input _).mpr
    ⟨pos,neg,ok,fun k mem => on k (left k mem),fun k mem => off k (right k mem)⟩

theorem similar (matchRules : p.alike q) : p.body.similar q.body :=
  fun input => ⟨p.transfer q matchRules.1 input,q.transfer p matchRules.2 input⟩

theorem limited {a b : F → Prop} (same : ∀ k, p.tests k → (a k ↔ b k)) :
    p.body.number a = p.body.number b := by
  have eq : p.body.available a = p.body.available b := by
    funext z
    apply propext
    rw [p.realizes,p.realizes]
    constructor
    · rintro ⟨pos,neg,law,on,off⟩
      exact ⟨pos,neg,law,fun k h => (same k ⟨_,_,_,law,.inl h⟩).mp (on k h),
        fun k h => mt (same k ⟨_,_,_,law,.inr h⟩).mpr (off k h)⟩
    rintro ⟨pos,neg,law,on,off⟩
    exact ⟨pos,neg,law,fun k h => (same k ⟨_,_,_,law,.inl h⟩).mpr (on k h),
      fun k h => mt (same k ⟨_,_,_,law,.inr h⟩).mp (off k h)⟩
  have left : Capacity (p.body.available a) (p.body.number a) := p.body.a.countBody _
  have right : Capacity (p.body.available b) (p.body.number b) := p.body.a.countBody _
  rw [eq] at left
  exact Nat.le_antisymm (right.2 _ left.1) (left.2 _ right.1)

end Constitution

/-- The represented signs belong to the external affection u.
The signs received by the observer are read from current bodily
affections whose ideas the observer perceives. -/
def shown (f : Frame X A W) (mark : F → X) (u : X) (k : F) := Involves f u (mark k)

def received (d : Trials o Nat) (n : Nat) (mark : F → X) (inhibit : F → Prop) (k : F) :=
  ¬ inhibit k ∧ ∃ z, d.event n o.subject z ∧ (d.during n).sees (i.idea z) ∧
    Involves f z (mark k)

/-- At the encounter the impact itself involves the other's
affection. Only recall uses tests of earlier requirements.
II.16 then transfers the other's content through that affection. -/
theorem bothBodies (h : Ground f) (reg : d.Registered r o.subject)
    (other : contact d.event r d.date j x y u)
    (image : presents d o.subject (signature i) excludes j e n u)
    (detect : j < n → DetectsEarlier d o.subject n) :
    ∃ z, Actual d r o.subject n z ∧ IncludesNature f z u ∧
      (∀ k, Content f x k → Content f z k) ∧
      (∀ k, Content f o.subject k → Content f z k) := by
  obtain ⟨z,act,included⟩ := involving d h reg image detect
  have first := (II.p16 h.cognition (physical d.event r d.date j) other).1
  exact ⟨z,act,included,fun k key => included.2 k (first.2 _ key),act.nature.2⟩

/-- The stronger attribution is available given a finite analysis
of the current events. Nothing about the viewer's response enters. -/
theorem tracedBodies (h : Ground f) (reg : d.Registered r o.subject)
    (other : contact d.event r d.date j x y u)
    (image : presents d o.subject (signature i) excludes j e n u)
    (detect : j < n → DetectsEarlier d o.subject n)
    (analysis : FiniteAnalysis f (d.event n o.subject)) :
    ∃ z, Actual d r o.subject n z ∧ IncludesNature f z u ∧ Path f.cause u z ∧
      (∀ k, Content f x k → Content f z k) ∧
      (∀ k, Content f o.subject k → Content f z k) := by
  obtain ⟨z,act,source,external,own⟩ := bothBodies h reg other image detect
  have order : IdeaOrder f i (i.idea u) (i.idea z) := by
    simpa only [IdeaOrder,i.faithful] using source.1
  have path := (recover h i (narrowAnalysis analysis (by rintro _ rfl; exact act.event)) order).2
  exact ⟨z,act,source,path,external,own⟩

/-- A sign on the observer's side can contaminate the image.
The displayed affection u can itself be registered on both bodies.
For other events exclude rival sources of the consulted marks. -/
def separate (d : Trials o Nat) (n : Nat) (p : Constitution F) (mark : F → X) (u : X) :=
  ∀ k, p.tests k → ∀ z, d.event n o.subject z → z ≠ u →
    mark k ≠ z ∧ ∀ v, f.needs z v → v ≠ u → ¬ Involves f v (mark k)

theorem clean {p : Constitution F} (safe : separate d n p mark u)
    (k : F) (tested : p.tests k) :
    received d n mark inhibit k → shown f mark u k := by
  rintro ⟨_,z,ev,_,trace⟩
  by_cases shared : z = u
  · exact shared ▸ trace
  obtain ⟨ne,other⟩ := safe k tested z ev shared
  cases trace with
  | self => exact (ne rfl).elim
  | @via _ v _ req tail =>
    by_cases eq : v = u
    · exact eq ▸ tail
    exact (other v req eq tail).elim

/-- Even on an accurate reading of the marks, an earlier attitude
can inhibit a sign. Only the signs actually found and consulted
are needed. -/
theorem intact {p : Constitution F} {z : X} (act : Actual d r o.subject n z)
    (source : IncludesNature f z u) (safe : separate d n p mark u) :
    (∀ k, p.tests k → (received d n mark inhibit k ↔ shown f mark u k)) ↔
      ∀ k, p.tests k → shown f mark u k → ¬ inhibit k :=
  ⟨fun ok k tested yes => ((ok k tested).mpr yes).1,
   fun free k tested => ⟨clean safe k tested,
    fun yes => ⟨free _ tested yes,z,act.event,act.seen,.via source.1 yes⟩⟩⟩

/-- The observer may be right about the signal while wrong about
what the pictured person can do with it. -/
def echoes (own pictured : Affect) :=
  (seeks own ↔ seeks pictured) ∧ (avoids own ↔ avoids pictured) ∧
    (0 < own.joy ↔ 0 < pictured.joy) ∧ (0 < own.pain ↔ 0 < pictured.pain)

theorem echo {p q : Constitution F} (like : p.alike q)
    {input source : F → Prop} (same : ∀ k, p.tests k → (input k ↔ source k)) :
    echoes (p.body.change input) (q.body.change source) := by
  have paired := p.body.sameNumber _ (p.similar _ like)
  have here := (p.limited same).trans (paired source)
  have base := paired (fun _ => False)
  obtain ⟨up,down,joy,pain⟩ := p.body.direction input
  obtain ⟨up',down',joy',pain'⟩ := q.body.direction source
  rw [base,here] at up down
  exact ⟨up.trans up'.symm,down.trans down'.symm,
    joy.trans ((up.trans up'.symm).trans joy'.symm),
    pain.trans ((down.trans down'.symm).trans pain'.symm)⟩

/-- Consult only the marks on z. This removes the possibility
that a second observation of the original feeling does all the work. -/
def onCarrier (f : Frame X A W) (mark : F → X) (inhibit : F → Prop) (z : X) (k : F) :=
  ¬ inhibit k ∧ Involves f z (mark k)

theorem single {p : Constitution F} {z : X} (act : Actual d r o.subject n z)
    (inc : IncludesNature f z u)
    (same : ∀ k, p.tests k → (received d n mark inhibit k ↔ shown f mark u k)) :
    ∀ k, p.tests k → (onCarrier f mark inhibit z k ↔ shown f mark u k) := by
  intro k consult
  refine ⟨fun sign => (same k consult).mp ⟨sign.1,z,act.event,act.seen,sign.2⟩,?_⟩
  exact fun yes => ⟨((same k consult).mpr yes).1,.via inc.1 yes⟩

/-- The other person's role in producing the feeling gives presence
at the encounter. For a registered impression to present that person
we need exactly a conceptual requirement, retained marks and no veto.
The person need not be an input to the rule for this impression. -/
theorem personIff {q : X} (h : Ground f) (reg : d.Registered r o.subject)
    (other : contact d.event r d.date j x y u) (face : d.event j o.subject q)
    (later : j ≤ n) :
    presents d o.subject (signature i) excludes j q n x ↔
      f.needs q x ∧ ¬ veto d o.subject excludes n x ∧
      (j < n → covered d o.subject (signature i) q n) := by
  constructor
  · intro person
    have clear : ¬ veto d o.subject excludes n x := fun stop => defeated d h reg stop person
    obtain ⟨_,_,_,_,inc,_,_,kept,_⟩ := person
    refine ⟨inc.1,clear,?_⟩
    intro _ k key
    obtain ⟨z,ev,_,mark⟩ := kept k key
    exact ⟨z,ev,mark⟩
  rintro ⟨need,clear,cover⟩
  obtain ⟨_,_,row,rule,own,_,used⟩ := other
  have order : IdeaOrder f i (i.idea x) (i.idea q) := by
    simpa only [IdeaOrder,i.faithful] using need
  obtain ⟨test,yes⟩ := hasTest i x
  refine ⟨later,face,d.represented h reg j q face,r.present _ _ _ (used _ own),
    natureOfNeed need,order,⟨test,x,order,yes⟩,?_,?_⟩
  · intro k key
    rcases Nat.eq_or_lt_of_le later with eq|lt
    · subst n
      exact ⟨q,face,d.represented h reg j q face,key⟩
    obtain ⟨z,ev,mark⟩ := cover lt k key
    exact ⟨z,ev,d.represented h reg n z ev,mark⟩
  rintro ⟨z,ev,_,against⟩
  exact clear ⟨z,ev,against⟩

end FellowFeeling

open FellowFeeling

/-- III.27 for joy and sadness. The impression q presenting the person
is either the impact e or the feeling u itself, when registered on
both bodies. No unrelated portrait can serve as evidence. The impact
requires contact with the feeling. II.16 traces the content of both
bodies through it. The match of dispositions concerns the pictured
person, with a separate comparison for the actual person. -/
theorem p27 {q : X} (h : Ground f) (reg : d.Registered r o.subject)
    (other : contact d.event r d.date j x y u)
    (hit : contact d.event r d.date j o.subject u e)
    (identify : (q = e ∧ f.needs e x) ∨ (q = u ∧ d.event j o.subject u))
    (later : j ≤ n) (clear : ¬ veto d o.subject excludes n u)
    (unopposed : ¬ veto d o.subject excludes n x)
    (cover : j < n → covered d o.subject (signature i) e n ∧
      covered d o.subject (signature i) q n)
    (detect : j < n → DetectsEarlier d o.subject n)
    (bodies : X → Constitution F) (pictured : Constitution F)
    (like : (bodies o.subject).alike pictured)
    (safe : separate d n (bodies o.subject) mark u)
    (neutral : ∀ k, (bodies o.subject).tests k → shown f mark u k → ¬ inhibit k) :
    presents d o.subject (signature i) excludes j q n x ∧
    presents d o.subject (signature i) excludes j e n u ∧
    ∃ z, Actual d r o.subject n z ∧ IncludesNature f z u ∧
      (∀ k, Content f x k → Content f z k) ∧
      (∀ k, Content f o.subject k → Content f z k) ∧
      (∀ k, (bodies o.subject).tests k →
        (FellowFeeling.received d n mark inhibit k ↔ shown f mark u k)) ∧
      echoes ((bodies o.subject).body.change (FellowFeeling.received d n mark inhibit))
        (pictured.body.change (shown f mark u)) ∧
      echoes ((bodies o.subject).body.change (onCarrier f mark inhibit z))
        (pictured.body.change (shown f mark u)) ∧
      ((bodies o.subject).alike (bodies x) → echoes
        ((bodies o.subject).body.change (FellowFeeling.received d n mark inhibit))
        ((bodies x).body.change (shown f mark u))) := by
  have identified : d.event j o.subject q ∧ f.needs q x := by
    rcases identify with ⟨rfl,need⟩ | ⟨rfl,face⟩
    · exact ⟨hit.1,need⟩
    · exact ⟨face,(II.p16 h.cognition (physical d.event r d.date j) other).1.1⟩
  obtain ⟨face,recognize⟩ := identified
  have person := (personIff h reg other face later (excludes := excludes)).mpr
    ⟨recognize,unopposed,fun lt => (cover lt).2⟩
  have signs : covered d o.subject (signature i) e n := by
    rcases Nat.eq_or_lt_of_le later with eq|lt
    · subst n
      exact fun _ key => ⟨e,hit.1,key⟩
    exact (cover lt).1
  have image := (marksIff d h reg hit later clear).mpr signs
  obtain ⟨z,act,source,external,own⟩ := bothBodies h reg other image detect
  have same := (intact act source safe).mpr neutral
  exact ⟨person,image,z,act,source,external,own,same,echo like same,
    echo like (single act source same),fun actual => echo actual same⟩

end Ethica.Proofs.III
