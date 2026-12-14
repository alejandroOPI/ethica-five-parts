import Ethica.Proofs.ActualEssence
import Ethica.Proofs.LastingEffort
import Ethica.Proofs.KnowingIdeas
import Ethica.Proofs.OriginOfAction

namespace Ethica.Proofs.III

open I II PartII PartIII ActualEssence Sustaining OriginOfAction

variable {X A W N Act K V O D B : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y body e : X} {w : W} {n : Nat} {nature : X → W → N} {world : World X}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act K V}
  {out : Output X K V} {k : K} {i : Ideas f} {o : Observer i O} {r : CausalAccount f}

namespace AwareEffort

/-- What III.7 and III.8 require at every possible start of
the exercise. No information about assailants is involved. -/
structure ReturnLaws (q : Scope f Nat) (nature : X → W → N)
    (out : Output X K V) (x : X) (members : X → Prop) : Prop where
  dates : DatedLaws q
  supply : supplied q members
  lossOfSupply : Sustaining.withdrawal q members x
  register : ∀ y, feeds q x y → ∃ k, ∀ v, out x k v = some y
  step : ∀ w, q.present x w 0 → ∀ z, members z → Link q z x → q.present z w 0 →
    ExternalDestruction.renews q nature x z w 0
  interval : ∀ v n j, n ≤ j → q.present x v 0 → q.present x v j → q.present x v n

/-- The larger setting used for comparisons involving possible
destruction, the absence of a mode, or nonreturning outputs. -/
structure Laws (q : Scope f Nat) (nature : X → W → N) (world : World X)
    (out : Output X K V) (x : X) (members : X → Prop) : Prop where
  dates : DatedLaws q
  live : ∀ v j, LiveAt q v j
  attack : ExternalDestruction.Exercise q nature world
  supply : supplied q members
  needed : indispensable q members x
  own : members x
  register : ∀ y, Link q x y → ∃ k, ∀ v, out x k v = some y
  mode : ModeWithGap q x
  step : ∀ w, q.present x w 0 → ∀ z, Link q z x → q.present z w 0 →
    ExternalDestruction.renews q nature x z w 0
  earlier : ∀ v n j, n ≤ j → q.present x v j → q.present x v n

theorem Laws.returning {members : X → Prop} (law : Laws q nature world out x members) :
    ReturnLaws q nature out x members :=
  ⟨law.dates,law.supply,law.needed.withdrawal law.supply law.own,fun y path => law.register y path.1,
   fun w on z _ => law.step w on z,fun v n j le _ => law.earlier v n j le⟩

/-- This is a standing route, specified without its actual answer. -/
def route (q : Scope f Nat) (out : Output X K V) (x y : X) (k : K) :=
  feeds q x y ∧ ∀ v, out x k v = some y

/-- A present exercise, measured by the responses of the unique
actual act. The named response reaches a present recipient. -/
def exercise (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K V)
    (out : Output X K V) (x y : X) (k : K) (w : W) (n : Nat) :=
  q.present x w n ∧ q.present y w n ∧
  ∃ a, t.acts w x a ∧ (∀ b, t.acts w x b → b = a) ∧
    striving q t m out x w = marks m out (feeds q x) x a ∧
    striving q t m out x w y k (m.test a k)

/-- The same route works at arbitrarily long finite horizons,
with the same nature of the agent and of a returning supplier.
No equality of answers between histories is built in. -/
def indefinite (q : Scope f Nat) (nature : X → W → N) (t : History f W Act)
    (m : Mechanism f Act K V) (out : Output X K V) (x y : X) (k : K) (w : W) :=
  exercise q t m out x y k w 0 ∧
  ∃ u, Path (Link q) x u ∧ Link q u x ∧
    ∀ j, ∃ v, nature x w = nature x v ∧ nature u w = nature u v ∧
      ∀ n, n ≤ j → q.present u v n ∧ exercise q t m out x y k v n

variable {members : X → Prop}

theorem onRoute (h : Ground f) (op : Operation p t m)
    (law : ReturnLaws q nature out x members) (via : route q out x y k)
    (here : q.present x w 0) : indefinite q nature t m out x y k w := by
  have active (v j) (alive : q.present x v j) : exercise q t m out x y k v j := by
    obtain ⟨_,a,act,only,measure,_⟩ := III.p7 h op law.dates
      law.supply law.lossOfSupply out law.register alive
    refine ⟨alive,law.dates.transmits _ _ via.1.1.2.2.1 _ _ alive,a,act,only,measure,?_⟩
    rw [measure]
    exact ⟨via.1,via.2 _,rfl⟩
  obtain ⟨u,path,back,repeatable,_⟩ := III.p8 law.dates law.supply law.lossOfSupply here
    (law.step _ here) law.interval
  refine ⟨active _ _ here,u,path,back,fun j => ?_⟩
  obtain ⟨v,one,two,all⟩ := repeatable j
  exact ⟨v,one,two,fun n le => ⟨(all n le).2,active _ _ (all n le).1⟩⟩

theorem hasRoute (law : ReturnLaws q nature out x members) : ∃ y k, route q out x y k := by
  obtain ⟨y,edge,back⟩ := contributesOfWithdrawal law.supply law.lossOfSupply
  obtain ⟨k,key⟩ := law.register y ⟨edge,back⟩
  exact ⟨y,k,⟨edge,back⟩,key⟩

/-- Awareness is evaluated over *all* indistinguishable histories,
even ones without this mind. Existence of a particular exercise
does not come from restricting the domain of alternatives. -/
def conscious (q : Scope f Nat) (nature : X → W → N) (t : History f W Act)
    (m : Mechanism f Act K V) (out : Output X K V) (x : X) (signal : W → B) (w : W) :=
  ∃ y k, route q out x y k ∧
    Knows (fun u v => signal u = signal v) (indefinite q nature t m out x y k) w

/-- The relevant fact is presence in the calendar of this
exercise at zero. An undated occurrence needs a separate bridge. -/
theorem consciousIff (h : Ground f) (op : Operation p t m)
    (law : ReturnLaws q nature out x members) (signal : W → B) (w : W) :
    conscious q nature t m out x signal w ↔
      Knows (fun u v => signal u = signal v) (fun v => q.present x v 0) w := by
  constructor
  · exact fun ⟨_,_,_,all⟩ v same => (all v same).1.1
  · intro known
    obtain ⟨y,k,via⟩ := hasRoute law
    exact ⟨y,k,via,fun v eq => onRoute h op law via (known v eq)⟩

theorem selfIff (h : Ground f) (op : Operation p t m)
    (law : ReturnLaws q nature out (i.idea body) members)
    (sync : ∀ v, q.present (i.idea body) v 0 ↔ f.holds v (i.idea body))
    (signal : W → B) (w : W) :
    conscious q nature t m out (i.idea body) signal w ↔
      SelfAccess.knowsSelf i body signal w := by
  rw [consciousIff h op law]
  exact ⟨fun known v eq => (sync v).mp (known v eq),
    fun known v eq => (sync v).mpr (known v eq)⟩

/-- Identification of the *answer* on a route is exactly the
clarity test of III.1. The route alone says nothing about this. -/
theorem answerIff (h : Ground f) (op : Operation p t m) (a : Form.Display o)
    (via : route q out x y k) :
    (∃ z, Knows (fun u v => a.atLevel 1 u = a.atLevel 1 v)
      (fun v => striving q t m out x v y k z) o.now) ↔ clear o t m x k := by
  have reads (v z) : striving q t m out x v y k z ↔ value t m x k v = z := by
    refine Iff.trans ?_ (readIff h op v x k z)
    exact ⟨fun ⟨_,rfl,_,_,read⟩ => read,fun read => ⟨x,rfl,via.1,via.2 _,read⟩⟩
  constructor
  · rintro ⟨z,all⟩ v eq
    exact ((reads _ _).mp (all _ rfl)).trans
      ((reads _ _).mp (all _ ((a.same _ _ _).mpr eq))).symm
  · exact fun known => ⟨_,fun v eq => (reads _ _).mpr (known v ((a.same _ _ _).mp eq)).symm⟩

/-- The whole returning profile can also contain conditional
contributions. A test silent in both histories has no bearing on
identity. A test visible in just one of them already separates
the profiles. -/
theorem profileIff (h : Ground f) (op : Operation p t m) (signal : W → B) (w : W) :
    Profiles.Settled signal (striving q t m out x) w ↔
      ∀ v, signal w = signal v → ∀ y k, feeds q x y →
        (out x k (value t m x k w) = some y ∨ out x k (value t m x k v) = some y) →
        value t m x k w = value t m x k v := by
  have records (u y k z) : striving q t m out x u y k z ↔
      feeds q x y ∧ out x k z = some y ∧ value t m x k u = z := by
    rw [← readIff h op]
    exact ⟨fun ⟨_,rfl,rest⟩ => rest,fun rest => ⟨x,rfl,rest⟩⟩
  constructor
  · intro known v eq y k path visible
    have same (z) := (congrFun (congrFun (congrFun (known v eq) y) k) z).to_iff
    simp only [records] at same
    rcases visible with left|right
    · exact ((same _).mp ⟨path,left,rfl⟩).2.2.symm
    · exact ((same _).mpr ⟨path,right,rfl⟩).2.2
  · intro agree v eq
    funext y k z
    apply propext
    rw [records,records]
    exact ⟨fun ⟨path,hit,atW⟩ => ⟨path,hit,
      (agree v eq y k path (.inl (by rw [atW]; exact hit))).symm.trans atW⟩,
      fun ⟨path,hit,atV⟩ => ⟨path,hit,
      (agree v eq y k path (.inr (by rw [atV]; exact hit))).trans atV⟩⟩

/-- II.23 also supplies the converse and the unaided failure.
These require the additional premises governing access to the body. -/
theorem throughAffections (d : Trials o Nat) (a : Form.Display o)
    (h : Ground f) (op : Operation p t m)
    (law : ReturnLaws q nature out (i.idea body) members)
    (sync : ∀ v, q.present (i.idea body) v 0 ↔ f.holds v (i.idea body))
    (ev : BodyEvidence o p r body D) (reg : d.Registered r body) {outside : X → Prop}
    (post : Regeneration.Postulate r i body outside) (base : W → B)
    (loss : Regeneration.Interrupt r body outside base (d.date n))
    (access : BodilyKnowledge.Access d r body base n) (dates : IdeaEvents.agrees i body)
    (lift : ∀ z, d.event n body z → Path f.cause (i.idea body) (i.idea z))
    (next : ∀ z, d.event n body z → ReflectiveOrder.CompleteAt (d.during n) z) :
    ¬ conscious q nature t m out (i.idea body) base (d.date n) ∧
    (conscious q nature t m out (i.idea body) (a.atLevel 1) (d.date n) ↔
      Form.witness d a body n) := by
  obtain ⟨gap,iff,_⟩ := II.p23 d a h p ev reg post base loss access dates lift next
  rw [selfIff h op law sync,selfIff h op law sync]
  exact ⟨gap,iff⟩

end AwareEffort
open AwareEffort

/-- III.9. The felt affection of II.13 already supplies the
positive evidence of II.19. Apply the forward transfer of II.23
to that same evidence. III.7–8 cover every returning test,
including those with confused inputs in the sense of III.3. -/
theorem p9 {members : X → Prop} (a : Form.Display o)
    (h : Ground f) (op : Operation p t m)
    (law : ReturnLaws q nature out (i.idea body) members)
    (enter : ∀ v, a.atLevel 1 o.now = a.atLevel 1 v →
      f.holds v (i.idea body) → q.present (i.idea body) v 0)
    (ev : BodyEvidence o p r body D)
    (complete : ∀ v, a.atLevel 1 o.now = a.atLevel 1 v →
      f.holds v body → f.holds v (i.idea body)) :
    let x := i.idea body
    let same := fun u v => a.atLevel 1 u = a.atLevel 1 v
    First o.toActivity x ∧ SelfAccess.knowsSelf i body (a.atLevel 1) o.now ∧
    conscious q nature t m out x (a.atLevel 1) o.now ∧
    ∀ y k, route q out x y k →
      Knows same (indefinite q nature t m out x y k) o.now ∧
      ((∃ z, Knows same (fun v => striving q t m out x v y k z) o.now) ↔ clear o t m x k) ∧
      (action o t m x k ↔ ∀ u j, m.uses (u,j) (x,k) → clear o t m u j) ∧
      (passion o t m x k ↔ ∃ u j, m.uses (u,j) (x,k) ∧ ¬ clear o t m u j) := by
  obtain ⟨eq,first,_⟩ := II.p21 o h p ev
  obtain ⟨e,hit,_⟩ := ev.felt
  have known := BodilyKnowledge.current ev.reg (eq ▸ o.includes) hit
  have self := SelfAccess.fromBody i body _ _ o.now
    (fun v => (a.same 1 o.now v).mp) complete known
  have starts : Knows (fun u v => a.atLevel 1 u = a.atLevel 1 v)
      (fun v => q.present (i.idea body) v 0) o.now :=
    fun v same => enter v same (self v same)
  exact ⟨eq ▸ first,self,(consciousIff h op law _ _).mpr starts,
    fun y k via => ⟨fun v same => onRoute h op law via (starts v same),
      answerIff h op a via,origins h op o _ _⟩⟩

/-- An additional, specified affection can itself be the object
of higher perception under the path and date hypotheses of II.22. -/
theorem p9WithReflection {members : X → Prop} (d : Trials o Nat) (a : Form.Display o)
    (h : Ground f) (op : Operation p t m)
    (law : ReturnLaws q nature out (i.idea body) members)
    (enter : ∀ v, a.atLevel 1 o.now = a.atLevel 1 v →
      f.holds v (i.idea body) → q.present (i.idea body) v 0)
    (ev : BodyEvidence o p r body D) (reg : d.Registered r body)
    (now : d.date n = o.now) (hit : d.event n body e)
    (lift : Path f.cause (i.idea body) (i.idea e))
    (next : ReflectiveOrder.CompleteAt (d.during n) e)
    (complete : ∀ v, a.atLevel 1 o.now = a.atLevel 1 v →
      f.holds v body → f.holds v (i.idea body)) :
    let x := i.idea body
    let same := fun u v => a.atLevel 1 u = a.atLevel 1 v
    First o.toActivity x ∧ Form.witness d a body n ∧
    conscious q nature t m out x (a.atLevel 1) (d.date n) ∧
    ∀ y k, route q out x y k →
      Knows same (indefinite q nature t m out x y k) o.now ∧
      ((∃ z, Knows same (fun v => striving q t m out x v y k z) o.now) ↔ clear o t m x k) ∧
      (action o t m x k ↔ ∀ u j, m.uses (u,j) (x,k) → clear o t m u j) ∧
      (passion o t m x k ↔ ∃ u j, m.uses (u,j) (x,k) ∧ ¬ clear o t m u j) := by
  obtain ⟨first,_,aware,all⟩ := p9 a h op law enter ev complete
  have eq := (II.p21 o h p ev).1
  have member : o.object body := eq ▸ o.includes
  obtain ⟨seen,higher⟩ := II.p22 d a h p ev reg hit lift next
  obtain ⟨req,rule,used,_⟩ := (reg.laws n).active body e member hit
  have link := II.p7Edge h.cognition i (r.produces _ _ rule _ used)
  exact ⟨first,⟨e,hit,seen,link,higher⟩,by rw [now]; exact aware,all⟩

end Ethica.Proofs.III
