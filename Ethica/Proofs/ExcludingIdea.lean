import Ethica.Proofs.ActualEssence
import Ethica.Proofs.CompositeMind
import Ethica.Proofs.Privation

namespace Ethica.Proofs.III

open I II PartII PartIII ExternalDestruction IdeaEvents

variable {X A W O K N : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {r : CausalAccount f} {body y : X} {q : Scope f Nat}
  {nature : X → W → N} {world : World X}

namespace ExcludingIdea

/-- Excluding present existence, as opposed to shortening duration.
The referent of the idea rules out simultaneous presence of the body. -/
def excludes (f : Frame X A W) (y body : X) :=
  ∀ v, f.holds v y → ¬ f.holds v body

/-- Operational opposition under thought. No state supports both
this idea and the constitutive idea of the actual body. -/
def contrary (f : Frame X A W) (a b : X) :=
  ¬ ∃ v, f.holds v a ∧ f.holds v b

/-- The II.9 corollary supplies a positive path. Once there is a
path, the exact cost of excluding this perception is a variation
in the referent at fixed information. -/
theorem unseenIff (h : Ground f) (ev : BodyEvidence o p r body K)
    (same : agrees i y) (here : f.holds o.now y) (path : Path f.cause body y) :
    ¬ o.sees (i.idea y) ↔ ∃ v, o.view (i.idea o.subject) o.now =
      o.view (i.idea o.subject) v ∧ ¬ f.holds v y := by
  obtain ⟨members,_,_,on,_⟩ := II.byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered
    ev.realized body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨_,_,_,_,dep⟩ := IdeaEvents.corollary h i on here path
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    exact ⟨⟨body,(members _).mpr rfl,by rwa [i.faithful]⟩,_,(firstIdea _ o.a3 o.focus _).mpr rfl,
      fun v eq => (same v).mpr (Classical.byContradiction fun off => none ⟨v,eq,off⟩)⟩
  · rintro ⟨v,eq,off⟩ ⟨_,z,first,knows⟩
    rw [(firstIdea _ o.a3 o.focus z).mp first] at knows
    exact off ((same v).mp (knows v eq))

/-- An exercise taking place here. Renewal of the very supplier
of the body yields an alternative without the destructive source.
For that alternative to count as indistinguishable, it suffices
that the mind reads only the two fixed natures and joint presence.
No variation of the source is postulated. -/
theorem limited (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (ev : BodyEvidence o p r body K) {n k : Nat} {e : X}
    (mode : ModeWithGap q body) (now : q.present body o.now n)
    (source : q.present y o.now n) (edge : Link q y e)
    (cut : cuts q nature body o.now n k e) (le : n ≤ k)
    (again : ∀ z, Link q z body → q.present z o.now n → renews q nature body z o.now n)
    (same : agrees i y) (aligned : ∀ v, q.present y v n ↔ f.holds v y)
    (path : Path f.cause body y)
    (access : ∀ z, Link q z body → q.present z o.now n →
      ∀ v, nature body o.now = nature body v → nature z o.now = nature z v →
        q.present z v n → o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v) :
    ¬ o.sees (i.idea y) := by
  obtain ⟨z,v,back,early,own,other,before,after,_⟩ := continuation h laws
    (live o.now n) mode now again le
  apply (unseenIff h ev same ((aligned _).mp source) path).mpr
  exact ⟨v,access z back early v own other before,fun on =>
    cut v own (laws.transmits _ _ back.2.2.1 v n before)
      (laws.transmits _ _ edge.2.2.1 v n ((aligned v).mpr on)) z back after⟩

/-- A registered affection whose every rule requires the body
settles the body's present existence throughout the first view.
This is stronger than the pointwise identification by II.13. -/
theorem positive (h : Ground f) (ev : BodyEvidence o p r body K)
    {e : X} (hit : ev.event body e)
    (requires : ∀ req, r.rule e req → req body) :
    ∀ v, o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v → f.holds v body := by
  obtain ⟨members,_⟩ := II.byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered
    ev.realized body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have mem := (members body).mpr rfl
  obtain ⟨_,z,first,knows⟩ := II.p12 o h ev.reg body mem e hit
  rw [(firstIdea _ o.a3 o.focus z).mp first] at knows
  intro v eq
  obtain ⟨req,rule,acts⟩ := r.covers v e ((ev.reg.dated _ _ mem hit v).mp (knows v eq))
  exact r.present _ _ _ (acts body (requires req rule))

/-- An image suggesting absence need not itself be an absent
object. To block assent to its suggestion on the II.17 reading,
one available stock must carry the information from the first idea.
The registered affection in II.12 supplies a positive test. -/
theorem noAssent {J : Type} (h : Ground f) (ev : BodyEvidence o p r body K)
    {e : X} (hit : ev.event body e) (requires : ∀ req, r.rule e req → req body)
    (b : EvidenceBook i W J) {can : (J → Prop) → Prop} {stock : J → Prop}
    (available : can stock) (correct : ∀ k, stock k → b.correct o.now k)
    (access : ∀ v, b.agrees o.now v stock →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (prompt : X → Prop) (image : J) :
    ¬ b.assents can prompt image (fun v => ¬ f.holds v body) o.now := by
  rintro ⟨_,openClaim⟩
  apply openClaim
  refine ⟨stock,available,fun v compatible off => ?_⟩
  apply off
  apply positive h ev hit requires v
  exact access v fun k mem => (correct k mem).symm.trans (compatible k mem)

/-- Stronger than perception on one occasion. At any date,
holding the nature of the body and the presence of its idea fixed
suffices to retain the content. Only the two ideas in question
need to agree in date with their objects. -/
def through (i : Ideas f) (q : Scope f Nat) (nature : X → W → N) (body y : X) :=
  ∀ w v n, nature body w = nature body v →
    q.present (i.idea body) w n → q.present (i.idea body) v n →
    q.present (i.idea y) w n → q.present (i.idea y) v n

/-- Apply the III.5 argument to the ideas themselves. At the
start of an exercise both ideas occur. The very alternative that
defeats internality removes one of them. Thus the idea of the
destroyer fails the stronger reading of 'through this mind'. -/
theorem varying (h : Ground f) (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (danger : ExternalDestruction.Exercise q nature world) (risk : world.canDestroy y body)
    (bodyDate : ∀ v n, q.present body v n ↔ q.present (i.idea body) v n)
    (otherDate : ∀ v n, q.present y v n ↔ q.present (i.idea y) v n) :
    (∃ w n, q.present (i.idea body) w n ∧ q.present (i.idea y) w n) ∧
    ¬ through i q nature body y := by
  obtain ⟨w,n,k,e,lt,mode,on,hit,edge,cut,step,_⟩ := danger.witness _ _ risk
  have longer := indefinite h laws (fun v => live v n) mode step (Nat.le_of_lt lt)
  obtain ⟨_,_,v,same,early,_,gone,_⟩ :=
    outside h laws (fun v => live v k) mode on longer hit edge cut
  have both := (bodyDate _ _).mp on
  have other := (otherDate _ _).mp hit
  exact ⟨⟨w,n,both,other⟩,fun fixed =>
    gone ((otherDate _ _).mpr (fixed w v n same both ((bodyDate _ _).mp early) other))⟩

end ExcludingIdea

open ExcludingIdea

/-- III.10. A destroyer cannot be a constituent alongside the
body. A thought denying the body's present existence is excluded
from perception and contrary to the first idea. A capacity to
destroy and a denial are deliberately separate predicates. -/
theorem p10 (h : Ground f) (ev : BodyEvidence o p r body K)
    (laws : DatedLaws q) (live : ∀ v t, LiveAt q v t)
    (danger : ExternalDestruction.Exercise q nature world) (appears : agrees i body) :
    First o.toActivity (i.idea body) ∧ f.holds o.now body ∧
    (∀ z, world.canDestroy z body → ¬ world.internalTo z body ∧ ¬ Compatible world z body ∧
      ((∀ v n, q.present body v n ↔ q.present (i.idea body) v n) →
       (∀ v n, q.present z v n ↔ q.present (i.idea z) v n) →
       ¬ through i q nature body z)) ∧
    ∀ z, agrees i z → excludes f z body →
      ¬ o.sees (i.idea z) ∧ ExcludingIdea.contrary f (i.idea z) (i.idea o.subject) := by
  obtain ⟨_,eq,_,here,_⟩ := II.byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered
    ev.realized body ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨_,first,_,rfl,_⟩ := II.focused h o.toActivity o.a3 o.focus o.absent
  obtain ⟨outside,apart⟩ := III.p5 h laws live danger
  rw [eq] at first ⊢
  refine ⟨first,here,fun z risk => ⟨outside z body risk,apart z body risk,
    fun fromBody fromZ => (varying h laws live danger risk fromBody fromZ).2⟩,?_⟩
  intro z same denies
  constructor
  · rintro ⟨⟨_,_,_,on,_⟩,_⟩
    rw [i.faithful] at on
    exact denies o.now on here
  · rintro ⟨v,thought,mind⟩
    exact denies v ((same v).mp thought) ((appears v).mp mind)

namespace ExcludingIdea

open ActualEssence Sustaining

variable {Act J V : Type} {t : History f W Act} {m : Mechanism f Act J V}

/-- III.7 connects an answer in the exercise of power to a
returning contribution. It takes an additional reading of the
test to say what it affirms. Here a question reports the incidence
of the first idea, and its positive response is routed to
a supplier on a path back. -/
theorem affirmation (h : Ground f) (ev : BodyEvidence o p r body K)
    (laws : DatedLaws q) (live : ∀ v j, LiveAt q v j)
    (danger : ExternalDestruction.Exercise q nature world) (appears : agrees i body)
    (op : Operation p t m) {members : X → Prop} (supply : supplied q members)
    (needed : indispensable q members (i.idea body)) (own : members (i.idea body))
    (out : Output X J V)
    (register : ∀ z, Link q (i.idea body) z → ∃ j, ∀ a, out (i.idea body) j a = some z)
    {n : Nat} (aligned : ∀ v, q.present (i.idea body) v n ↔ f.holds v (i.idea body))
    {z : X} {j : J} {yes : V} (feed : feeds q (i.idea body) z)
    (route : out (i.idea body) j yes = some z)
    (reads : ∀ v a, t.acts v (i.idea body) a →
      (m.test a j = yes ↔ q.present (i.idea body) v n)) :
    let signal := fun v => striving q t m out (i.idea body) v z j yes
    signal o.now ∧ (∀ v, signal v ↔ f.holds v body) ∧
    ∀ y, agrees i y → excludes f y body → ∀ v, f.holds v (i.idea y) → ¬ signal v := by
  intro signal
  obtain ⟨_,here,_⟩ := III.p10 h ev laws live danger appears
  have exactTest (v : W) : signal v ↔ f.holds v body := by
    constructor
    · rintro ⟨x,rfl,_,_,a,act,answer⟩
      exact (appears v).mp ((aligned v).mp ((reads v a act).mp answer))
    · intro on
      have born := (aligned v).mpr ((appears v).mpr on)
      obtain ⟨_,a,act,_,measure,_⟩ :=
        III.p7 h op laws supply (needed.withdrawal supply own) out (fun y via => register y via.1) born
      unfold signal
      rw [measure]
      exact ⟨feed,route,(reads v a act).mpr born⟩
  exact ⟨(exactTest _).mpr here,exactTest,fun y same no v thought work =>
    no v ((same v).mp thought) ((exactTest v).mp work)⟩

end ExcludingIdea
end Ethica.Proofs.III
