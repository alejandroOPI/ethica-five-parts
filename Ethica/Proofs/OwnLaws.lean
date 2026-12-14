import Ethica.Proofs.SelfPreservation

namespace Ethica.Proofs.IV

open I II III III.OriginOfAction II.NecessityOfReason
variable {X A W O Act L D T N : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L D}
  {x y : X} {k j : L} {w v : W} {self : W → T}

namespace OwnLaws

/-- IV.D8, strong reading. Specify the premises for this exercise
from the person's description alone. They must be correct throughout
the matching histories, and applying the law to them must yield this
answer however the remaining entries of the table are filled. -/
def byNature (t : History f W Act) (m : Mechanism f Act L D)
    (self : W → T) (w : W) (y : X) (j : L) :=
  ∃ facts : X → L → D,
    (∀ v, self w = self v → ∀ z l, m.uses (z,l) (y,j) → Readout t m v z l (facts z l)) ∧
    ∀ v (table : X → L → D → Prop),
      (∀ z l, m.uses (z,l) (y,j) → ∀ a, table z l a ↔ facts z l = a) →
      m.answer (t.source v) y j table = value t m y j w

theorem criterion (h : Ground f) (op : Operation p t m) :
    byNature t m self w y j ↔ Profiles.Settled self (account t m y j) w := by
  constructor
  · rintro ⟨facts,fixed,_⟩ v same
    apply (accountIff h op).mpr
    intro z l used a
    rw [readIff h op,readIff h op,
      (readIff h op _ _ _ _).mp (fixed w rfl z l used),
      (readIff h op _ _ _ _).mp (fixed v same z l used)]
  intro stable
  refine ⟨fun z l => value t m z l w,?_,?_⟩
  · intro v same z l used
    exact ((accountIff h op).mp (stable v same) z l used _).mp
      ((readIff h op _ _ _ _).mpr rfl)
  intro v table agrees
  obtain ⟨g,root,_⟩ := I.totalOperation h p op
  have eq := (root.1.2 _ (t.divine v).1).trans (root.1.2 _ (t.divine w).1).symm
  rw [eq]
  exact m.localAnswer _ _ _ _ _ fun z l used a =>
    (agrees z l used a).trans (readIff h op _ _ _ _).symm

theorem fromAction (h : Ground f) (op : Operation p t m)
    (includesView : ∀ v, self o.now = self v → view o o.now = view o v)
    (active : action o t m y j) : byNature t m self o.now y j :=
  (criterion h op).mpr fun v same => active v (includesView v same)

theorem toAction (h : Ground f) (op : Operation p t m)
    (includesSelf : ∀ v, view o o.now = view o v → self o.now = self v)
    (own : byNature t m self o.now y j) : action o t m y j :=
  fun v same => (criterion h op).mp own v (includesSelf v same)

theorem iffAction (h : Ground f) (op : Operation p t m) (o : Observer i O) (self : W → T)
    (matchView : ∀ v, self o.now = self v ↔ view o o.now = view o v) (y : X) (j : L) :
    byNature t m self o.now y j ↔ action o t m y j :=
  ⟨toAction h op (fun v => (matchView v).mpr),fromAction h op (fun v => (matchView v).mp)⟩

theorem iffClear (h : Ground f) (op : Operation p t m) (o : Observer i O) (self : W → T)
    (matchView : ∀ v, self o.now = self v ↔ view o o.now = view o v) (y : X) (j : L) :
    byNature t m self o.now y j ↔ ∀ x k, m.uses (x,k) (y,j) → clear o t m x k :=
  (iffAction h op o self matchView y j).trans (origins h op o y j).1

open III.AwareEffort PartIII SelfPreservation in
theorem contributes {q : Scope f Nat} {m : Mechanism f Act L Prop}
    {nature : X → W → N} {world : World X} {out : ActualEssence.Output X L Prop}
    {members : X → Prop} (h : Ground f) (op : Operation p t m)
    (law : AwareEffort.Laws q nature world out x members)
    (here : q.present x w 0) (back : returnsOn q out x k)
    (yes : value t m x k w = True) (derivation : byNature t m self w x k) :
    SelfPreservation.own q t m x self w k ∧ SelfPreservation.effort q t m out x w k := by
  have all : SelfPreservation.own q t m x self w k := by
    intro v _ same a act
    have fixed := congrArg Prod.fst ((criterion h op).mp derivation v same)
    exact (((op.law v x a).mp act).2 k).trans (fixed.symm.trans yes)
  exact ⟨all,(ownIff h op law self back).mp all w here rfl⟩

/-- A comparison may have a representative in a different family
of histories. Only the inputs to this exercise must agree. -/
def covers {U : Type} (t : History f W Act) (m : Mechanism f Act L D)
    (a : W → T) (b : W → U) (w : W) (y : X) (j : L) :=
  ∀ v, b w = b v → ∃ u, a w = a u ∧ inputs t m y j u v

theorem transfer {U : Type} {b : W → U} (h : Ground f) (op : Operation p t m)
    (enough : covers t m self b w y j)
    (fixed : Profiles.Settled self (account t m y j) w) :
    Profiles.Settled b (account t m y j) w := by
  intro v same
  obtain ⟨u,known,agree⟩ := enough v same
  exact (fixed u known).trans ((accountIff h op).mpr agree)

theorem sameCases {U : Type} {b : W → U} (refines : ∀ v, b w = b v → self w = self v) :
    covers t m self b w y j :=
  fun v same => ⟨v,refines v same,fun _ _ _ _ => Iff.rfl⟩

open II.IdeaParts PartII in
/-- With an identified composite mind, III.3 locates the
inadequate determination in its own account, even when the
source need not itself be a constituent idea. -/
theorem composite {J B K : Type} {r : CausalAccount f} {body : X} {pieces : J → X}
    (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r body K) (build : Formation r body pieces)
    {children : J → B → X} (sub : ∀ u, Formation r (pieces u) (children u))
    (cover : reaches m.uses (accounts i body pieces (fun _ => True)) y j)
    (matchView : ∀ v, self o.now = self v ↔ view o o.now = view o v) :
    (byNature t m self o.now y j ↔ ∀ x k, m.uses (x,k) (y,j) →
      accounts i body pieces (fun _ => True) x → clear o t m x k) ∧
    (¬ byNature t m self o.now y j ↔ ∃ x k, m.uses (x,k) (y,j) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea y) ∧
      Path (IdeaOrder f i) (i.idea x) (i.idea o.subject) ∧
      accounts i body pieces (fun _ => True) x ∧ ¬ clear o t m x k) := by
  obtain ⟨_,_,_,acts,suffers⟩ := III.p3 h op ev build sub cover
  have link := iffAction h op o self matchView y j
  refine ⟨link.trans acts, Iff.trans ?_ suffers⟩
  constructor
  · intro no
    apply Classical.byContradiction
    intro never
    exact no (link.mpr (fun v eq => Classical.byContradiction fun ne => never ⟨v,eq,ne⟩))
  rintro ⟨v,eq,ne⟩ good
  exact ne (link.mp good v eq)

end OwnLaws

open OwnLaws

/-- IV.23. Determination through a perceived idea is tested
against a silent source. For each genuine effect the two
directions require opposite comparisons of the relevant inputs.
An adequate idea yields a wholly attributable consequence exactly
when some consequence has no obscure co-input. -/
theorem p23 (h : Ground f) (op : Operation p t m) (o : Observer i O)
    (self : W → T) {domain : X → Prop} (held : o.sees x) (relevant : domain x)
    (visible : ReadsPower p (fun z => o.sees z ∧ domain z)
      (OriginOfAction.probe m (t.source o.now) k))
    (pos : ∀ y j, produces m (t.source o.now) x k y j → covers t m (view o) self o.now y j)
    (neg : ∀ y j, produces m (t.source o.now) x k y j → covers t m self (view o) o.now y j) :
    let made := produces m (t.source o.now) x k
    (∃ y j, made y j ∧ f.cause x y ∧ f.needs y x ∧ t.present o.now y) ∧
    (¬ clear o t m x k → ∃ y j, made y j ∧ passion o t m y j ∧
      ¬ byNature t m self o.now y j) ∧
    (∀ y j, made y j → (byNature t m self o.now y j ↔
      clear o t m x k ∧ rest o t m x k y j)) ∧
    ((∃ y j, made y j ∧ byNature t m self o.now y j) ↔
      clear o t m x k ∧ ∃ y j, made y j ∧ rest o t m x k y j) := by
  intro made
  obtain ⟨hit,someAction,lack,_⟩ := III.p1 h op o held relevant visible
  have bridge (y j) (yes : made y j) :
      byNature t m self o.now y j ↔ action o t m y j :=
    (criterion h op).trans ⟨transfer h op (neg y j yes),transfer h op (pos y j yes)⟩
  refine ⟨hit,?_,?_,Iff.trans ?_ someAction⟩
  · intro no
    obtain ⟨y,j,yes,loss⟩ := lack no
    exact ⟨y,j,yes,loss,fun good =>
      no ((origins h op o y j).1.mp ((bridge y j yes).mp good) x k (uses yes))⟩
  · intro y j yes
    rw [bridge y j yes,(origins h op o y j).1]
    constructor
    · intro all
      exact ⟨all x k (uses yes),fun z l edge _ => all z l edge⟩
    rintro ⟨ok,other⟩ z l edge
    by_cases eq : (z,l) = (x,k)
    · cases eq
      exact ok
    exact other _ _ edge eq
  exact ⟨fun ⟨y,j,yes,good⟩ => ⟨y,j,yes,(bridge y j yes).mp good⟩,
    fun ⟨y,j,yes,active⟩ => ⟨y,j,yes,(bridge y j yes).mpr active⟩⟩

end Ethica.Proofs.IV
