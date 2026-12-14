import Ethica.Proofs.AwareEffort

namespace Ethica.Proofs.III.EffortOrigins

open I II PartII PartIII AwareEffort ActualEssence OriginOfAction II.IdeaParts

variable {X A W N Act K V O D J B : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y body : X} {nature : X → W → N} {world : World X} {members : X → Prop}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act K V}
  {out : Output X K V} {k : K} {i : Ideas f} {o : Observer i O} {r : CausalAccount f}

/-- Recognition of an exercise on a route does not have to
identify the answer. Identifying the answer need not explain it.
The missing implication at this one answer is exactly the demand
that equal answers reveal each input within the mind's view. -/
def reveals (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K V)
    (x : X) (k : K) :=
  ∀ v, view o o.now = view o v → value t m x k o.now = value t m x k v →
    ∀ z j, m.uses (z,j) (x,k) → value t m z j o.now = value t m z j v

theorem knowsAccount (h : Ground f) (op : Operation p t m) (a : Form.Display o)
    (via : route q out x y k) :
    action o t m x k ↔
      (∃ z, Knows (fun u v => a.atLevel 1 u = a.atLevel 1 v)
        (fun v => striving q t m out x v y k z) o.now) ∧ reveals o t m x k := by
  rw [answerIff h op a via]
  constructor
  · intro act
    exact ⟨fun v same => congrArg Prod.fst (act v same),
      fun v same _ z j edge => (origins h op o x k).1.mp act z j edge v same⟩
  · rintro ⟨known,read⟩
    exact (origins h op o x k).1.mpr fun z j edge v same =>
      read v same (known v same) _ _ edge

/-- Compare the two exercises through the inputs to just one
question. Their answers and the codes used to express them may
differ. II.7 on paths by itself does not pair immediate tests. -/
structure Paired (i : Ideas f) (t : History f W Act) (m : Mechanism f Act K V)
    (body : X) (k : K) : Prop where
  edges : ∀ u j, m.uses (u,j) (i.idea body,k) ↔
    ∃ z, u = i.idea z ∧ m.uses (z,j) (body,k)
  compare : ∀ z j, m.uses (z,j) (body,k) → ∀ w v,
    value t m (i.idea z) j w = value t m (i.idea z) j v ↔
    value t m z j w = value t m z j v

theorem pairedOrigins (h : Ground f) (op : Operation p t m) (o : Observer i O)
    (pair : Paired i t m body k) :
    (action o t m (i.idea body) k ↔ action o t m body k) ∧
    (passion o t m (i.idea body) k ↔ passion o t m body k) := by
  have test (z j) (edge : m.uses (z,j) (body,k)) :
      clear o t m (i.idea z) j ↔ clear o t m z j :=
    ⟨fun read v same => (pair.compare _ _ edge _ _).mp (read v same),
     fun read v same => (pair.compare _ _ edge _ _).mpr (read v same)⟩
  obtain ⟨act,pass⟩ := origins h op o (i.idea body) k
  obtain ⟨doBody,feelBody⟩ := origins h op o body k
  rw [act,pass,doBody,feelBody]
  refine ⟨⟨fun all z j edge => (test z j edge).mp (all _ _ ((pair.edges _ _).mpr
    ⟨z,rfl,edge⟩)),?_⟩,⟨?_,?_⟩⟩
  · intro all u j hit
    obtain ⟨z,rfl,edge⟩ := (pair.edges u j).mp hit
    exact (test z j edge).mpr (all _ _ edge)
  · rintro ⟨u,j,hit,no⟩
    obtain ⟨z,rfl,edge⟩ := (pair.edges u j).mp hit
    exact ⟨z,j,edge,fun yes => no ((test z j edge).mpr yes)⟩
  · rintro ⟨z,j,edge,no⟩
    exact ⟨_,j,(pair.edges _ _).mpr ⟨z,rfl,edge⟩,fun yes => no ((test z j edge).mp yes)⟩

/-- Apply III.3 to the represented body, and transfer the test to
the actual effort of its idea. Each bodily input is a cause of the
body by the mechanism, hence II.7 supplies the required ancestry.
The same witnessed effort can involve either kind of origin. -/
theorem composite {pieces : J → X} (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r body D) (build : Formation r body pieces)
    {children : J → B → X} (sub : ∀ u, Formation r (pieces u) (children u))
    (law : Laws q nature world out (i.idea body) members)
    (via : route q out (i.idea body) y k) (pair : Paired i t m body k)
    (a : Form.Display o)
    (known : conscious q nature t m out (i.idea body) (a.atLevel 1) o.now) :
    Composed r i o.now (i.idea body) pieces build.background ∧
    Knows (fun u v => a.atLevel 1 u = a.atLevel 1 v)
      (indefinite q nature t m out (i.idea body) y k) o.now ∧
    (action o t m (i.idea body) k ↔ ∀ z j, m.uses (z,j) (body,k) →
      accounts i body pieces (fun _ => True) z → clear o t m z j) ∧
    (passion o t m (i.idea body) k ↔ ∃ z j, m.uses (z,j) (body,k) ∧
      Path (IdeaOrder f i) (i.idea z) (i.idea body) ∧
      accounts i body pieces (fun _ => True) z ∧ ¬ clear o t m z j) := by
  have eq := (II.p21 o h p ev).1
  obtain ⟨_,whole,_,act,pass⟩ := III.p3 h op ev build sub (atBody i pieces m body k)
  rw [eq] at whole pass
  obtain ⟨left,right⟩ := pairedOrigins h op o pair
  obtain ⟨_,_,_,holds⟩ := known
  refine ⟨whole,fun v matchView => onRoute h op law.returning via (holds v matchView).1.1,
    left.trans act,right.trans (pass.trans ⟨?_,?_⟩)⟩
  · rintro ⟨z,j,edge,path,_,inside,no⟩
    exact ⟨z,j,edge,path,inside,no⟩
  · rintro ⟨z,j,edge,path,inside,no⟩
    exact ⟨z,j,edge,path,path,inside,no⟩

end Ethica.Proofs.III.EffortOrigins
