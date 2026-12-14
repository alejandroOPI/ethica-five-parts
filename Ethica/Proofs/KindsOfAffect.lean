import Ethica.Proofs.AffectKinds
import Ethica.Proofs.ResemblingAffect
import Ethica.Proofs.StrengthOfDesire

namespace Ethica.Proofs.III

open I II PartII BodilyDispositions Imagery PowerVariation HelpfulImage
  RecalledAffect AccidentalAffect ResemblingAffect

variable {X A W O B T K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {base n : Nat} {up : Bool}

namespace KindsOfAffect

/-- The exercise of the particular idea comes and goes with
the bodily exercise. These are the power tests of III.11. -/
theorem exercise (h : Ground f) (need : requiresBody r o.subject panel)
    (trial : TrialsOfPower (atTime d n) r panel) (e : X) :
    thinking (atTime d n) r panel (i.idea e) ↔ bodily (atTime d n) r panel e := by
  rw [correspondence h need trial]
  refine ⟨?_,fun hit => ⟨e,hit,rfl⟩⟩
  rintro ⟨z,hit,eq⟩
  have same : z = e := by simpa only [i.faithful] using congrArg i.object eq
  exact same ▸ hit

def movements (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (base n : Nat) (up : Bool) :=
  shift up (bodily (atTime d base) r panel) (bodily (atTime d n) r panel)

def thoughts (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (base n : Nat) (up : Bool) (e : X) :=
  shift up (thinking (atTime d base) r panel) (thinking (atTime d n) r panel) (i.idea e)

theorem parallelChange (h : Ground f) (need : requiresBody r o.subject panel)
    (prior : TrialsOfPower (atTime d base) r panel)
    (trial : TrialsOfPower (atTime d n) r panel) (up : Bool) :
    thoughts d r panel base n up = movements d r panel base n up := by
  funext e
  cases up <;> simp [thoughts,movements,shift,new,exercise h need prior,exercise h need trial]

/-- Each question concerns some constituent of the represented
content. A test can hold of many entities. -/
def feature (f : Frame X A W) (test : T → X → Prop) (u : X) (k : T) :=
  ∃ z, Involves f u z ∧ test k z

/-- A fixed observer, exercise panel, comparison and sign. Each
source is credited by contrast as in III.15C. The same feeling
may be produced by two different routes through the archive. -/
structure Survey (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (base : Nat) (up : Bool) (B T K : Type) where
  source : B → X
  event : B → X
  date : B → Nat
  test : T → X → Prop
  marks : X → X → K → Prop
  excludes : X → X → Prop
  ground : Ground f
  reg : d.Registered r o.subject
  need : requiresBody r o.subject panel
  prior : TrialsOfPower (atTime d base) r panel
  trial : ∀ b, TrialsOfPower (atTime d (date b)) r panel
  origin : ∀ b, ∃ bare solo t a, a.helps = up ∧
    Incidental d r panel marks excludes base bare solo t (date b) (source b) (event b) a

namespace Survey
variable (s : Survey d r panel base up B T K)

def nature (b : B) := feature f s.test (s.source b)
def background := feature f s.test o.subject

/-- Keep the selected content of the accompanying idea of the
impression, together with which thoughts changed in this direction.
Neither the external source nor its individual name is a component. -/
def response (b : B) :=
  (feature f s.test (i.object (i.idea (s.event b))),thoughts d r panel base (s.date b) up)

/-- II.16 gives inclusion. The converse on the chosen tests
excludes an extra feature contributed by the carrier itself. -/
def clean := ∀ b k, feature f s.test (s.event b) k → s.background k ∨ s.nature b k

/-- An independent sufficient condition for clean tests. A carrier
does not bear the feature in its own right and its immediate
dependencies already belong to one of the two bodies. -/
theorem inherited (carrier : ∀ b k, ¬ s.test k (s.event b))
    (parents : ∀ b z, f.needs (s.event b) z →
      Involves f o.subject z ∨ Involves f (s.source b) z) : s.clean := by
  have chain {x y z} (start : Involves f x y) (tail : Involves f y z) : Involves f x z := by
    induction start with
    | self => exact tail
    | via step _ ih => exact .via step (ih tail)
  rintro b k ⟨z,part,hit⟩
  cases part with
  | self => exact (carrier b k hit).elim
  | via step rest =>
    exact (parents b _ step).imp (fun own => ⟨z,chain own rest,hit⟩)
      (fun other => ⟨z,chain other rest,hit⟩)

theorem actual (b : B) :
    (d.during (s.date b)).sees (i.idea (s.event b)) ∧
    presents d o.subject Eq (fun _ _ => False) (s.date b) (s.event b) (s.date b) (s.source b) ∧
    IncludesNature f (s.event b) o.subject ∧ IncludesNature f (s.event b) (s.source b) ∧
    ∃ e, (s.response b).2 e ∧
      (context d r panel base (s.date b) e (fun _ => True)).attachment (s.source b) up () := by
  obtain ⟨_,_,_,a,dir,inc⟩ := s.origin b
  obtain ⟨own,other,_⟩ := II.p16 s.ground.cognition (physical d.event r d.date _) inc.cause
  obtain ⟨present,_⟩ := attachmentIff d s.ground s.reg inc.controls.off inc
  subst up
  exact ⟨d.represented s.ground s.reg _ _ inc.cause.1,present,own,other,a.effect,
    inc.change.2.2,(incidentalAttachment d s.ground s.reg inc.controls.off inc).1⟩

theorem combined (clean : s.clean) (b : B) (k : T) :
    (s.response b).1 k ↔ s.background k ∨ s.nature b k := by
  obtain ⟨_,_,own,other,_⟩ := s.actual b
  simp only [response,i.faithful]
  refine ⟨clean b k,?_⟩
  rintro (⟨z,part,hit⟩|⟨z,part,hit⟩)
  · exact ⟨z,own.2 (.inl z) part,hit⟩
  exact ⟨z,other.2 (.inl z) part,hit⟩

def change (b : B) := movements d r panel base (s.date b) up

theorem agreement (clean : s.clean) (b c : B) :
    s.response b = s.response c ↔ s.change b = s.change c ∧
      ∀ k, ¬ s.background k → (s.nature b k ↔ s.nature c k) := by
  have eq (u) : (s.response u).2 = s.change u :=
    parallelChange s.ground s.need s.prior (s.trial u) up
  constructor
  · intro same
    refine ⟨(eq b).symm.trans ((congrArg Prod.snd same).trans (eq c)),?_⟩
    intro k no
    have law := iff_of_eq (congrFun (congrArg Prod.fst same) k)
    simpa only [s.combined clean,no,false_or] using law
  rintro ⟨changes,features⟩
  refine Prod.ext ?_ ((eq b).trans (changes.trans (eq c).symm))
  funext k
  apply propext
  rw [s.combined clean,s.combined clean]
  by_cases shared : s.background k
  · simp [shared]
  exact or_congr Iff.rfl (features k shared)

end Survey

open StrengthOfDesire

/-- The conscious calls of III.37 distinguish exactly the changes
of exercise. Wanting to use a particular means can discard further
distinctions, since several calls may concern the same operation. -/
theorem desires (c : Circuit d r panel) (m : c.Means)
    (prior : c.Trial base) (trial : c.Trial n) (up : Bool) :
    (fun e => panel e ∧ c.calls base n up e) = thoughts d r panel base n up ∧
    ∀ u, c.wants m base n up u ↔
      ∃ e, thoughts d r panel base n up e ∧ c.useful m e ∧ m.move (c.wire e) = u := by
  rw [parallelChange c.ground c.need prior.power trial.power]
  refine ⟨?_,fun u => c.wantsIff m prior trial u⟩
  funext e
  apply propext
  exact ⟨fun ⟨test,call⟩ => (c.callsIff prior trial test).mp call,
    fun shift => by
      have check : panel e := by cases up <;> exact shift.1.1
      exact ⟨check,(c.callsIff prior trial check).mpr shift⟩⟩

/-- When the composite passion already distinguishes the source
kinds, an appetite retaining its accompanying content does so too.
Drop that content, and an exact extra condition remains. Distinct
kinds must change distinct sets of exercises. A distinguishing
feature of the image alone will not travel through these sensors. -/
theorem consciousKinds (s : Survey d r panel base up B T K) (c : Circuit d r panel)
    (prior : c.Trial base) (after : ∀ b, c.Trial (s.date b))
    (kinds : Matching s.nature s.response) :
    let demand := fun b e => panel e ∧ c.calls base (s.date b) up e
    Matching s.nature (fun b => ((s.response b).1,demand b)) ∧
      (Matching s.nature demand ↔
        ∀ b u, s.nature b ≠ s.nature u → s.change b ≠ s.change u) := by
  intro demand
  have eq (b) : demand b = s.change b := by
    funext e
    apply propext
    exact ⟨fun ⟨yes,hit⟩ => (c.callsIff prior (after b) yes).mp hit,fun delta => by
      have yes : panel e := by cases up <;> exact delta.1.1
      exact ⟨yes,(c.callsIff prior (after b) yes).mpr delta⟩⟩
  have same (b) : demand b = (s.response b).2 :=
    (eq b).trans (parallelChange c.ground c.need prior.power (after b).power up).symm
  refine ⟨?_,fun matching b u ne h => ne ((matching b u).mp
    ((eq b).trans (h.trans (eq u).symm))),fun distinguish b u => ?_⟩
  · rw [show (fun b => ((s.response b).1,demand b)) = s.response from
      funext fun b => Prod.ext rfl (same b)]
    exact kinds
  exact ⟨fun hit => Classical.byContradiction fun ne =>
      distinguish b u ne ((eq b).symm.trans (hit.trans (eq u))),
    fun hit => (same b).trans ((congrArg Prod.snd ((kinds b u).mpr hit)).trans (same u).symm)⟩

end KindsOfAffect
open KindsOfAffect

/-- III.56. Two obligations remain. Members of a single object
kind must not be split by the change of exercise. A difference
between kinds must survive in the exercise or through some
feature which the recipient does not already supply. -/
theorem p56 (s : Survey d r panel base up B T K) (clean : s.clean) :
    Matching s.nature s.response ↔
      (∀ b c, s.nature b = s.nature c → s.change b = s.change c) ∧
      (∀ b c, s.nature b ≠ s.nature c → s.change b ≠ s.change c ∨
        ∃ k, ¬ s.background k ∧ s.nature b k ≠ s.nature c k) := by
  constructor
  · intro all
    refine ⟨fun b c eq => ((s.agreement clean b c).mp ((all b c).mpr eq)).1,?_⟩
    intro b c diff
    by_cases distinct : s.change b = s.change c
    · right
      apply Classical.byContradiction
      intro no
      exact diff ((all b c).mp ((s.agreement clean b c).mpr
        ⟨distinct,fun k absent => iff_of_eq (Classical.byContradiction
          fun apart => no ⟨k,absent,apart⟩)⟩))
    exact .inl distinct
  rintro ⟨stable,separate⟩ b c
  rw [s.agreement clean]
  refine ⟨?_,fun eq => ⟨stable b c eq,fun k _ => iff_of_eq (congrFun eq k)⟩⟩
  rintro ⟨eq,seen⟩
  apply Classical.byContradiction
  intro diff
  obtain miss|⟨k,clear,apart⟩ := separate b c diff
  · exact miss eq
  exact apart (propext (seen k clear))

end Ethica.Proofs.III
