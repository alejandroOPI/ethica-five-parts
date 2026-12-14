import Ethica.Proofs.AwareEffort
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.IV

open I II III PartIII III.ActualEssence III.Sustaining III.AwareEffort
open III.ExternalDestruction III.OriginOfAction

variable {X A W N Act K T : Type} {f : Frame X A W} {p : Production f}
  {q : Scope f Nat} {t : History f W Act} {m : Mechanism f Act K Prop}
  {out : Output X K Prop} {x : X} {members : X → Prop} {nature : X → W → N}
  {world : World X} {w v : W} {k : K} {n : Nat}
  (h : Ground f) (op : Operation p t m) (law : Laws q nature world out x members)

namespace SelfPreservation

/-- A positive contribution on a route back to this subject.
An answer can also go to a recipient outside the return path. -/
def effort (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K Prop)
    (out : Output X K Prop) (x : X) (w : W) (k : K) :=
  ∃ y, striving q t m out x w y k True

/-- IV.D8. Which affirmative exercises can be credited on the
subject's own description alone? Test the acts directly, before
restricting to the effects which support the subject. -/
def own (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K Prop)
    (x : X) (self : W → T) (w : W) (k : K) :=
  ∀ v, q.present x v 0 → self w = self v → ∀ a, t.acts v x a → m.test a k = True

/-- Positive answers to these tests always reach a contributor
to the subject. Other answers may be silent. -/
def returnsOn (q : Scope f Nat) (out : Output X K Prop) (x : X) (k : K) :=
  ∃ y, feeds q x y ∧ out x k True = some y

/-- Hold fixed only the inputs to the given answer. -/
def controls (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K Prop)
    (x : X) (self : W → T) (w : W) (k : K) :=
  ∀ v, q.present x v 0 → self w = self v → NecessityOfReason.inputs t m x k w v

theorem output (back : returnsOn q out x k) :
    effort q t m out x w k ↔ Readout t m w x k True := by
  obtain ⟨y,path,sent⟩ := back
  exact ⟨fun ⟨_,_,rfl,_,_,yes⟩ => yes,
    fun yes => ⟨y,x,rfl,path,sent,yes⟩⟩

include h op law in
theorem ownIff (self : W → T) (back : returnsOn q out x k) :
    own q t m x self w k ↔
    ∀ v, q.present x v 0 → self w = self v → effort q t m out x v k := by
  have act (u : W) (live : q.present x u 0) :=
    (III.p7 h op law.dates law.supply (law.needed.withdrawal law.supply law.own)
      out (fun y via => law.register y via.1) live).2
  constructor
  · intro all u live same
    obtain ⟨a,actual,_⟩ := act u live
    exact (output back).mpr ⟨a,actual,all u live same a actual⟩
  intro all u live same b works
  obtain ⟨a,actual,only,_⟩ := act u live
  obtain ⟨d,other,yes⟩ := (output back).mp (all u live same)
  rw [only b works,← only d other,yes]

include h op in
theorem supported (self : W → T) (back : returnsOn q out x k)
    (work : effort q t m out x w k) (can : SelfPreservation.controls q t m x self w k) :
    own q t m x self w k := by
  have yes := (readIff h op _ _ _ _).mp ((output back).mp work)
  have necessary := (NecessityOfReason.necessaryIff h op (expressed op x k) w _).mpr yes
  intro u live same a act
  exact (((op.law u x a).mp act).2 k).trans (necessary u (can u live same))

include h op law in
/-- A particular nonresponse represents failure to preserve the
subject only if this test really records its continuation. III.4
then locates a missing supplier and another history with the
same underlying nature but an affirmative return. -/
theorem omitted (here : q.present x w 0) (back : returnsOn q out x k)
    (records : RecordsLife q t m x n k True)
    (no : ¬ effort q t m out x w k) :
    Loss q x w 0 n ∧ ¬ own q t m x (nature x) w k ∧
    (∃ y j b, striving q t m out x w y j b) ∧
    ∃ z u, Link q z x ∧ q.present z w 0 ∧ ¬ q.present z w n ∧
      nature x w = nature x u ∧ nature z w = nature z u ∧
      q.present x u 0 ∧ effort q t m out x u k ∧
      ∀ inputs, AccountsFor q nature x w 0 n inputs →
        ∃ a, inputs a ∧ a ≠ x ∧ nature a w ≠ nature a u := by
  have loss : Loss q x w 0 n :=
    ⟨here,fun later => no ((output back).mpr ((records w).mp later))⟩
  have renew (u z) (edge : Link q z x) (on : q.present z u 0) :=
    law.step u (law.dates.transmits _ _ edge.2.2.1 u 0 on) z edge on
  obtain ⟨⟨z,u,edge,on,off,_,same,matchZ,first,_,last,_,gap⟩,_⟩ :=
    III.p4 h law.dates (law.live w 0) law.mode.1 loss (Nat.zero_le _) (renew w)
  obtain ⟨⟨y,j,b,action,_⟩,_⟩ := III.p7 h op law.dates
    law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) here
  exact ⟨loss,fun own => no ((ownIff h op law _ back).mp own _ here rfl),
    ⟨y,j,b,action⟩,z,u,edge,on,off,same,matchZ,
    law.dates.transmits _ _ edge.2.2.1 u 0 first,(output back).mpr ((records u).mp last),gap⟩

include h op law in
/-- The same thin nature that supports arbitrary continuation
cannot determine the answer to every survival question at a
finite loss. The two uses of 'nature' must be distinguished. -/
theorem durationLimit (here : q.present x w 0) (back : returnsOn q out x k)
    (records : RecordsLife q t m x n k True) (loss : ¬ q.present x w n) :
    ∃ u, q.present x u 0 ∧ nature x w = nature x u ∧ effort q t m out x u k ∧
      ¬ own q t m x (nature x) u k ∧ ¬ SelfPreservation.controls q t m x (nature x) u k := by
  have no : ¬ effort q t m out x w k := mt (output back).mp (mt (records w).mpr loss)
  obtain ⟨_,_,_,_,u,_,_,_,same,_,live,work,_⟩ := omitted h op law here back records no
  have denied : ¬ own q t m x (nature x) u k :=
    fun yes => no ((ownIff h op law _ back).mp yes _ here same.symm)
  exact ⟨u,live,same,work,denied,fun can => denied (supported h op _ back work can)⟩

end SelfPreservation

open SelfPreservation

include h op law in
/-- IV.20. A comparison of actual dispositions, not a minimum
of two independent head counts. For a positive response that
can be accounted for from the subject's specification, compare
the range of exercises with that of the earlier state. -/
theorem p20 (self : W → T)
    (first : q.present x w 0) (second : q.present x v 0)
    (back : ∀ j, returnsOn q out x j)
    (remain : ∀ j, effort q t m out x w j → effort q t m out x v j)
    (ability : ∀ j, effort q t m out x v j → SelfPreservation.controls q t m x self v j)
    (finite : Capacity (own q t m x self w) n) :
    (∀ j, own q t m x self v j ↔ effort q t m out x v j) ∧
    (∀ j, own q t m x self w j → own q t m x self v j) ∧
    (moreWays (own q t m x self w) (own q t m x self v) ↔
      ∃ j, effort q t m out x v j ∧ ¬ own q t m x self w j) ∧
    (moreWays (effort q t m out x w) (effort q t m out x v) →
      moreWays (own q t m x self w) (own q t m x self v)) ∧
    (∀ j, ¬ effort q t m out x v j → ¬ own q t m x self v j ∧
      ∀ d, RecordsLife q t m x d j True →
        Loss q x v 0 d ∧ (∃ y i b, striving q t m out x v y i b) ∧
          ∀ inputs, AccountsFor q nature x v 0 d inputs → ∃ a, inputs a ∧ a ≠ x) := by
  have later (j) : own q t m x self v j ↔ effort q t m out x v j :=
    ⟨fun act => (ownIff h op law _ (back j)).mp act _ second rfl,
      fun positive => supported h op _ (back j) positive (ability j positive)⟩
  have earlier (j) (act : own q t m x self w j) :=
    (ownIff h op law _ (back j)).mp act _ first rfl
  have keep (j) (act : own q t m x self w j) := (later j).mpr (remain j (earlier j act))
  have exactTest : moreWays (own q t m x self w) (own q t m x self v) ↔
      ∃ j, effort q t m out x v j ∧ ¬ own q t m x self w j := by
    constructor
    · rintro ⟨_,⟨family,yes,inj⟩,no⟩
      apply Classical.byContradiction
      intro none
      exact no ⟨family,fun i => Classical.byContradiction fun miss =>
        none ⟨_,(later _).mp (yes i),miss⟩,inj⟩
    rintro ⟨j,hit,off⟩
    exact ⟨n+1,adjoinMovement finite.1 keep ((later j).mpr hit) off,
      fun fit => Nat.not_succ_le_self _ (finite.2 _ fit)⟩
  refine ⟨later,keep,exactTest,?_,?_⟩
  · rintro ⟨j,⟨family,yes,inj⟩,no⟩
    exact ⟨j,⟨family,fun j => (later _).mpr (yes j),inj⟩,fun ⟨other,works,diff⟩ =>
      no ⟨other,fun j => earlier _ (works j),diff⟩⟩
  intro j no
  refine ⟨mt (later _).mp no,?_⟩
  intro d record
  obtain ⟨loss,_,someAct,_,_,_,_,_,_,_,_,_,outside⟩ :=
    omitted h op law second (back j) record no
  refine ⟨loss,someAct,?_⟩
  intro inputs enough
  obtain ⟨a,yes,ne,_⟩ := outside inputs enough
  exact ⟨a,yes,ne⟩

end Ethica.Proofs.IV
