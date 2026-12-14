import Ethica.Proofs.Sustaining
import Ethica.Proofs.AnswerPaths

namespace Ethica.Proofs.III

open I II PartII Sustaining

variable {X A W N Act K V : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y : X} {w : W} {n : Nat} {nature : X → W → N}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act K V}

namespace ActualEssence

/-- Each test of an act can name the mode to which the subject
contributes. A test can also be silent. K may include both solo and
joint settings. Do not infer any directed effort from the mere
existence of an answer to a hypothetical test. -/
abbrev Output (X K V : Type) := X → K → V → Option X

variable {out : Output X K V}

def feeds (q : Scope f Nat) (x y : X) := Link q x y ∧ Path (Link q) y x

/-- The responses of a candidate act, restricted to a class of
outputs. The test and its answer are retained with the destination. -/
def marks (m : Mechanism f Act K V) (out : Output X K V) (keep : X → Prop)
    (x : X) (a : Act) (y : X) (k : K) (v : V) :=
  keep y ∧ out x k v = some y ∧ m.test a k = v

/-- Compare switchings of a set of contributors at one history.
This probes their contributions before interaction, not the net result. -/
def probe (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K V)
    (out : Output X K V) (w : W) : Probe X (K × V) :=
  fun group y kv => ∃ z, group z ∧ feeds q z y ∧ out z kv.1 kv.2 = some y ∧
    Readout t m w z kv.1 kv.2

theorem locality : LocalProbe f (probe q t m out w) := by
  intro u v y agree k
  exact ⟨fun ⟨z,take,path,rest⟩ => ⟨z,(agree z path.1.2.2.2).mp take,path,rest⟩,
    fun ⟨z,take,path,rest⟩ => ⟨z,(agree z path.1.2.2.2).mpr take,path,rest⟩⟩

theorem reads (path : feeds q x y) (exposed : ∃ k, ∀ v, out x k v = some y)
    (given : ∃ a, t.acts w x a) :
    ReadsPower p (· = x) (probe q t m out w) := by
  obtain ⟨k,key⟩ := exposed
  obtain ⟨a,act⟩ := given
  intro _ _ u v left right same attr _
  have read (group : X → Prop) (limited : ∀ z, group z → z = x) :
      probe q t m out w group y (k,m.test a k) ↔ group x :=
    ⟨fun ⟨z,take,_⟩ => limited z take ▸ take,
      fun take => ⟨x,take,path,key _,a,act,rfl⟩⟩
  have both := (read u left).symm.trans ((same y (k,m.test a k)).trans (read v right))
  exact ⟨fun ⟨z,take,shows⟩ =>
      ⟨x,both.mp (left z take ▸ take),left z take ▸ shows⟩,
    fun ⟨z,take,shows⟩ =>
      ⟨x,both.mpr (right z take ▸ take),right z take ▸ shows⟩⟩

/-- The actual contribution established through the probe alone. -/
def striving (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K V)
    (out : Output X K V) (x : X) (w : W) (y : X) (k : K) (v : V) :=
  probe q t m out w (· = x) y (k,v)

theorem measured {a : Act} (act : t.acts w x a)
    (only : ∀ b, t.acts w x b → b = a) :
    striving q t m out x w = marks m out (feeds q x) x a := by
  funext y k v
  apply propext
  constructor
  · rintro ⟨_,rfl,path,output,b,other,equal⟩
    exact ⟨path,output,only b other ▸ equal⟩
  · rintro ⟨path,output,equal⟩
    exact ⟨x,rfl,path,output,a,act,equal⟩

/-- Literal equality of all effects with the returning effects
requires every non-silent output to contribute to the return. -/
theorem allIff (m : Mechanism f Act K V) (out : Output X K V) (a : Act) :
    marks m out (fun _ => True) x a = marks m out (feeds q x) x a ↔
      ∀ k y, out x k (m.test a k) = some y → feeds q x y := by
  constructor
  · intro eq k y hit
    have on : marks m out (fun _ => True) x a y k (m.test a k) := ⟨trivial,hit,rfl⟩
    rw [eq] at on
    exact on.1
  · intro all
    funext y k v
    apply propext
    exact ⟨fun ⟨_,hit,val⟩ => ⟨all k y (val.symm ▸ hit),hit,val⟩,
      fun ⟨_,rest⟩ => ⟨trivial,rest⟩⟩

/-- A weaker reading asks whether the striving effects determine
the entire act among its live alternatives, allowing side effects. -/
def realized (q : Scope f Nat) (t : History f W Act) (x : X) (n : Nat) (a : Act) :=
  ∃ w, q.present x w n ∧ t.acts w x a

def visible (q : Scope f Nat) (m : Mechanism f Act K V) (out : Output X K V)
    (x : X) (a : Act) (k : K) :=
  ∃ y, feeds q x y ∧ out x k (m.test a k) = some y

/-- The revealing test can be silent on either side. No demands on
the tests of acts that never occur are necessary. -/
def separates (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K V)
    (out : Output X K V) (x : X) (n : Nat) (a : Act) :=
  ∀ b, realized q t x n b → b ≠ a →
    ∃ k, m.test a k ≠ m.test b k ∧
      (visible q m out x a k ∨ visible q m out x b k)

theorem identifiesIff {a : Act} (act : t.acts w x a)
    (only : ∀ b, t.acts w x b → b = a) :
    (∀ b, realized q t x n b →
      (marks m out (feeds q x) x b = striving q t m out x w ↔ b = a)) ↔
      separates q t m out x n a := by
  rw [measured act only]
  constructor
  · intro identify b live ne
    apply Classical.byContradiction
    intro none
    apply ne
    apply (identify b live).mp
    funext y k v
    apply propext
    constructor
    · rintro ⟨path,hit,rfl⟩
      exact ⟨path,hit,Classical.byContradiction fun diff => none ⟨k,diff,.inr ⟨y,path,hit⟩⟩⟩
    · rintro ⟨path,hit,rfl⟩
      exact ⟨path,hit,Eq.symm (Classical.byContradiction fun diff =>
        none ⟨k,diff,.inl ⟨y,path,hit⟩⟩)⟩
  · intro tests b live
    refine ⟨fun eq => Classical.byContradiction fun ne => ?_,fun e => e ▸ rfl⟩
    obtain ⟨k,diff,showing|showing⟩ := tests b live ne
    · obtain ⟨y,path,hit⟩ := showing
      have on : marks m out (feeds q x) x a y k (m.test a k) := ⟨path,hit,rfl⟩
      rw [← eq] at on
      exact diff on.2.2.symm
    · obtain ⟨y,path,hit⟩ := showing
      have on : marks m out (feeds q x) x b y k (m.test b k) := ⟨path,hit,rfl⟩
      rw [eq] at on
      exact diff on.2.2

/-- Which answers can leave a mark in this subject's striving?
Answers of other actors are not part of the subject's own record. -/
def reported (q : Scope f Nat) (out : Output X K V) (x : X) (i : X × K) (z : V) :=
  i.1 = x ∧ ∃ y, feeds q x y ∧ out x i.2 z = some y

open AnswerPaths

theorem separatesOfCover (h : Ground f) (op : Operation p t m)
    (cover : I.Covers m.uses (decisive (reported q out x)) x)
    {a : Act} (act : t.acts w x a) : separates q t m out x n a := by
  rintro b ⟨v,_,right⟩ ne
  obtain ⟨k,diff,yes⟩ := distinguishes h op (fun _ _ hit => hit.1) cover act right (Ne.symm ne)
  exact ⟨k,diff,yes.imp And.right And.right⟩

/-- Keep the frame, worlds, dates, eligible inputs, answer type and
output rule fixed. Vary the local law and the acts it governs. -/
def recovers (p : Production f) (q : Scope f Nat) (uses : X × K → X × K → Prop)
    (out : Output X K V) (x : X) (n : Nat) :=
  ∀ {B : Type} (u : History f W B) (l : Mechanism f B K V),
    l.uses = uses → Operation p u l →
    ∀ v, q.present x v n → ∀ a, u.acts v x a → ∀ b, realized q u x n b →
      (marks l out (feeds q x) x b = striving q u l out x v ↔ b = a)

/-- The exact structural criterion, including the degenerate case
of only one live history. Its converse constructs a different law,
so a missed chain need not defeat the particular law in use. -/
theorem recoveryIff (h : Ground f) (p : Production f) (m : Mechanism f Act K V)
    {g : X} (divine : Divine f g) (here : q.present x w n) :
    recovers p q m.uses out x n ↔
      I.Covers m.uses (decisive (reported q out x)) x ∨
      ∀ v, q.present x v n → w = v := by
  constructor
  · intro all
    by_cases cover : I.Covers m.uses (decisive (reported q out x)) x
    · exact .inl cover
    right
    intro v live
    apply Classical.byContradiction
    intro ne
    obtain ⟨u,l,edges,test,op,a,b,left,right,diff,hidden⟩ :=
      collision p divine m.causal ne cover
    obtain ⟨_,_,settled⟩ := I.totalOperation h p op
    obtain ⟨_,_,unique⟩ := (settled w x).2
    have only := fun c act => (unique c act).trans (unique a left).symm
    have distinguish := (identifiesIff left only).mp (all u l edges op w here a left)
    obtain ⟨k,unequal,hit⟩ := distinguish b ⟨v,live,right⟩ (Ne.symm diff)
    rw [test,test] at unequal
    obtain ⟨off,off'⟩ := (hidden k).resolve_left unequal
    rcases hit with ⟨y,path,on⟩|⟨y,path,on⟩
    · exact off ⟨rfl,y,path,by rw [test] at on; exact on⟩
    · exact off' ⟨rfl,y,path,by rw [test] at on; exact on⟩
  · intro condition B u l edges op v live a act
    obtain ⟨_,_,settled⟩ := I.totalOperation h p op
    obtain ⟨_,_,unique⟩ := (settled v x).2
    have only := fun c on => (unique c on).trans (unique a act).symm
    apply (identifiesIff act only).mpr
    rcases condition with cover|single
    · exact separatesOfCover h op (by rw [edges]; exact cover) act
    · rintro b ⟨s,on,other⟩ diff
      have eq := (single s on).symm.trans (single v live)
      exact (diff (only _ (eq ▸ other))).elim

/-- An independent description of nature, including whatever
circumstances are intended to be fixed, must at least suffice for
the causal inputs used by the mechanism in this argument. I.29 (total)
alone gives uniqueness within a history only. -/
theorem byInputs (h : Ground f) (op : Operation p t m)
    {v : W} (same : SameInputs t m w v x) :
    striving q t m out x w = striving q t m out x v := by
  obtain ⟨_,root,all⟩ := I.totalOperation h p op
  obtain ⟨a,act,only⟩ := (all w x).2
  have source := (root.1.2 _ (t.divine w).1).trans (root.1.2 _ (t.divine v).1).symm
  have other := I.completeCause op.law act v source same
  obtain ⟨_,_,unique⟩ := (all v x).2
  rw [measured act.1 only,measured other.1 (fun b yes =>
    (unique b yes).trans (unique a other.1).symm)]

/-- To identify an independently specified nature, let it account
for the input setting and let the returning outputs distinguish
exercises. The remaining cost is exact. Two different natures
cannot exercise one and the same act. -/
theorem natureIff (h : Ground f) (op : Operation p t m)
    (inputs : ∀ u v, q.present x u n → q.present x v n →
      nature x u = nature x v → SameInputs t m u v x)
    (read : ∀ u, q.present x u n → ∀ a, t.acts u x a → separates q t m out x n a) :
    (∀ u v, q.present x u n → q.present x v n →
      (striving q t m out x u = striving q t m out x v ↔ nature x u = nature x v)) ↔
    ∀ u v, q.present x u n → q.present x v n → ∀ a, t.acts u x a → t.acts v x a →
      nature x u = nature x v := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  constructor
  · intro same u v left right a now thenAct
    apply (same u v left right).mp
    obtain ⟨_,_,first⟩ := (all u x).2
    obtain ⟨_,_,other⟩ := (all v x).2
    rw [measured now (fun b act => (first b act).trans (first a now).symm),
      measured thenAct (fun b act => (other b act).trans (other a thenAct).symm)]
  · intro identify u v left right
    refine ⟨fun eq => ?_,fun matchName => byInputs h op (inputs u v left right matchName)⟩
    obtain ⟨a,now,only⟩ := (all u x).2
    obtain ⟨b,act,lone⟩ := (all v x).2
    have answer := (identifiesIff now.1 only).mpr (read u left a now.1) b ⟨v,right,act.1⟩
    have matchAct := answer.mp ((measured act.1 lone).symm.trans eq.symm)
    exact identify u v left right a now.1 (matchAct ▸ act.1)

end ActualEssence
open ActualEssence

/-- III.7 in a reading of actual essence as the disposition
exercised here, with its entire range of responses. The return lemma
of III.6 supplies a contribution which feeds back. Registering such links
among the tests is an additional bridge. I.36 (observations) gives an effective output
and I.29 (total) identifies the act behind the test answers. Numerical
identification has both a test for the current law and a structural
criterion uniform across all laws using these inputs. -/
theorem p7 (h : Ground f) (op : Operation p t m) (laws : DatedLaws q)
    {members : X → Prop} (supply : supplied q members)
    (lossOfSupply : Sustaining.withdrawal q members x)
    (out : Output X K V)
    (register : ∀ y, feeds q x y → ∃ k, ∀ v, out x k v = some y)
    (here : q.present x w n) :
    (∃ y k v, striving q t m out x w y k v ∧
      DifferentOutput (probe q t m out w) x y ∧ f.cause x y ∧ f.needs y x ∧ q.present y w n) ∧
    ∃ a, t.acts w x a ∧ (∀ b, t.acts w x b → b = a) ∧
      striving q t m out x w = marks m out (feeds q x) x a ∧
      (marks m out (fun _ => True) x a = striving q t m out x w ↔
        ∀ k y, out x k (m.test a k) = some y → feeds q x y) ∧
      ((∀ b, realized q t x n b →
        (marks m out (feeds q x) x b = striving q t m out x w ↔ b = a)) ↔
        separates q t m out x n a) ∧
      (recovers p q m.uses out x n ↔
        I.Covers m.uses (AnswerPaths.decisive (reported q out x)) x ∨
        ∀ v, q.present x v n → w = v) := by
  obtain ⟨z,edge,back⟩ := contributesOfWithdrawal supply lossOfSupply
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨a,act,only⟩ := (all w x).2
  have path : feeds q x z := ⟨edge,back⟩
  have read : ReadsPower p (· = x) (probe q t m out w) :=
    reads path (register _ path) ⟨a,act.1⟩
  obtain ⟨y,diff,cause,needs⟩ := I.probeEffect h p locality read x rfl
  obtain ⟨⟨k,v⟩,gap⟩ := diff
  have report : striving q t m out x w y k v := Classical.byContradiction fun no =>
    gap (iff_of_false no (fun ⟨_,impossible,_⟩ => impossible))
  have present : q.present y w n := by
    obtain ⟨_,rfl,feeds,_⟩ := report
    exact laws.transmits _ _ feeds.1.2.2.1 _ _ here
  refine ⟨⟨y,k,v,report,⟨(k,v),gap⟩,cause,needs,present⟩,a,act.1,only,
    measured act.1 only,?_,identifiesIff act.1 only,recoveryIff h p m (t.divine w) here⟩
  rw [measured act.1 only,allIff]

end Ethica.Proofs.III
