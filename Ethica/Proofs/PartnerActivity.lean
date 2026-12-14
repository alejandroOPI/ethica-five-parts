import Ethica.Proofs.ActualEssence
import Ethica.Proofs.HumanEssence

namespace Ethica.Proofs.III.PartnerActivity

open I II.HumanEssence PartII ActualEssence AnswerPaths

variable {X A W Act K V : Type} {f : Frame X A W} {q : Scope f Nat}
  {x y : X} {w v : W} {n : Nat} {p : Production f}
  {t : History f W Act} {m : Mechanism f Act K V}
  {out : Output X K V} {members : X → Prop}

/-- The return path carries conceptual requirements in reverse. -/
theorem involves (a4 : I.A4 f) (path : Path (Link q) x y) : Involves f y x := by
  induction path with
  | edge link => exact .via (a4 _ _ link.2.2.2) (.self _)
  | step link _ ih => exact ih.trans (.via (a4 _ _ link.2.2.2) (.self _))

/-- If occurrence in a world means occurrence at some date, a
returning recipient meets both II.D2 tests. The dates themselves
need not be part of a concept. -/
theorem reciprocal (a4 : I.A4 f) (laws : DatedLaws q) (partner : feeds q x y)
    (subject : ∀ u, f.holds u x ↔ ∃ j, q.present x u j)
    (recipient : ∀ u, f.holds u y ↔ ∃ j, q.present y u j) :
    y ≠ x ∧ Reciprocal f y x := by
  refine ⟨Ne.symm partner.1.1,?_,involves a4 partner.2,involves a4 (.edge partner.1)⟩
  intro u
  rw [subject,recipient]
  exact ⟨fun ⟨j,on⟩ => ⟨j,Sustaining.transmits laws partner.2 u j on⟩,
    fun ⟨j,on⟩ => ⟨j,laws.transmits _ _ partner.1.2.2.1 u j on⟩⟩

/-- A candidate description of a thing by what its specified
constituents do. In the application the members are all direct
recipients with a path back, which excludes the subject itself. -/
def activity (t : History f W Act) (members : X → Prop) (w : W) (y : X) (a : Act) :=
  members y ∧ t.acts w y a

/-- The members' acts determine the subject's act. -/
theorem fromMembers (h : Ground f) (op : Operation p t m)
    (cover : I.Covers m.uses (fun i => members i.1) x)
    (same : activity t members w = activity t members v)
    {a b : Act} (left : t.acts w x a) (right : t.acts v x b) : a = b := by
  refine I.fromRecord h p op cover ?_ left right
  funext y k z
  apply propext
  constructor
  · rintro ⟨mem,c,act,eq⟩
    exact ⟨mem,c,((congrFun (congrFun same y) c).to_iff.mp ⟨mem,act⟩).2,eq⟩
  · rintro ⟨mem,c,act,eq⟩
    exact ⟨mem,c,((congrFun (congrFun same y) c).to_iff.mpr ⟨mem,act⟩).2,eq⟩

/-- A decisive question anywhere on a varying path from a member
must disclose a difference in the subject's own returning answers. -/
theorem fromStriving (h : Ground f) (op : Operation p t m)
    (cover : ∀ y, members y → I.Covers m.uses (decisive (reported q out x)) y)
    (same : striving q t m out x w = striving q t m out x v) :
    activity t members w = activity t members v := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  have fixed (y) (mem : members y) (a b) (left : t.acts w y a) (right : t.acts v y b) :
      a = b := by
    apply Classical.byContradiction
    intro diff
    obtain ⟨c,start,steps⟩ := I.traceActs h p op left right diff
    obtain ⟨j,hit⟩ := cover _ mem c start fun k => (steps k).1
    have varies := (steps j).2
    generalize c j = i at hit varies
    obtain ⟨z,k⟩ := i
    obtain ⟨l,first,unique⟩ := (all w z).2
    obtain ⟨r,last,only⟩ := (all v z).2
    apply variation h op first.1 last.1 varies
    apply hit
    · rintro ⟨eq,d,path,output⟩
      change z = x at eq
      subst z
      have on : striving q t m out x w d k (m.test l k) :=
        ⟨x,rfl,path,output,l,first.1,rfl⟩
      rw [same,measured last.1 only] at on
      exact variation h op first.1 last.1 varies on.2.2.symm
    · rintro ⟨eq,d,path,output⟩
      change z = x at eq
      subst z
      have on : striving q t m out x v d k (m.test r k) :=
        ⟨x,rfl,path,output,r,last.1,rfl⟩
      rw [← same,measured first.1 unique] at on
      exact variation h op first.1 last.1 varies on.2.2
  funext y a
  apply propext
  constructor
  · rintro ⟨mem,act⟩
    obtain ⟨b,does,_⟩ := (all v y).2
    exact ⟨mem,(fixed y mem a b act does.1).symm ▸ does.1⟩
  · rintro ⟨mem,act⟩
    obtain ⟨b,does,_⟩ := (all w y).2
    exact ⟨mem,fixed y mem b a does.1 act ▸ does.1⟩

/-- Compare the three descriptions on live histories, allowing
any local law on the given inputs. No member's act is defined
in terms of striving. -/
def agreement (p : Production f) (q : Scope f Nat) (uses : X × K → X × K → Prop)
    (out : Output X K V) (x : X) (members : X → Prop) (n : Nat) :=
  ∀ {B : Type} (u : History f W B) (l : Mechanism f B K V),
    l.uses = uses → Operation p u l → ∀ w v, q.present x w n → q.present x v n →
    ∀ a b, u.acts w x a → u.acts v x b →
      (striving q u l out x w = striving q u l out x v ↔ a = b) ∧
      (activity u members w = activity u members v ↔ a = b)

theorem sufficient (h : Ground f)
    (supply : I.Covers m.uses (fun i => members i.1) x)
    (back : ∀ y, members y → I.Covers m.uses (decisive (reported q out x)) y) :
    agreement p q m.uses out x members n := by
  intro B u l edges op s r _ _ a b left right
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨_,_,one⟩ := (all s x).2
  obtain ⟨_,_,two⟩ := (all r x).2
  have record : a = b → striving q u l out x s = striving q u l out x r := by
    intro eq
    rw [measured left (fun _ act => (one _ act).trans (one _ left).symm),
      measured right (fun _ act => (two _ act).trans (two _ right).symm),eq]
  rw [← edges] at supply back
  have recover := fun same => fromMembers h op supply same left right
  have read := fromStriving (w := s) (v := r) h op back
  exact ⟨⟨fun eq => recover (read eq),record⟩,⟨recover,fun eq => read (record eq)⟩⟩

/-- If a subject's input chain can avoid all members, vary the
subject without changing any member's activity. The two values
are needed since a singleton answer type forces all acts to agree. -/
theorem independentSubject (h : Ground f) (p : Production f) (different : w ≠ v)
    (values : ∃ a b : V, a ≠ b)
    (miss : ¬ I.Covers m.uses (fun i => members i.1) x) :
    ∃ (u : History f W (K → V)) (l : Mechanism f (K → V) K V),
      l.uses = m.uses ∧ Operation p u l ∧ activity u members w = activity u members v ∧
      ∃ a b, u.acts w x a ∧ u.acts v x b ∧ a ≠ b := by
  let seen := fun (i : X × K) (_ : V) => members i.1
  have avoids : ¬ I.Covers m.uses (decisive seen) x := by
    intro covers
    apply miss
    intro c start steps
    obtain ⟨j,hit⟩ := covers c start steps
    obtain ⟨a,b,ne⟩ := values
    exact ⟨j,Classical.byContradiction fun no => ne (hit a b no no)⟩
  obtain ⟨_,root⟩ := I.root h
  obtain ⟨u,l,edges,_,op,a,b,left,right,diff,hidden⟩ :=
    collisionAcross p root.1.1 m.causal different avoids
  have eq (y) (mem : members y) (c d) (first : u.acts w y c) (last : u.acts v y d) : c = d :=
    funext fun k => (hidden y c d first last k).resolve_right (fun no => no.1 mem)
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  refine ⟨u,l,edges,op,?_,a,b,left,right,diff⟩
  funext y c
  obtain ⟨d,first,_⟩ := (all w y).2
  obtain ⟨e,last,_⟩ := (all v y).2
  apply propext
  exact ⟨fun ⟨mem,on⟩ => ⟨mem,(eq y mem c e on last.1).symm ▸ last.1⟩,
    fun ⟨mem,on⟩ => ⟨mem,eq y mem d c first.1 on ▸ first.1⟩⟩

/-- In the opposite direction the member's act changes while
all the subject's returning marks stay the same. -/
theorem independentMember (h : Ground f) (p : Production f) (different : w ≠ v)
    (miss : ¬ I.Covers m.uses (decisive (reported q out x)) y) :
    ∃ (u : History f W (K → V)) (l : Mechanism f (K → V) K V),
      l.uses = m.uses ∧ Operation p u l ∧
      striving q u l out x w = striving q u l out x v ∧
      ∃ a b, u.acts w y a ∧ u.acts v y b ∧ a ≠ b := by
  obtain ⟨_,root⟩ := I.root h
  obtain ⟨u,l,edges,test,op,a,b,left,right,diff,hidden⟩ :=
    collisionAcross p root.1.1 m.causal different miss
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨c,first,one⟩ := (all w x).2
  obtain ⟨d,last,two⟩ := (all v x).2
  refine ⟨u,l,edges,op,?_,a,b,left,right,diff⟩
  rw [measured first.1 one,measured last.1 two]
  funext z k value
  unfold marks
  rw [test,test]
  rcases hidden x c d first.1 last.1 k with same|⟨off,silent⟩
  · rw [same]
  · apply propext
    exact iff_of_false (fun ⟨path,hit,eq⟩ => off ⟨rfl,z,path,eq.symm ▸ hit⟩)
      (fun ⟨path,hit,eq⟩ => silent ⟨rfl,z,path,eq.symm ▸ hit⟩)

/-- Exact cost of identifying the subject's act both by its
returning effects and by the activity of the chosen members.
Each direction of coverage has its own countermodel. -/
theorem agreementIff (h : Ground f) (p : Production f) (m : Mechanism f Act K V)
    (values : ∃ a b : V, a ≠ b) (different : w ≠ v)
    (first : q.present x w n) (last : q.present x v n) :
    agreement p q m.uses out x members n ↔
      I.Covers m.uses (fun i => members i.1) x ∧
      ∀ y, members y → I.Covers m.uses (decisive (reported q out x)) y := by
  refine ⟨fun agree => ⟨?_,?_⟩,fun ⟨forward,back⟩ => sufficient h forward back⟩
  · apply Classical.byContradiction
    intro miss
    obtain ⟨u,l,edges,op,same,a,b,left,right,diff⟩ :=
      independentSubject (m := m) h p different values miss
    exact diff ((agree u l edges op w v first last a b left right).2.mp same)
  · intro y mem
    apply Classical.byContradiction
    intro miss
    obtain ⟨u,l,edges,op,same,a,b,left,right,diff⟩ :=
      independentMember (m := m) h p different miss
    obtain ⟨_,_,all⟩ := I.totalOperation h p op
    obtain ⟨c,now,_⟩ := (all w x).2
    obtain ⟨d,later,_⟩ := (all v x).2
    obtain ⟨reports,acts⟩ := agree u l edges op w v first last c d now.1 later.1
    have eq := acts.mpr (reports.mp same)
    have also : u.acts v y a := ((congrFun (congrFun eq y) a).to_iff.mp ⟨mem,left⟩).2
    obtain ⟨_,_,only⟩ := (all v y).2
    exact diff ((only _ also).trans (only _ right).symm)

/-- Apply III.7 to a particular subject. The network supplies an
actual returning contribution. The description compared with it
records only the activities of other actors, each meeting the
existential and conceptual tests of II.D2. -/
theorem identification (h : Ground f) (op : Operation p t m) (laws : DatedLaws q)
    (supply : Sustaining.supplied q members) (loss : Sustaining.withdrawal q members x)
    (register : ∀ y, feeds q x y → ∃ k, ∀ z, out x k z = some y)
    (here : q.present x w n)
    (dates : ∀ y, y = x ∨ feeds q x y → ∀ s, f.holds s y ↔ ∃ j, q.present y s j)
    (through : I.Covers m.uses (fun i => feeds q x i.1) x)
    (back : ∀ y, feeds q x y → I.Covers m.uses (decisive (reported q out x)) y) :
    (∃ y k z, feeds q x y ∧ striving q t m out x w y k z ∧ q.present y w n) ∧
    (∀ y, feeds q x y → y ≠ x ∧ Reciprocal f y x) ∧
    ∀ v, q.present x v n →
      (striving q t m out x w = striving q t m out x v ↔
        activity t (feeds q x) w = activity t (feeds q x) v) := by
  obtain ⟨⟨y,k,z,hit,_,_,_,live⟩,a,act,_⟩ :=
    III.p7 h op laws supply loss out register here
  have via : feeds q x y := by
    obtain ⟨_,rfl,path,_⟩ := hit
    exact path
  refine ⟨⟨y,k,z,via,hit,live⟩,fun d edge => reciprocal h.cognition laws edge
    (dates x (.inl rfl)) (dates d (.inr edge)),?_⟩
  intro v on
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨b,other,_⟩ := (all v x).2
  obtain ⟨returns,partners⟩ :=
    sufficient h through back t m rfl op w v here on a b act other.1
  exact returns.trans partners.symm

end Ethica.Proofs.III.PartnerActivity
