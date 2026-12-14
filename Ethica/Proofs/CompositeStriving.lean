import Ethica.Proofs.PartnerActivity
import Ethica.Proofs.PartKnowledge

namespace Ethica.Proofs.III.CompositeStriving

open I II II.IdeaParts PartII ActualEssence AnswerPaths

variable {X A W K V Act J : Type} {f : Frame X A W} {i : Ideas f}
  {body part : X} {q : Scope f Nat} {m : Mechanism f Act K V}
  {t : History f W Act} {out : Output X K V} {p : Production f}
  {w v : W} {n : Nat} {members : X → Prop}

/-- Only the strict priority in II.15's conclusion is needed.
A direct recipient in III.6 cannot be such a part. -/
theorem noRecipient (a4 : I.A4 f)
    (strict : Strict i (i.idea part) (i.idea body)) :
    ¬ Link q body part :=
  fun edge => strict.2.1 (.edge (II.p7Edge a4 i edge.2.2.2))

/-- The same restriction applies arbitrarily far up a chain of
inputs to a question of the part. Each step is an actual causal
edge in the direction from the input to the question. -/
theorem avoids (a4 : I.A4 f)
    (strict : Strict i (i.idea part) (i.idea body)) (c : Nat → X × K)
    (start : (c 0).1 = part) (steps : ∀ j, m.uses (c (j+1)) (c j)) :
    ∀ j, (c j).1 ≠ body := by
  have past (j) : Path f.cause (c (j+1)).1 part := by
    induction j with
    | zero => exact .edge (start ▸ m.causal _ _ (steps 0))
    | succ j ih => exact .step (m.causal _ _ (steps (j+1))) ih
  rintro (_|j) eq
  · have same := start.symm.trans eq
    rw [same] at strict
    exact strict.2.1 strict.1
  · exact strict.2.1 (II.p7Forward a4 i (eq ▸ past j))

/-- With two possible answers, a question outside the body cannot
be decisive for its returning record. Thus covering a proper part
by that record rules out every infinite input chain from the part. -/
theorem groundedPart (a4 : I.A4 f) (values : ∃ a b : V, a ≠ b)
    (strict : Strict i (i.idea part) (i.idea body))
    (cover : I.Covers m.uses (decisive (reported q out body)) part) :
    GroundedAt m part := by
  rintro ⟨c,start,steps⟩
  obtain ⟨j,hit⟩ := cover c start steps
  obtain ⟨a,b,ne⟩ := values
  have away := avoids (m := m) a4 strict c start steps j
  exact ne (hit a b (fun yes => away yes.1) (fun yes => away yes.1))

/-- The two directions of the III.7 test collapse to grounding
when every selected member is strictly prior. No bound on the
number of members or on the lengths of finite paths is needed. -/
theorem cost (h : Ground f) (p : Production f) (m : Mechanism f Act K V)
    (strict : ∀ z, members z → Strict i (i.idea z) (i.idea body))
    (values : ∃ a b : V, a ≠ b) (different : w ≠ v)
    (first : q.present body w n) (last : q.present body v n) :
    PartnerActivity.agreement p q m.uses out body members n ↔
      GroundedAt m body ∧ ∀ z, members z → GroundedAt m z := by
  rw [PartnerActivity.agreementIff h p m values different first last]
  constructor
  · rintro ⟨through,back⟩
    have fixed (z) (mem : members z) :=
      groundedPart h.cognition values (strict z mem) (back z mem)
    refine ⟨?_,fixed⟩
    rintro ⟨c,start,steps⟩
    obtain ⟨j,hit⟩ := through c start steps
    exact fixed _ hit ⟨fun k => c (j+k),rfl,fun k => steps (j+k)⟩
  · rintro ⟨fixed,parts⟩
    exact ⟨fun c start steps => (fixed ⟨c,start,steps⟩).elim,
      fun z mem c start steps => (parts z mem ⟨c,start,steps⟩).elim⟩

/-- Hence on a single permitted law the uniform identification
could only compare constant acts. This applies even to histories
in which the body is absent from the dated calendar. -/
theorem rigidity (h : Ground f) (op : Operation p t m)
    (strict : ∀ z, members z → Strict i (i.idea z) (i.idea body))
    (values : ∃ a b : V, a ≠ b) (different : w ≠ v)
    (first : q.present body w n) (last : q.present body v n)
    (same : PartnerActivity.agreement p q m.uses out body members n) :
    ∃ g, Root f g ∧ Stable t g body ∧ ∀ z, members z → Stable t g z := by
  obtain ⟨whole,parts⟩ := (cost h p m strict values different first last).mp same
  obtain ⟨g,root,fixed,_⟩ := I.stableHistories h p op
  exact ⟨g,root,fixed _ whole,fun z mem => fixed z (parts z mem)⟩

open II.PartKnowledge

variable {L U M R B : Type} {a : Profile W X U M R} {children : J → L → X}
  {rule : Mechanism f Act (J × L) R} {send : Output X (J × L) R}
  {carrier : X} {context : W → B}

/-- II.24 distinguishes the disposition of the present occupant
from the later motion of an individual that has left. Each test
of the carrier reports one current transmission. This is a bridge
between two accounts of activity, with no reference to striving. -/
def communicates (a : Profile W X U M R) (children : J → L → X)
    (t : History f W Act) (rule : Mechanism f Act (J × L) R) (carrier : X) :=
  ∀ s b, t.acts s carrier b → ∀ j k, rule.test b (j,k) = a.form children s j k

theorem formIff (h : Ground f) (op : Operation p t rule)
    (reports : communicates a children t rule carrier)
    (through : I.Covers rule.uses (fun i => i.1 = carrier) body)
    (back : I.Covers rule.uses (decisive (reported q send body)) carrier)
    (first : q.present body w n) (last : q.present body v n) :
    striving q t rule send body w = striving q t rule send body v ↔
      a.form children w = a.form children v := by
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨b,left,_⟩ := (all w body).2
  obtain ⟨d,right,_⟩ := (all v body).2
  have cover (z : X) (eq : z = carrier) :
      I.Covers rule.uses (decisive (reported q send body)) z := eq.symm ▸ back
  obtain ⟨returns,acts⟩ := PartnerActivity.sufficient (members := (· = carrier))
    h through cover t rule rfl op w v first last b d left.1 right.1
  rw [returns,← acts]
  obtain ⟨c,now,only⟩ := (all w carrier).2
  obtain ⟨e,thenAct,unique⟩ := (all v carrier).2
  constructor
  · intro eq
    have other : t.acts v carrier c :=
      ((congrFun (congrFun eq carrier) c).to_iff.mp ⟨rfl,now.1⟩).2
    exact funext fun j => funext fun k =>
      (reports w c now.1 j k).symm.trans (reports v c other j k)
  · intro same
    have eq : c = e := by
      apply op.separate
      rintro ⟨j,k⟩
      rw [reports w c now.1,reports v e thenAct.1,same]
    subst e
    funext z u
    apply propext
    constructor
    · rintro ⟨rfl,act⟩
      exact ⟨rfl,(only _ act).symm ▸ thenAct.1⟩
    · rintro ⟨rfl,act⟩
      exact ⟨rfl,(unique _ act).symm ▸ now.1⟩

/-- An actual replacement leaves the returning contribution
unchanged while the old individual's motion can change. -/
theorem replacement (h : Ground f) (op : Operation p t rule)
    (reports : communicates a children t rule carrier)
    (through : I.Covers rule.uses (fun i => i.1 = carrier) body)
    (back : I.Covers rule.uses (decisive (reported q send body)) carrier)
    (first : q.present body w n) (dated : ∀ s, f.holds s body → q.present body s n)
    (swap : Replaceable f body a children context w) :
    Missing (striving q t rule send body) (a.individual children w) w :=
  hiddenMotion swap (fun s live _ same =>
    (formIff h op reports through back first (dated s live)).mpr same)

end Ethica.Proofs.III.CompositeStriving
