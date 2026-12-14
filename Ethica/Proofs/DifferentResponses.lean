import Ethica.Proofs.FellowFeeling
import Ethica.Proofs.Attribution
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.III

open I II PartII PartIII Affect Imagery BodilyDispositions FellowFeeling

variable {X A W O D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {v : Observer i D} {r : CausalAccount f}
  {d : Trials o Nat} {other : Trials v Nat} {x z e a : X} {n : Nat}

namespace DifferentResponses

/-- An additional participant in the exercised rule distinguishes
a bodily condition. Its presence elsewhere in the world does not
by itself count. -/
def standing (d : Trials o Nat) (r : CausalAccount f) (z : X) (n : Nat) (e : X) :=
  IdeaEvents.input r (d.date n) z e

def shownHere (d : Trials o Nat) (n : Nat) (e x : X) :=
  presents d o.subject Eq (fun _ _ => False) n e n x

theorem present (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date n o.subject x e) :
    IncludesNature f e o.subject ∧ IncludesNature f e x ∧ shownHere d n e x := by
  have sides := II.p16 h.cognition (physical d.event r d.date n) hit
  refine ⟨sides.1,sides.2.1,(II.p17 d h reg hit (.inr rfl) ⟨e,rfl⟩
    (Nat.le_refl n) ?_).mpr (fun k key => ⟨e,hit.1,key⟩)⟩
  rintro ⟨_,_,bad⟩
  exact bad

/-- One movement can be elicited by either input alone.
The inputs interfere when combined. Other movements may test
the standing condition but do not consult the external cue. -/
structure Interference (p : Constitution Bool) (site : p.body.a.Entity) : Prop where
  alternatives : ∀ pos neg, p.rule site pos neg ↔
    ∃ b : Bool, pos = (· = b) ∧ neg = (· = !b)
  rest : ∀ e, e ≠ site → ∀ pos neg, p.rule e pos neg → ¬ pos false ∧ ¬ neg false

def signs (held cue : Prop) (k : Bool) := if k then held else cue

def conditioned (p : Constitution Bool) (held : Prop) : Disposition Unit where
  State := p.body.State
  a := p.body.a
  state stimulus := p.body.state (signs held (stimulus ()))
  fixed := p.body.fixed

def change (p : Constitution Bool) (held cue : Prop) :=
  (conditioned p held).change (fun _ => cue)

namespace Interference

variable {p : Constitution Bool} {site : p.body.a.Entity} (law : Interference p site)
include law

theorem available (held cue : Prop) :
    p.body.available (signs held cue) site ↔ (cue ∧ ¬ held) ∨ (held ∧ ¬ cue) := by
  rw [p.realizes]
  constructor
  · rintro ⟨pos,neg,ok,on,off⟩
    obtain ⟨k,rfl,rfl⟩ := (law.alternatives _ _).mp ok
    cases k
    · exact .inl ⟨on false rfl,off true rfl⟩
    exact .inr ⟨on true rfl,off false rfl⟩
  rintro (⟨yes,no⟩|⟨yes,no⟩)
  · exact ⟨_,_,(law.alternatives _ _).mpr ⟨false,rfl,rfl⟩,
      by rintro _ rfl; exact yes,by rintro _ rfl; exact no⟩
  exact ⟨_,_,(law.alternatives _ _).mpr ⟨true,rfl,rfl⟩,
    by rintro _ rfl; exact yes,by rintro _ rfl; exact no⟩

theorem stable (held cue otherCue : Prop) (e) (ne : e ≠ site) :
    p.body.available (signs held cue) e → p.body.available (signs held otherCue) e := by
  rw [p.realizes,p.realizes]
  rintro ⟨pos,neg,ok,on,off⟩
  refine ⟨pos,neg,ok,?_,?_⟩
  · rintro (_|_) key
    · exact ((law.rest e ne _ _ ok).1 key).elim
    exact on true key
  rintro (_|_) key
  · exact ((law.rest e ne _ _ ok).2 key).elim
  exact off true key

/-- The change of one movement yields a strict change of bodily
capacity, hence the sign of the affect by III.11. -/
theorem response {cue : Prop} (yes : cue) (held : Prop) :
    (seeks (change p held cue) ↔ ¬ held) ∧ (avoids (change p held cue) ↔ held) := by
  have step (a b : Prop) (off : ¬ p.body.available (signs held a) site)
      (on : p.body.available (signs held b) site) :
      p.body.number (signs held a) < p.body.number (signs held b) := by
    refine (freshMovement (p.body.a.countBody _) (p.body.a.countBody _)
      (fun e hit => law.stable held a b e (fun eq => off (eq ▸ hit)) hit)).mpr ⟨site,on,off⟩
  obtain ⟨up,down,_⟩ := (conditioned p held).direction (fun _ => cue)
  rw [change,up,down]
  by_cases present : held
  · have less := step cue False
      (fun on => by rcases (law.available _ _).mp on with h|h
                    · exact h.2 present
                    exact h.2 yes)
      ((law.available _ _).mpr (.inr ⟨present,id⟩))
    exact ⟨iff_of_false (Nat.not_lt_of_ge (Nat.le_of_lt less)) (fun no => no present),
      iff_of_true less present⟩
  have less := step False cue
    (fun on => by rcases (law.available _ _).mp on with h|h
                  · exact h.1
                  exact present h.1)
    ((law.available _ _).mpr (.inl ⟨yes,present⟩))
  exact ⟨iff_of_true less present,
    iff_of_false (Nat.not_lt_of_ge (Nat.le_of_lt less)) present⟩

end Interference

/-- The sign that changes is supplied by a present joint affection.
The comparison removes that sign, leaving the conditioning input
fixed. The same rule book can be used at different dates. -/
def reply (p : Constitution Bool) (d : Trials o Nat) (r : CausalAccount f)
    (z x : X) (n : Nat) (e : X) : V.Context Unit X X where
  joy _ := seeks (change p (standing d r z n e) (shownHere d n e x))
  sadness _ := avoids (change p (standing d r z n e) (shownHere d n e x))
  withIdea _ := shownHere d n e
  presents := Eq

theorem signsIff {p : Constitution Bool} {site : p.body.a.Entity}
    (law : Interference p site) (h : Ground f) (reg : d.Registered r o.subject)
    (hit : contact d.event r d.date n o.subject x e) (z : X) :
    ((reply p d r z x n e).love x () ↔ ¬ standing d r z n e) ∧
    ((reply p d r z x n e).hate x () ↔ standing d r z n e) := by
  have yes := (present h reg hit).2.2
  have cause : (reply p d r z x n e).cause x () := ⟨_,yes,rfl⟩
  have test := law.response yes (standing d r z n e)
  exact ⟨(and_iff_left cause).trans test.1,(and_iff_left cause).trans test.2⟩

/-- A local use of Postulate III. The object is a participant in
each of the sampled affections. Each kind requiring the standing
input is already in the initial stock. At most k kinds are in
that stock, while the repertoire contains at least k + 1. -/
structure Series (d : Trials o Nat) (r : CausalAccount f) (x z : X) (k : Nat) : Prop where
  many : d.receives r o.subject (k+1)
  bound : ¬ Fits (received d.event r d.date 0 o.subject) (k+1)
  common : ∀ t e, received d.event r d.date t o.subject e →
    contact d.event r d.date t o.subject x e
  confined : ∀ t e, received d.event r d.date t o.subject e → standing d r z t e →
    received d.event r d.date 0 o.subject e

theorem Series.later {k : Nat} (series : Series d r x z k) :
    ∃ t e, 0 < t ∧ contact d.event r d.date t o.subject x e ∧
      ¬ received d.event r d.date 0 o.subject e ∧ ¬ standing d r z t e := by
  obtain ⟨family,all,inj⟩ := series.many
  have fresh : ∃ j, ¬ received d.event r d.date 0 o.subject (family j) :=
    Classical.byContradiction fun none => series.bound
      ⟨family,fun j => Classical.byContradiction fun no => none ⟨j,no⟩,inj⟩
  obtain ⟨j,no⟩ := fresh
  obtain ⟨t,hit⟩ := all j
  exact ⟨t,_,Nat.pos_of_ne_zero (fun eq => no (eq ▸ hit)),series.common t _ hit,
    no,fun used => no (series.confined t _ hit used)⟩

end DifferentResponses

open DifferentResponses

/-- III.51. Both contrasts concern one external object. The same
clock and causal account serve both bodies. Only the first
person needs the temporal variety used in the proof. -/
theorem p51 {p : Constitution Bool} {site : p.body.a.Entity}
    (law : Interference p site) (h : Ground f)
    (first : d.Registered r o.subject) (second : other.Registered r v.subject)
    (distinct : o.subject ≠ v.subject) (together : d.date 0 = other.date 0)
    {k : Nat} (series : Series d r x z k)
    (left : contact d.event r d.date 0 o.subject x e)
    (right : contact other.event r other.date 0 v.subject x a)
    (on : standing d r z 0 e) (off : ¬ standing other r z 0 a) :
    Fits d.able (k+1) ∧
    (o.subject ≠ v.subject ∧ d.date 0 = other.date 0 ∧ e ≠ a ∧
      (reply p d r z x 0 e).hate x () ∧ (reply p other r z x 0 a).love x ()) ∧
    ∃ t b, 0 < t ∧ e ≠ b ∧ contact d.event r d.date t o.subject x b ∧
      (reply p d r z x t b).love x () := by
  have ne : e ≠ a := by
    intro eq
    apply off
    unfold standing at *
    rwa [← together,← eq]
  obtain ⟨t,b,later,hit,no,free⟩ := series.later
  exact ⟨(II.byRegisteredTrials d h first series.many).1,
    ⟨distinct,together,ne,(signsIff law h first left z).2.mpr on,
      (signsIff law h second right z).1.mpr off⟩,
    t,b,later,fun eq => no ⟨x,eq ▸ left⟩,hit,(signsIff law h first hit z).1.mpr free⟩

end Ethica.Proofs.III
