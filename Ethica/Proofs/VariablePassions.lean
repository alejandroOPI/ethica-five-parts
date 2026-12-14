import Ethica.Proofs.DifferentResponses
import Ethica.Proofs.KindsOfAffect
import Ethica.Proofs.PassiveAgreement

namespace Ethica.Proofs.IV

open I II III PartII PartIII Affect BodilyDispositions FellowFeeling DifferentResponses

variable {X A W O D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {v : Observer i D} {r : CausalAccount f}
  {d : Trials o Nat} {other : Trials v Nat} {x z e a : X} {n : Nat}
  {p : Constitution Bool} {site : p.body.a.Entity}

namespace VariablePassions

/-- Read the conditioning input before asking whether the
other contributors have played their part in the encounter. -/
def ready (r : CausalAccount f) (z e : X) (w : W) :=
  (∃ req, r.rule e req ∧ req z) ∧ r.exerts w z e

/-- Keep all contributions of the recipient and even the
availability of the conditioning input fixed. -/
def state (r : CausalAccount f) (who z e : X) (w : W) :=
  (r.exerts w who,ready r z e w)

/-- A response test on the independent inputs to the III.51
mechanism. In alternative histories this need not be an actual
perception of the object. -/
def test (p : Constitution Bool) (r : CausalAccount f) (z x e : X) (w : W) :=
  change p (ready r z e w) (r.exerts w x e)

def passive (p : Constitution Bool) (r : CausalAccount f) (who z x e : X) (w : W) :=
  ¬ Profiles.Settled (state r who z e) (test p r z x e) w

def openInput (r : CausalAccount f) (who z x e : X) (w : W) :=
  ∃ u, state r who z e w = state r who z e u ∧ ¬ r.exerts u x e

theorem passiveIff (law : Interference p site) {who : X} {w : W}
    (yes : r.exerts w x e) :
    passive p r who z x e w ↔ openInput r who z x e w := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro shut
    apply no
    intro u eq
    have on : r.exerts u x e := Classical.byContradiction fun missing =>
      shut ⟨u,eq,missing⟩
    unfold test
    rw [show ready r z e w = ready r z e u from congrArg Prod.snd eq,
      propext (iff_of_true yes on)]
  rintro ⟨u,same,off⟩ settled
  have neutral : test p r z x e u = ⟨0,0⟩ := by
    unfold test
    rw [eq_false off]
    simp [change,Disposition.change]
  have eq := (settled u same).trans neutral
  have changed := law.response yes (ready r z e w)
  change (seeks (test p r z x e w) ↔ _) ∧ (avoids (test p r z x e w) ↔ _) at changed
  rw [eq] at changed
  exact ((changed.1.mpr (fun held => Nat.lt_irrefl 0 (changed.2.mpr held))) :
    (0 : Nat) < 0) |> Nat.lt_irrefl 0

/-- Compare the actual reply with the two-input response test.
Only at the sampled encounter do we ask availability of the
condition to coincide with its participation. -/
def witnessed (d : Trials o Nat) (r : CausalAccount f) (z x : X) (n : Nat) (e : X) :=
  (ready r z e (d.date n) → standing d r z n e) ∧
  openInput r o.subject z x e (d.date n)

def initial (p : Constitution Bool) (r : CausalAccount f) (z e : X) (w : W) :=
  p.body.available (DifferentResponses.signs (ready r z e w) False)

theorem encounter (law : Interference p site) (h : Ground f)
    (reg : d.Registered r o.subject) (hit : contact d.event r d.date n o.subject x e)
    (check : witnessed d r z x n e) :
    passive p r o.subject z x e (d.date n) ∧
    change p (standing d r z n e) (shownHere d n e x) = test p r z x e (d.date n) ∧
    (initial p r z e (d.date n) site ↔ standing d r z n e) ∧
    ∀ {T : Type} (questions : T → X → Prop) k,
      KindsOfAffect.feature f questions x k → KindsOfAffect.feature f questions e k := by
  obtain ⟨_,source,shown⟩ := DifferentResponses.present h reg hit
  obtain ⟨_,_,_,_,_,need,on⟩ := hit
  have cue := on x need
  have held : ready r z e (d.date n) ↔ standing d r z n e := by
    refine ⟨check.1,?_⟩
    rintro ⟨req,rule,key,acts⟩
    exact ⟨⟨req,rule,key⟩,acts _ key⟩
  refine ⟨(passiveIff law cue).mpr check.2,?_,?_,?_⟩
  · unfold test
    rw [propext held,propext (iff_of_true shown cue)]
  · unfold initial
    rw [law.available]
    simp [held]
  rintro T questions k ⟨y,included,positive⟩
  exact ⟨y,source.2 (.inl y) included,positive⟩

/-- The operational contrast suffices to rule out IV.32's
agreement under independent variation. On the informational
reading, one still needs a suitable alternative within the view. -/
theorem comparison {who : X} {w : W} (pass : passive p r who z x e w)
    {U B : Type} (other : U → B) (u : U) (response : U → Affect) :
    ¬ PassiveAgreement.agree (state r who z e) other w u (test p r z x e) response :=
  fun agree => pass (PassiveAgreement.criterion.mp agree).2.1

end VariablePassions

open VariablePassions

/-- IV.33. Both simultaneous recipients and the same person
at different dates. The affected powers can differ despite a
single source and one unchanged rule book. -/
theorem p33 (law : Interference p site) (h : Ground f)
    (first : d.Registered r o.subject) (second : other.Registered r v.subject)
    (distinct : o.subject ≠ v.subject) (together : d.date 0 = other.date 0)
    {k : Nat} (series : Series d r x z k)
    (left : contact d.event r d.date 0 o.subject x e)
    (right : contact other.event r other.date 0 v.subject x a)
    (on : standing d r z 0 e) (off : ¬ standing other r z 0 a)
    (checks : ∀ n b, contact d.event r d.date n o.subject x b → witnessed d r z x n b)
    (also : witnessed other r z x 0 a) :
    let start := initial p r z e (d.date 0)
    (reply p d r z x 0 e).hate x () ∧ passive p r o.subject z x e (d.date 0) ∧
    (reply p other r z x 0 a).love x () ∧ passive p r v.subject z x a (other.date 0) ∧
    start ≠ initial p r z a (other.date 0) ∧
    ∃ t b, 0 < t ∧ contact d.event r d.date t o.subject x b ∧
      (reply p d r z x t b).love x () ∧ passive p r o.subject z x b (d.date t) ∧
      start ≠ initial p r z b (d.date t) := by
  intro start
  obtain ⟨_,⟨_,_,_,hate,love⟩,t,b,after,_,hit,later⟩ :=
    III.p51 law h first second distinct together series left right on off
  obtain ⟨one,_,yes,_⟩ := encounter law h first left (checks _ _ left)
  obtain ⟨two,_,no,_⟩ := encounter law h second right also
  obtain ⟨three,_,last,_⟩ := encounter law h first hit (checks _ _ hit)
  have missing := (signsIff law h first hit z).1.mp later
  have active : start site := yes.mpr on
  exact ⟨hate,one,love,two,fun eq => off (no.mp (eq ▸ active)),
    t,b,after,hit,later,three,fun eq => missing (last.mp (eq ▸ active))⟩

end Ethica.Proofs.IV
