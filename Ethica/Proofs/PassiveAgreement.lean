import Ethica.Proofs.OwnLaws

namespace Ethica.Proofs.IV

open I II III PartIII III.ActualEssence III.OriginOfAction III.AwareEffort
open SelfPreservation OwnLaws

variable {X A W O Act L N T S U B : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act L Prop}
  {x y : X} {k : L} {q : Scope f Nat} {nature : X → W → N} {world : World X}
  {out : Output X L Prop} {members : X → Prop} {self : W → T}

namespace PassiveAgreement

/-- Vary each person's circumstances independently, holding
fixed what each brings to the comparison. The two descriptions
and underlying spaces need not be the same. -/
def agree (left : W → O) (right : U → B) (w : W) (u : U)
    (a : W → S) (b : U → S) :=
  ∀ v z, left w = left v → right u = right z → a v = b z

theorem criterion {left : W → O} {right : U → B} {w : W} {u : U}
    {a : W → S} {b : U → S} :
    agree left right w u a b ↔
      a w = b u ∧ Profiles.Settled left a w ∧ Profiles.Settled right b u := by
  constructor
  · intro all
    exact ⟨all _ _ rfl rfl,
      fun v same => (all _ _ rfl rfl).trans (all v u same rfl).symm,
      fun z same => (all _ _ rfl rfl).symm.trans (all w z rfl same)⟩
  rintro ⟨eq,one,two⟩ v z s t
  exact (one v s).symm.trans (eq.trans (two z t))

/-- IV.32S. Agreement only in what both lack cannot give a
positive common exercise on this panel. -/
theorem absence {a b : L → Prop}
    (only : ∀ j, (a j ↔ b j) → ¬ a j) :
    (¬ ∃ j, a j ∧ b j) ∧ (a = b → ∀ j, ¬ a j ∧ ¬ b j) := by
  refine ⟨fun ⟨j,l,r⟩ => only j (iff_of_true l r) l,?_⟩
  rintro rfl j
  exact ⟨only j Iff.rfl,only j Iff.rfl⟩

/-- The powers exercised by the proximate contributors to a
particular answer. Compare the positive contributions themselves,
retaining which supplier and which test each one concerns. -/
def supports (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act L Prop)
    (out : Output X L Prop) (x : X) (k : L) (w : W)
    (j : {j // m.uses j (x,k)}) := effort q t m out j.val.1 w j.val.2

def channels (q : Scope f Nat) (m : Mechanism f Act L Prop) (out : Output X L Prop)
    (x : X) (k : L) :=
  ∀ z l, m.uses (z,l) (x,k) → returnsOn q out z l

/-- On propositions an affirmative test and its absence suffice
to distinguish every answer. The return condition rules out
mistaking a missing channel for a negative answer. -/
theorem accountIffSupport (h : Ground f) (op : Operation p t m)
    (back : channels q m out x k) (w v : W) :
    account t m x k w = account t m x k v ↔
      supports q t m out x k w = supports q t m out x k v := by
  rw [accountIff h op]
  constructor
  · intro same
    funext j
    have returns := back _ _ j.property
    exact propext ((output returns).trans
      ((same _ _ j.property True).trans (output returns).symm))
  intro same z l used a
  have eq := (congrFun same ⟨(z,l),used⟩).to_iff
  change effort q t m out z w l ↔ effort q t m out z v l at eq
  rw [output (back _ _ used),output (back _ _ used),readIff h op,readIff h op] at eq
  have fixed : value t m z l w = value t m z l v := propext (by simpa using eq)
  rw [readIff h op,readIff h op,fixed]

theorem missing (h : Ground f) (op : Operation p t m)
    (back : channels q m out x k) (loss : passion o t m x k) :
    ∃ z l, m.uses (z,l) (x,k) ∧ f.cause z x ∧ ¬ clear o t m z l ∧
      ∃ v, view o o.now = view o v ∧
        (effort q t m out z o.now l ↔ ¬ effort q t m out z v l) := by
  obtain ⟨z,l,use,no⟩ := (origins h op o x k).2.mp loss
  refine ⟨z,l,use,m.causal _ _ use,no,?_⟩
  apply Classical.byContradiction
  intro none
  apply no
  intro v same
  have eq : effort q t m out z o.now l ↔ effort q t m out z v l := by
    by_cases a : effort q t m out z o.now l <;>
      by_cases b : effort q t m out z v l
    · exact iff_of_true a b
    · exact (none ⟨v,same,iff_of_true a b⟩).elim
    · exact (none ⟨v,same,iff_of_false a (fun bad => bad b)⟩).elim
    · exact iff_of_false a b
  rw [output (back _ _ use),output (back _ _ use),readIff h op,readIff h op] at eq
  exact propext (by simpa using eq)

/-- A coarser comparison can conceal the passion. Only require
that the current pattern be identifiable among these alternatives,
without demanding injectivity on all possible patterns. -/
theorem hides (h : Ground f) (op : Operation p t m)
    (back : channels q m out x k) (loss : passion o t m x k)
    (code : ({j // m.uses j (x,k)} → Prop) → S)
    {right : U → B} {u : U} {other : U → S}
    (same : agree (view o) right o.now u
      (fun v => code (supports q t m out x k v)) other) :
    ∃ v, view o o.now = view o v ∧
      supports q t m out x k o.now ≠ supports q t m out x k v ∧
      code (supports q t m out x k o.now) = code (supports q t m out x k v) := by
  obtain ⟨v,eq,ne⟩ := loss
  exact ⟨v,eq,mt (accountIffSupport h op back _ _).mpr ne,
    (criterion.mp same).2.1 v eq⟩

end PassiveAgreement

open PassiveAgreement

/-- IV.32. A positive or negative answer can be a genuine
contribution to preservation. Its determining powers admit an
independently stable agreement exactly under the active reading
of III.3, with the same actual pattern and stability on the other
side. The second person's report may rename the inputs. -/
theorem p32 (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out x members)
    (here : q.present x o.now 0) (via : route q out x y k)
    (back : channels q m out x k)
    (matchView : ∀ v, self o.now = self v ↔ view o o.now = view o v)
    (right : U → B) (u : U) (other : U → {j // m.uses j (x,k)} → Prop) :
    striving q t m out x o.now y k (value t m x k o.now) ∧
    (agree (view o) right o.now u (supports q t m out x k) other ↔
      supports q t m out x k o.now = other u ∧ byNature t m self o.now x k ∧
        Profiles.Settled right other u) ∧
    (passion o t m x k →
      ¬ agree (view o) right o.now u (supports q t m out x k) other ∧
      ∃ z l, m.uses (z,l) (x,k) ∧ f.cause z x ∧ ¬ clear o t m z l ∧
        ∃ v, view o o.now = view o v ∧
          (effort q t m out z o.now l ↔ ¬ effort q t m out z v l)) := by
  obtain ⟨_,_,a,act,_,_,sent⟩ := (onRoute h op law.returning via here).1
  have answer : m.test a k = value t m x k o.now := ((op.law _ _ _).mp act).2 k
  rw [answer] at sent
  have active : Profiles.Settled (view o) (supports q t m out x k) o.now ↔
      byNature t m self o.now x k := by
    rw [iffAction h op o self matchView]
    exact ⟨fun fixed v same => (accountIffSupport h op back _ _).mpr (fixed _ same),
      fun works v same => (accountIffSupport h op back _ _).mp (works v same)⟩
  refine ⟨sent,PassiveAgreement.criterion.trans (and_congr_right' (and_congr_left' active)),?_⟩
  intro loss
  refine ⟨?_,missing h op back loss⟩
  intro agreement
  obtain ⟨v,same,ne⟩ := loss
  exact ne ((accountIffSupport h op back _ _).mpr
    ((PassiveAgreement.criterion.mp agreement).2.1 v same))

end Ethica.Proofs.IV
