import Ethica.Proofs.OriginOfAction

namespace Ethica.Proofs.III.OriginCounts

open I II OriginOfAction

variable {S E X A W O V Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act K D}

open Classical in
/-- Count entries of a fixed finite sample. For a count of distinct
things use a list without repetitions. -/
noncomputable def tally (test : S → Prop) : List S → Nat
  | [] => 0
  | s :: ss => (if test s then 1 else 0) + tally test ss

private theorem changes {before after : S → Prop} (keep : ∀ s, before s → after s)
    (sample : List S) :
    tally before sample + tally (fun s => after s ∧ ¬ before s) sample = tally after sample ∧
    tally (fun s => ¬ after s) sample + tally (fun s => after s ∧ ¬ before s) sample =
      tally (fun s => ¬ before s) sample ∧
    (tally before sample < tally after sample ↔ ∃ s ∈ sample, after s ∧ ¬ before s) := by
  induction sample with
  | nil => simp [tally]
  | cons s ss ih =>
    have found : (∃ u ∈ s :: ss, after u ∧ ¬ before u) ↔
        (after s ∧ ¬ before s) ∨ ∃ u ∈ ss, after u ∧ ¬ before u := by
      simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rw [found,← ih.2.2]
    by_cases old : before s
    · have yes := keep s old
      simp only [tally,old,yes,not_true_eq_false,and_false,false_or,ite_false,ite_true]
      omega
    · by_cases yes : after s
      · simp [tally,old,yes]; omega
      · simp [tally,old,yes]; omega

/-- A source can contribute to several results, a result can
depend on several sources. Count the result just once. -/
def complete (uses : S → E → Prop) (known : S → Prop) (e : E) :=
  ∀ s, uses s e → known s

def separate (uses : S → E → Prop) (sources : List S) (effects : List E) :=
  ∀ s ∈ sources, ∃ e ∈ effects, ∀ z, uses z e ↔ z = s

/-- The exact structural cost for strict increase on *every*
nested pair of sets of adequate sources. This quantifier is
stronger than comparing just realizable human observers. For
necessity, admit the gain of a single source from the empty set. -/
theorem strictIff (uses : S → E → Prop) (sources : List S) (effects : List E) :
    (∀ before after : S → Prop, (∀ s, before s → after s) →
      tally before sources < tally after sources →
      tally (complete uses before) effects < tally (complete uses after) effects) ↔
    separate uses sources effects := by
  constructor
  · intro all s mem
    have sub : ∀ z : S, False → z = s := fun _ => False.elim
    have more := all _ _ sub ((changes sub sources).2.2.mpr ⟨s,mem,rfl,id⟩)
    obtain ⟨e,hit,only,no⟩ := (changes (before := complete uses (fun _ => False))
      (after := complete uses (· = s)) (fun _ old z edge => sub z (old z edge)) effects).2.2.mp more
    refine ⟨e,hit,fun z => ⟨only z,?_⟩⟩
    rintro rfl
    exact Classical.byContradiction fun missing => no fun u edge => missing (only u edge ▸ edge)
  · intro each before after keep more
    obtain ⟨s,mem,now,notYet⟩ := (changes keep sources).2.2.mp more
    obtain ⟨e,hit,only⟩ := each s mem
    apply (changes (before := complete uses before) (after := complete uses after)
      (fun _ old z edge => keep _ (old z edge)) effects).2.2.mpr
    exact ⟨e,hit,fun z edge => (only z).mp edge ▸ now,
      fun old => notYet (old s ((only s).mpr rfl))⟩

def known (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K D)
    (s : X × K) := clear o t m s.1 s.2

def active (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K D)
    (e : X × K) := action o t m e.1 e.2

def passive (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K D)
    (e : X × K) := passion o t m e.1 e.2

theorem classification (h : Ground f) (op : Operation p t m) (o : Observer i O) :
    active o t m = complete m.uses (known o t m) ∧
    passive o t m = (fun e => ¬ active o t m e) := by
  constructor
  · funext e
    rw [active,(origins h op o _ _).1]
    exact propext ⟨fun all z => all z.1 z.2,fun all x k => all (x,k)⟩
  · funext e
    apply propext
    refine ⟨fun ⟨v,eq,no⟩ yes => no (yes v eq),fun no => ?_⟩
    exact Classical.byContradiction fun none => no fun v same =>
      Classical.byContradiction fun diff => none ⟨v,same,diff⟩

/-- Information only increases at the same occasion. -/
def refines (a : Observer i O) (b : Observer i V) :=
  a.now = b.now ∧ ∀ v, view b b.now = view b v → view a a.now = view a v

theorem preserved {a : Observer i O} {b : Observer i V} (gain : refines a b) :
    ∀ s, known a t m s → known b t m s :=
  fun _ old v same => (congrArg _ gain.1.symm).trans (old v (gain.2 v same))

/-- III.1 corollary for two actual views. The same number of
passions is lost as actions gained. Strict change means some
effect's last outstanding requirements have all been met. -/
theorem balance (h : Ground f) (op : Operation p t m)
    {a : Observer i O} {b : Observer i V} (gain : refines a b) (effects : List (X × K)) :
    let before := active a t m
    let after := active b t m
    let added := tally (fun e => after e ∧ ¬ before e) effects
    tally before effects + added = tally after effects ∧
    tally (passive b t m) effects + added = tally (passive a t m) effects ∧
    (tally before effects < tally after effects ↔
      ∃ e ∈ effects, (∀ s, m.uses s e → known b t m s) ∧
        ∃ s, m.uses s e ∧ ¬ known a t m s) := by
  obtain ⟨old,prior⟩ := classification h op a
  obtain ⟨now,later⟩ := classification h op b
  dsimp only
  rw [prior,later,old,now]
  have keep : ∀ e, complete m.uses (known a t m) e → complete m.uses (known b t m) e :=
    fun _ yes s edge => preserved gain s (yes s edge)
  obtain ⟨up,down,test⟩ := changes keep effects
  refine ⟨up,down,test.trans ⟨?_,?_⟩⟩
  · rintro ⟨e,mem,all,missing⟩
    refine ⟨e,mem,all,?_⟩
    exact Classical.byContradiction fun no => missing fun s used =>
      Classical.byContradiction fun ne => no ⟨s,used,ne⟩
  · rintro ⟨e,mem,all,x,edge,no⟩
    exact ⟨e,mem,all,fun yes => no (yes x edge)⟩

theorem corollary (h : Ground f) (op : Operation p t m)
    {a : Observer i O} {b : Observer i V} (gain : refines a b)
    {sources effects : List (X × K)} (own : separate m.uses sources effects)
    (more : tally (known a t m) sources < tally (known b t m) sources) :
    tally (active a t m) effects < tally (active b t m) effects ∧
    tally (passive b t m) effects < tally (passive a t m) effects := by
  have up := (strictIff _ _ _).mpr own _ _ (preserved gain) more
  rw [← (classification h op a).1,← (classification h op b).1] at up
  obtain ⟨left,right,_⟩ := balance h op gain effects
  exact ⟨up,by omega⟩

/-- Count a whole idea just once. Every one of its questions
must be settled. Likewise for the explanation of a whole deed. -/
def whole (P : X × K → Prop) (x : X) := ∀ k, P (x,k)

/-- For each question of an idea, some effect uses that question
and has no inputs from any *other* idea. The witnessing effect
can differ between questions or serve all questions of the idea. -/
def channels (uses : X × K → X × K → Prop) (sources effects : List X) :=
  ∀ x ∈ sources, ∀ k, ∃ y ∈ effects, (∃ j, uses (x,k) (y,j)) ∧
    ∀ z l j, uses (z,l) (y,j) → z = x

theorem wholeIff (uses : X × K → X × K → Prop) (sources effects : List X) :
    (∀ before after : X × K → Prop, (∀ u, before u → after u) →
      tally (whole before) sources < tally (whole after) sources →
      tally (whole (complete uses before)) effects < tally (whole (complete uses after)) effects) ↔
    channels uses sources effects := by
  have keep {before after : X × K → Prop} (sub : ∀ u, before u → after u) :
      ∀ y, whole (complete uses before) y → whole (complete uses after) y :=
    fun _ all j u edge => sub _ (all j u edge)
  constructor
  · intro strict x mem k
    let P (u : X × K) := u.1 = x ∧ u.2 ≠ k
    let Q (u : X × K) := u.1 = x
    have sub : ∀ u, P u → Q u := fun _ yes => yes.1
    have up : ∀ u, whole P u → whole Q u := fun _ yes l => sub _ (yes l)
    have more := strict _ _ sub ((changes up sources).2.2.mpr
      ⟨x,mem,fun _ => rfl,fun old => (old k).2 rfl⟩)
    obtain ⟨y,hit,all,lose⟩ := (changes (keep sub) effects).2.2.mp more
    refine ⟨y,hit,?_,fun _ _ j edge => all j _ edge⟩
    apply Classical.byContradiction
    intro missing
    apply lose
    rintro j ⟨z,l⟩ edge
    have eq : z = x := all j _ edge
    exact ⟨eq,fun day => missing ⟨j,by rwa [← eq,← day]⟩⟩
  · intro each before after sub more
    have up : ∀ u, whole before u → whole after u := fun _ yes l => sub _ (yes l)
    obtain ⟨x,mem,all,lose⟩ := (changes up sources).2.2.mp more
    have gap : ∃ k, ¬ before (x,k) := Classical.byContradiction fun no =>
      lose fun k => Classical.byContradiction fun ne => no ⟨k,ne⟩
    obtain ⟨k,no⟩ := gap
    obtain ⟨y,hit,⟨j,edge⟩,only⟩ := each x mem k
    apply (changes (keep sub) effects).2.2.mpr
    refine ⟨y,hit,?_,fun old => no (old j _ edge)⟩
    rintro l ⟨z,u⟩ used
    rw [only z u l used]
    exact all u

/-- For whole effects count a liability if at least one question
about its causal account escapes the observer. The two totals
range over the same sample of effects. -/
theorem wholeCorollary (h : Ground f) (op : Operation p t m)
    {a : Observer i O} {b : Observer i V} (gain : refines a b)
    {sources effects : List X} (own : channels m.uses sources effects)
    (more : tally (whole (known a t m)) sources < tally (whole (known b t m)) sources) :
    tally (whole (active a t m)) effects < tally (whole (active b t m)) effects ∧
    tally (fun y => ∃ j, passive b t m (y,j)) effects <
      tally (fun y => ∃ j, passive a t m (y,j)) effects := by
  have up := (wholeIff _ _ _).mpr own _ _ (preserved gain) more
  have dual {O : Type} (o : Observer i O) :
      (fun y => ∃ j, passive o t m (y,j)) = fun y => ¬ whole (active o t m) y := by
    rw [(classification h op o).2]
    funext y
    exact propext ⟨fun ⟨j,no⟩ all => no (all j),
      fun no => Classical.byContradiction fun none => no fun j =>
        Classical.byContradiction fun absent => none ⟨j,absent⟩⟩
  rw [dual,dual,(classification h op a).1,(classification h op b).1]
  have keep : ∀ y, whole (complete m.uses (known a t m)) y →
      whole (complete m.uses (known b t m)) y :=
    fun _ all j u edge => preserved gain u (all j u edge)
  obtain ⟨left,right,_⟩ := changes keep effects
  exact ⟨up,by omega⟩

end Ethica.Proofs.III.OriginCounts
