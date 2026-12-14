import Ethica.Proofs.Indefinite
import Ethica.Proofs.ExternalDestruction
import Ethica.Proofs.BodyContinuance

namespace Ethica.Proofs.III.IndefiniteDuration

open I II DurationKnowledge ExternalDestruction

variable {W S : Type} (allowed : W → Prop) (read : W → Nat → S) (life : W → Nat → Prop)

/-- Two histories have the same first n readings. The records need
not name either the subject or its lifetime. -/
def initial (u v : W) (n : Nat) := ∀ j, j < n → read u j = read v j

def branching :=
  ∀ u n, allowed u → ∃ choices : List S, ∀ v, allowed v → initial read u v n →
    read v n ∈ choices

/-- A realization principle for the space of histories. It says
nothing about life. A consistent sequence of longer records must
be a record of an allowed history. -/
def closed :=
  ∀ chain : Nat → W, (∀ n, allowed (chain n)) →
    (∀ n, initial read (chain n) (chain (n+1)) n) →
    ∃ v, allowed v ∧ ∀ n, initial read (chain n) v n

/-- Loss at any one date can be certified by some finite record.
There is no uniform bound on when the loss becomes detectable. -/
def detectable :=
  ∀ v, allowed v → ∀ t, ¬ life v t →
    ∃ n, ∀ u, allowed u → initial read v u n → ¬ life u t

def long (v : W) (n : Nat) :=
  ∀ k, ∃ u, allowed u ∧ initial read v u n ∧ ∀ t, t ≤ k → life u t

/-- Without branching or closure assumptions this is already exact.
The arbitrarily long lives must remain available in every finite
neighborhood of one admitted record. -/
theorem limitIff (notice : detectable allowed read life) (v : W) (ok : allowed v) :
    (∀ t, life v t) ↔ ∀ n, long allowed read life v n := by
  constructor
  · exact fun all _ _ => ⟨v,ok,fun _ _ => rfl,fun t _ => all t⟩
  · intro all t
    apply Classical.byContradiction
    intro gone
    obtain ⟨n,cut⟩ := notice v ok t gone
    obtain ⟨u,valid,agree,here⟩ := all n t
    exact cut u valid agree (here t (Nat.le_refl _))

private theorem frequent (P : S → Nat → Prop)
    (down : ∀ s k j, j ≤ k → P s k → P s j) (choices : List S)
    (each : ∀ k, ∃ s ∈ choices, P s k) : ∃ s ∈ choices, ∀ k, P s k := by
  induction choices with
  | nil => simpa using each 0
  | cons s rest ih =>
    by_cases yes : ∀ k, P s k
    · exact ⟨s,List.mem_cons_self,yes⟩
    obtain ⟨k,no⟩ := Classical.not_forall.mp yes
    have tail (j) : ∃ z ∈ rest, P z j := by
      obtain ⟨z,mem,ok⟩ := each (max k j)
      rcases List.mem_cons.mp mem with eq|inside
      · subst z
        exact (no (down s _ k (by omega) ok)).elim
      · exact ⟨z,inside,down z _ _ (by omega) ok⟩
    obtain ⟨z,mem,all⟩ := ih tail
    exact ⟨z,List.mem_cons_of_mem _ mem,all⟩

/-- A finite choice of next readings leaves at least one branch
with no bound. The witnesses at its different dates can still vary. -/
theorem branch (finite : branching allowed read) (v : W) (n : Nat)
    (ok : allowed v) (many : long allowed read life v n) :
    ∃ u, allowed u ∧ initial read v u n ∧ long allowed read life u (n+1) := by
  obtain ⟨choices,cover⟩ := finite v n ok
  let P (s : S) (k : Nat) := ∃ u, allowed u ∧ initial read v u n ∧
    read u n = s ∧ ∀ t, t ≤ k → life u t
  have each (k) : ∃ s ∈ choices, P s k := by
    obtain ⟨u,valid,same,last⟩ := many k
    exact ⟨_,cover u valid same,u,valid,same,rfl,last⟩
  have down (s k j) (le : j ≤ k) (yes : P s k) : P s j := by
    obtain ⟨u,valid,same,hit,last⟩ := yes
    exact ⟨u,valid,same,hit,fun t early => last t (Nat.le_trans early le)⟩
  obtain ⟨s,_,all⟩ := frequent P down choices each
  obtain ⟨u,valid,same,hit,_⟩ := all 0
  refine ⟨u,valid,same,fun k => ?_⟩
  obtain ⟨w,admit,agree,eq,last⟩ := all k
  refine ⟨w,admit,?_,last⟩
  intro j lt
  by_cases atEnd : j = n
  · subst j
    exact hit.trans eq.symm
  exact (same _ (by omega)).symm.trans (agree _ (by omega))

theorem coherent (finite : branching allowed read)
    (each : ∀ k, ∃ u, allowed u ∧ ∀ t, t ≤ k → life u t) :
    ∃ chain : Nat → W, ∀ n, allowed (chain n) ∧
      initial read (chain n) (chain (n+1)) n ∧ long allowed read life (chain n) n := by
  obtain ⟨v,ok,_⟩ := each 0
  let Node (n : Nat) := {u // allowed u ∧ long allowed read life u n}
  have root : long allowed read life v 0 := by
    intro k
    obtain ⟨u,valid,last⟩ := each k
    exact ⟨u,valid,fun _ lt => (Nat.not_lt_zero _ lt).elim,last⟩
  have next (n) (u : Node n) : ∃ z : Node (n+1), initial read u.val z.val n := by
    obtain ⟨w,valid,same,many⟩ := branch allowed read life finite _ _ u.property.1 u.property.2
    exact ⟨⟨w,valid,many⟩,same⟩
  let path : (n : Nat) → Node n :=
    Nat.rec (motive := Node) ⟨v,ok,root⟩ (fun n u => Classical.choose (next n u))
  exact ⟨fun n => (path n).val,fun n => ⟨(path n).property.1,
    Classical.choose_spec (next n (path n)),(path n).property.2⟩⟩

/-- The extra step from arbitrarily long finite lives to an unbroken
life in a single history. The three assumptions concern records,
their realization and their bearing on survival respectively. -/
theorem single (finite : branching allowed read) (complete : closed allowed read)
    (notice : detectable allowed read life)
    (each : ∀ k, ∃ u, allowed u ∧ ∀ t, t ≤ k → life u t) :
    ∃ u, allowed u ∧ ∀ t, life u t := by
  obtain ⟨chain,valid⟩ := coherent allowed read life finite each
  obtain ⟨w,ok,agrees⟩ := complete chain (fun n => (valid n).1) (fun n => (valid n).2.1)
  refine ⟨w,ok,(limitIff allowed read life notice w ok).mpr ?_⟩
  intro n k
  obtain ⟨v,yes,same,last⟩ := (valid n).2.2 k
  exact ⟨v,yes,fun j lt => (agrees n j lt).symm.trans (same j lt),last⟩

variable {X A N O K : Type} {f : Frame X A W} {i : Ideas f}
  {q : Scope f Nat} {d : Dating i q} {nature : X → W → N} {x : X} {w : W}

/-- In the actual history every departing immediate producer is
replaced at the next date. The substitute need not be new, nor
need the same one cover every later date. -/
def replacements (q : Scope f Nat) (x : X) (w : W) :=
  ∀ n y, Link q y x → q.present y w n → ¬ q.present y w (n+1) →
    ∃ z, z ≠ y ∧ Link q z x ∧ q.present z w (n+1)

/-- A criterion internal to a single history. This does not use
possible renewals, alternative lives or any constraints on records. -/
theorem replacementsOfSource (laws : DatedLaws q) (start : q.present x w 0)
    (source : ∀ n, q.present x w n → ∃ z, Link q z x ∧ q.present z w n) :
    replacements q x w ↔ ∀ t, q.present x w t := by
  constructor
  · intro back t
    induction t with
    | zero => exact start
    | succ n ih =>
      obtain ⟨y,link,here⟩ := source n ih
      by_cases stays : q.present y w (n+1)
      · exact laws.transmits _ _ link.2.2.1 _ _ stays
      obtain ⟨_,_,other,yes⟩ := back n y link here stays
      exact laws.transmits _ _ other.2.2.1 _ _ yes
  · intro all n y _ _ gone
    obtain ⟨z,link,yes⟩ := source (n+1) (all _)
    exact ⟨z,fun eq => gone (eq ▸ yes),link,yes⟩

/-- For a mode with a gap, I.28 supplies the local source condition. -/
theorem replacementsIff (h : Ground f) (laws : DatedLaws q) (live : ∀ n, LiveAt q w n)
    (mode : ModeWithGap q x) (start : q.present x w 0) :
    replacements q x w ↔ ∀ t, q.present x w t := by
  apply replacementsOfSource laws start
  intro n yes
  obtain ⟨chain,eq,now,steps,_⟩ := I.regressFromOrigin h q laws (live n) mode yes
  have edge := (steps 0).2
  rw [eq] at edge
  exact ⟨_,edge,now 1⟩

/-- A prior supplier ceases, no other supplier takes its place,
and the same two natures permit that supplier to continue. This is
a failure of support, without postulating a positive destroyer. -/
def interruption (d : Dating i q) (nature : X → W → N) (x : X) (w : W) (n : Nat) :=
  ∃ y, Link q y x ∧ prior d x w (i.idea y) n ∧ ¬ d.dated (i.idea y) w (n+1) ∧
    (∀ z, prior d x w z (n+1) → i.object z = y) ∧
    ∃ v, nature x w = nature x v ∧ nature y w = nature y v ∧
      prior d x v (i.idea y) n ∧ prior d x v (i.idea y) (n+1)

def renewalAt (q : Scope f Nat) (nature : X → W → N) (x : X) :=
  ∀ w n y, Link q y x → q.present y w n → renews q nature x y w n

/-- III.4 supplies the alternative by renewing a current producer.
II.30 supplies the converse because any later presence would have
a dated prior idea, for the original supplier or for a replacement. -/
theorem lossIff (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q x) (step : renewalAt q nature x) (n : Nat) :
    Loss q x w n (n+1) ↔ interruption d nature x w n := by
  constructor
  · intro loss
    obtain ⟨y,v,edge,here,gone,none,same,unchanged,early,late,_⟩ :=
      (III.p4 h laws (live w n) mode.1 loss (Nat.le_succ n) (step w n)).1
    have record (u t) (on : q.present y u t) : prior d x u (i.idea y) t :=
      ⟨fun eq => edge.1 (by simpa only [i.faithful] using congrArg i.object eq),
        by rw [i.faithful]; exact edge,d.complete _ _ _ on⟩
    refine ⟨y,edge,record _ _ here,?_,?_,v,same,unchanged,record _ _ early,record _ _ late⟩
    · intro date
      exact gone (by simpa only [i.faithful] using d.sound _ _ _ date)
    · exact fun z priorDate => (none _ priorDate.2.1 (d.sound z _ _ priorDate.2.2)).elim
  · rintro ⟨y,edge,here,absent,only,_⟩
    refine ⟨laws.transmits _ _ edge.2.2.1 _ _ ?_,fun stays => ?_⟩
    · simpa only [i.faithful] using d.sound _ _ _ here.2.2
    obtain ⟨z,date,_⟩ := (supplied h laws live d mode w (n+1)).mp stays
    exact absent (d.complete y _ _ ((only z date) ▸ d.sound _ _ _ date.2.2))

/-- III.8's conditional in one and the same history. There is no
hypothesis of constant surroundings or of one permanent supplier. -/
theorem unimpededIff (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q x) (step : renewalAt q nature x) (start : q.present x w 0) :
    (∀ n, ¬ interruption d nature x w n) ↔ ∀ t, q.present x w t := by
  constructor
  · intro free t
    induction t with
    | zero => exact start
    | succ n ih =>
      exact Classical.byContradiction fun absent =>
        free n ((lossIff h laws live mode step n).mp ⟨ih,absent⟩)
  · exact fun all n stop => ((lossIff h laws live mode step n).mpr stop).2 (all _)

/-- Obtain the older no-deadline result from tests on producers,
instead of assuming an alternate life at every possible loss. -/
theorem duration (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q x) (step : renewalAt q nature x)
    (earlier : ∀ w n k, n ≤ k → q.present x w k → q.present x w n) :
    DurationLaws q nature x :=
  ⟨earlier,fun n => (ownAccountIff q nature x n (n+1)).mp
    (indefinite h laws (fun v => live v n) mode (fun v => step v n) (Nat.le_succ n))⟩

/-- Retain the initial inventory as in II.30. It need not determine
the nature of anything except this subject. -/
def starts (q : Scope f Nat) (nature : X → W → N) (x : X) (w v : W) :=
  snapshot q 0 w = snapshot q 0 v ∧ nature x w = nature x v

theorem horizons (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q x) (start : q.present x w 0) (renew : renewal q x w 0)
    (retains : ∀ v, snapshot q 0 w = snapshot q 0 v → nature x w = nature x v)
    (earlier : ∀ w n k, n ≤ k → q.present x w k → q.present x w n) :
    ∀ k, ∃ v, starts q nature x w v ∧ ∀ n, n ≤ k → q.present x v n := by
  intro k
  obtain ⟨v,same,late⟩ := DurationKnowledge.extend h laws (live _ _) mode start renew k (Nat.zero_le _)
  exact ⟨v,⟨same,retains _ same⟩,fun n le => earlier _ _ _ le late⟩

/-- A single compatible life without interruption. The initial world
can still be finite. The three record conditions are additional to
the phase-by-phase renewal of the suppliers. -/
theorem oneHistory (h : Ground f) (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q x) (start : q.present x w 0) (renew : renewal q x w 0)
    (retains : ∀ v, snapshot q 0 w = snapshot q 0 v → nature x w = nature x v)
    (earlier : ∀ w n k, n ≤ k → q.present x w k → q.present x w n)
    (step : renewalAt q nature x)
    (finite : branching (starts q nature x w) read)
    (complete : closed (starts q nature x w) read)
    (notice : detectable (starts q nature x w) read (q.present x)) :
    ∃ v, starts q nature x w v ∧ (∀ n, ¬ interruption d nature x v n) ∧ ∀ t, q.present x v t := by
  obtain ⟨v,valid,all⟩ := single _ read _ finite complete notice
    (horizons h laws live mode start renew retains earlier)
  exact ⟨v,valid,(unimpededIff h laws live mode step (all 0)).mpr all,all⟩

/-- With the hypotheses of II.30 an end remains possible. A complete
space of finite records can also admit an unimpeded life under the
same initial view. Neither is singled out as the actual duration. -/
theorem body (o : Observer i O) (h : Ground f) (p : Production f)
    {r : CausalAccount f} (ev : BodyEvidence o p r x K)
    (laws : DatedLaws q) (live : ∀ v n, LiveAt q v n) (dates : Dating i q)
    (dated : ∀ v, q.present x v 0 ↔ f.holds v x)
    (renew : renewal q x o.now 0) (ending : canExpire q x o.now 0)
    (limited : ∀ v, snapshot q 0 o.now = snapshot q 0 v →
      o.view (i.idea o.subject) o.now = o.view (i.idea o.subject) v)
    (retains : ∀ v, snapshot q 0 o.now = snapshot q 0 v → nature x o.now = nature x v)
    (earlier : ∀ w n k, n ≤ k → q.present x w k → q.present x w n)
    (step : renewalAt q nature x)
    (finite : branching (starts q nature x o.now) read)
    (complete : closed (starts q nature x o.now) read)
    (notice : detectable (starts q nature x o.now) read (q.present x)) :
    let view := o.view (i.idea o.subject)
    KnowsDuration q (prior dates x) x o.now ∧ ¬ KnowsDuration q view x o.now ∧
    (∀ n, OpenDuration q nature x 0 n) ∧
    (∃ u n, starts q nature x o.now u ∧ view o.now = view u ∧ interruption dates nature x u n) ∧
    ∃ v, starts q nature x o.now v ∧ view o.now = view v ∧
      (∀ n, ¬ interruption dates nature x v n) ∧ ∀ t, q.present x v t := by
  obtain ⟨_,_,known,uncertain,_⟩ := II.p30 o h p ev laws live dates 0 dated renew ending limited
  obtain ⟨_,eq,_,here,mode,_⟩ := II.byResponseProfiles o h ev.reg p ev.locality ev.readable ev.covered ev.realized
    x ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  have gap : ModeWithGap q x := by
    obtain ⟨u,gone⟩ := o.absent
    rw [eq] at gone
    exact ⟨mode,fun all => gone ((dated u).mp (all u 0))⟩
  obtain ⟨v,same,free,forever⟩ := oneHistory (d := dates) read h laws live gap
    ((dated _).mpr here) renew retains earlier step finite complete notice
  refine ⟨known,uncertain,noDeadline _ _ _ (duration h laws live gap step earlier) 0,
    ?_,v,same,limited v same.1,free,forever⟩
  obtain ⟨u,agree,k,empty⟩ := ending
  have start : q.present x u 0 := Eq.mp (congrFun agree _) ((dated _).mpr here)
  have last : ¬ q.present x u k := by
    intro yes
    obtain ⟨z,⟨_,link,on⟩,_⟩ := (supplied h laws live dates gap u k).mp yes
    exact empty k (Nat.le_refl _) _ link (dates.sound _ _ _ on)
  apply Classical.byContradiction
  intro none
  exact last ((unimpededIff (d := dates) h laws live gap step start).mp
    (fun n stop => none ⟨u,n,⟨agree,retains _ agree⟩,limited _ agree,stop⟩) k)

end Ethica.Proofs.III.IndefiniteDuration
