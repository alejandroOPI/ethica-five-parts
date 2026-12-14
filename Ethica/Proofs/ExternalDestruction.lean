import Ethica.Proofs.Destruction
import Ethica.Proofs.DurationKnowledge

namespace Ethica.Proofs.III.ExternalDestruction

open I II PartIII

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {nature : X → W → N} {x y e : X} {w : W} {now later : Nat}

/-- At a given start, the nature of the recipient and that of
one effective producer can stay fixed while this producer operates
one date longer. Other suppliers may disappear or be replaced.
This is a joint renewal hypothesis, stronger than allowing separate
variations that preserve just one of the two natures. -/
def renews (q : Scope f Nat) (nature : X → W → N) (x y : X) (w : W) (now : Nat) :=
  ∀ u n, now ≤ n → nature x w = nature x u → nature y w = nature y u →
    q.present y u now → q.present y u n →
    ∃ v, nature x w = nature x v ∧ nature y w = nature y v ∧
      q.present y v now ∧ q.present y v (n+1)

/-- The same two natures admit any requested end date. This only
concerns endpoints. There is no assertion about intermediate dates. -/
theorem renews.endpoints (again : renews q nature x y w now)
    (start : q.present y w now) (le : now ≤ later) :
    ∃ v, nature x w = nature x v ∧ nature y w = nature y v ∧
      q.present y v now ∧ q.present y v later := by
  induction le with
  | refl => exact ⟨w,rfl,rfl,start,start⟩
  | step le ih =>
    obtain ⟨u,same,source,early,late⟩ := ih
    exact again u _ le same source early late

/-- An operational reading of II.D5. I.28 supplies an initial
producer. A one-step law on producers gives each requested extension
separately, without postulating a single endless history. -/
theorem continuation (h : Ground f) (laws : DatedLaws q)
    (live : LiveAt q w now) (mode : ModeWithGap q x) (here : q.present x w now)
    (step : ∀ z, Link q z x → q.present z w now → renews q nature x z w now)
    (le : now ≤ later) :
    ∃ z v, Link q z x ∧ q.present z w now ∧ nature x w = nature x v ∧
      nature z w = nature z v ∧ q.present z v now ∧ q.present z v later ∧
      q.present x v now ∧ q.present x v later ∧
      ¬ AccountsFor q nature x w now later (· = z) := by
  obtain ⟨chain,start,present,steps,_⟩ := I.regressFromOrigin h q laws live mode here
  have edge := (steps 0).2
  rw [start] at edge
  obtain ⟨v,same,source,early,late⟩ :=
    (step _ edge (present 1)).endpoints (present 1) le
  have before := laws.transmits _ _ edge.2.2.1 v now early
  have after := laws.transmits _ _ edge.2.2.1 v later late
  exact ⟨_,v,edge,present 1,same,source,early,late,before,after,
    fun account => account v before same (by rintro _ rfl; exact source) after⟩

theorem indefinite (h : Ground f) (laws : DatedLaws q) (live : ∀ u, LiveAt q u now)
    (mode : ModeWithGap q x)
    (step : ∀ u z, Link q z x → q.present z u now → renews q nature x z u now)
    (le : now ≤ later) : OpenDuration q nature x now later := by
  intro w here
  obtain ⟨_,v,_,_,same,_,_,_,early,late,_⟩ :=
    continuation h laws (live w) mode here (step w) le
  exact ⟨v,same,early,late⟩

/-- A positive occurrence at the start rules out every later
supplier of this subject in the given circumstances. The condition
does not say whether there is such an occurrence, who produces it,
or whether the subject would survive without it. -/
def cuts (q : Scope f Nat) (nature : X → W → N) (x : X) (w : W) (now later : Nat)
    (e : X) :=
  ∀ v, nature x w = nature x v → q.present x v now → q.present e v now →
    ∀ z, Link q z x → ¬ q.present z v later

/-- A sufficient way of checking a cut without asserting an end
date for the subject. Each supplier needs a certain reserve at the
later date. An event imposes a bound below every such minimum. -/
theorem byReserve (reserve : W → Nat → Nat) (minimum : X → Nat) (limit : Nat)
    (low : ∀ v, q.present e v now → reserve v later ≤ limit)
    (needs : ∀ z, Link q z x → ∀ v, q.present z v later → minimum z ≤ reserve v later)
    (cost : ∀ z, Link q z x → limit < minimum z) :
    cuts q nature x w now later e := by
  intro v _ _ hit z link on
  exact Nat.not_le_of_gt (cost z link) (Nat.le_trans (needs z link v on) (low v hit))

/-- I.28 gives the exact strength of exclusion of all suppliers.
This is an exclusion test, not a theory of how forces interact. -/
theorem cutsIff (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v, LiveAt q v later) (mode : ModeWithGap q x) :
    cuts q nature x w now later e ↔
      ∀ v, nature x w = nature x v → q.present x v now → q.present e v now →
        ¬ q.present x v later := by
  constructor
  · intro no v same early hit late
    obtain ⟨chain,start,present,steps,_⟩ := I.regressFromOrigin h q laws (live v) mode late
    have edge := (steps 0).2
    rw [start] at edge
    exact no v same early hit _ edge (present 1)
  · exact fun no v same early hit _ edge source =>
      no v same early hit (laws.transmits _ _ edge.2.2.1 v later source)

/-- Loss has no sufficient positive marker at this start exactly
when every single initial occurrence is compatible with some longer
history. The longer history can depend on the occurrence. -/
theorem noMarkerIff (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v, LiveAt q v later) (mode : ModeWithGap q x) :
    (¬ ∃ e, q.present e w now ∧ cuts q nature x w now later e) ↔
      ∀ e, q.present e w now → ∃ v, nature x w = nature x v ∧
        q.present x v now ∧ q.present e v now ∧ q.present x v later := by
  constructor
  · intro no e event
    apply Classical.byContradiction
    intro short
    exact no ⟨e,event,(cutsIff h laws live mode).mpr
      (fun v same start hit final => short ⟨v,same,start,hit,final⟩)⟩
  · rintro each ⟨e,event,block⟩
    obtain ⟨v,same,start,hit,final⟩ := each e event
    exact (cutsIff h laws live mode).mp block v same start hit final

/-- The initial occurrence is produced by an actual dated cause.
'External' is relative to what must occur whenever the subject
occurs with this nature. -/
def intrinsic (q : Scope f Nat) (nature : X → W → N) (x : X) (w : W) (now : Nat)
    (y : X) := ∀ v, nature x w = nature x v → q.present x v now → q.present y v now

theorem outside (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v, LiveAt q v later) (mode : ModeWithGap q x)
    (here : q.present x w now) (longer : OpenDuration q nature x now later)
    (hit : q.present y w now) (cause : Link q y e)
    (block : cuts q nature x w now later e) :
    Loss q x w now later ∧ ¬ intrinsic q nature x w now y ∧
      ∃ v, nature x w = nature x v ∧ q.present x v now ∧ q.present x v later ∧
        ¬ q.present y v now ∧ ¬ q.present e v now := by
  have removes := (cutsIff h laws live mode).mp block
  have transmits := laws.transmits _ _ cause.2.2.1
  obtain ⟨v,same,early,late⟩ := longer w here
  have absent : ¬ q.present e v now := fun event => removes v same early event late
  have out : ¬ q.present y v now := fun source => absent (transmits v now source)
  exact ⟨⟨here,removes w rfl here (transmits w now hit)⟩,fun own => out (own v same early),
    v,same,early,late,out,absent⟩

/-- A positive interrupting mode has its own I.28 chain. This is
distinct from the chain of the subject's now missing suppliers. -/
theorem positiveCause (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v n, LiveAt q v n) (mode : ModeWithGap q x)
    (here : q.present x w now)
    (step : ∀ v z, Link q z x → q.present z v now → renews q nature x z v now)
    (le : now ≤ later) (event : q.present e w now) (finite : ¬ Substance f e)
    (block : cuts q nature x w now later e) :
    Loss q x w now later ∧ ∃ chain, Upstream q w now e chain ∧
      ∀ n, ¬ intrinsic q nature x w now (chain n) := by
  have longer := indefinite h laws (fun v => live v now) mode step le
  obtain ⟨v,same,early,late⟩ := longer w here
  have removes := (cutsIff h laws (fun u => live u later) mode).mp block
  have gone : ¬ q.present e v now := fun yes => removes v same early yes late
  have gap : ModeWithGap q e := ⟨finite,fun all => gone (all _ _)⟩
  obtain ⟨chain,start,on,steps,_⟩ := I.regressFromOrigin h q laws (live w now) gap event
  have up : Upstream q w now e chain := ⟨start,fun n => ⟨on n,(steps n).2⟩⟩
  exact ⟨⟨here,removes w rfl here event⟩,chain,up,fun n own =>
    gone (transmitsAlong q laws up _ _ n (own v same early))⟩

/-- Once a particular supplier is present at the later date in
the comparison, an excluding event and its producer cannot be
retained at the start. Other modes need no source condition. -/
theorem cuts.missing {z : X} {v : W} (cut : cuts q nature x w now later e)
    (laws : DatedLaws q) (cause : Link q y e) (same : nature x w = nature x v)
    (early : q.present x v now) (edge : Link q z x) (late : q.present z v later) :
    ¬ q.present y v now :=
  fun hit => cut v same early (laws.transmits _ _ cause.2.2.1 v now hit) z edge late

/-- The common-subject inference of III.5 uses co-presence
at the start only, and only for this particular pair. -/
theorem apartAt {world : World X} (out : ¬ intrinsic q nature x w now y)
    (common : ∀ a z, world.internalTo a z → ∀ u, q.present a u now ↔ q.present z u now) :
    ¬ world.internalTo y x ∧ ¬ Compatible world y x := by
  refine ⟨fun own => out (fun v _ early => (common y x own v).mpr early),?_⟩
  rintro ⟨z,a,b⟩
  exact out (fun v _ early => (common y z a v).mpr ((common x z b v).mp early))

/-- III.4–5. A capacity is tested at one exercise, with its own
dates. For the common subject argument, co-presence just at this
start suffices. No loss of the entire subject is assumed. -/
structure Exercise (q : Scope f Nat) (nature : X → W → N) (world : World X) : Prop where
  witness : ∀ y x, world.canDestroy y x → ∃ w now later e, now < later ∧
    ModeWithGap q x ∧ q.present x w now ∧ q.present y w now ∧ Link q y e ∧
    cuts q nature x w now later e ∧
    (∀ u z, Link q z x → q.present z u now → renews q nature x z u now) ∧
    (∀ a z, world.internalTo a z → ∀ u, q.present a u now ↔ q.present z u now)

end Ethica.Proofs.III.ExternalDestruction

namespace Ethica.Proofs.III

open I II PartIII ExternalDestruction

variable {X A W N : Type} {f : Frame X A W} {q : Scope f Nat}
  {nature : X → W → N} {x : X} {w : W} {now later : Nat}

/-- III.4. In any loss a real supplier stands down without
replacement, although both natures allow renewal. Every sufficient
account needs a differing external input. Where a positive event
excludes all continuations, even the source of that event lies
outside what must accompany this thing at the start. -/
theorem p4 (h : Ground f) (laws : DatedLaws q) (live : LiveAt q w now)
    (finite : ¬ Substance f x) (loss : Loss q x w now later) (le : now ≤ later)
    (step : ∀ z, Link q z x → q.present z w now → renews q nature x z w now) :
    (∃ z v, Link q z x ∧ q.present z w now ∧ ¬ q.present z w later ∧
      (∀ u, Link q u x → ¬ q.present u w later) ∧
      nature x w = nature x v ∧ nature z w = nature z v ∧
      q.present z v now ∧ q.present z v later ∧ q.present x v later ∧
      ¬ AccountsFor q nature x w now later (· = z) ∧
      ∀ inputs, AccountsFor q nature x w now later inputs →
        ∃ a, inputs a ∧ a ≠ x ∧ nature a w ≠ nature a v) ∧
    ∀ y e, q.present y w now → Link q y e → cuts q nature x w now later e →
      ¬ intrinsic q nature x w now y := by
  have mode : ModeWithGap q x := ⟨finite,fun all => loss.2 (all w later)⟩
  obtain ⟨z,v,edge,on,same,fixed,first,last,early,late,no⟩ :=
    continuation h laws live mode loss.1 step le
  have failed (u) (link : Link q u x) (present : q.present u w later) :=
    loss.2 (laws.transmits _ _ link.2.2.1 w later present)
  refine ⟨⟨z,v,edge,on,failed _ edge,failed,same,fixed,first,last,late,no,?_⟩,?_⟩
  · intro inputs account
    apply Classical.byContradiction
    intro none
    exact account v early same (fun a mem => Classical.byContradiction fun diff =>
      none ⟨a,mem,fun eq => diff (eq.symm ▸ same),diff⟩) late
  · intro y e _ cause cut own
    exact cut.missing laws cause same early edge last (own v same early)

theorem p5 {world : World X} (h : Ground f) (laws : DatedLaws q)
    (live : ∀ v n, LiveAt q v n) (test : Exercise q nature world) :
    E3P4 world ∧ E3P5 world := by
  have key (y x) (danger : world.canDestroy y x) :
      ¬ world.internalTo y x ∧ ¬ Compatible world y x := by
    obtain ⟨w,now,later,_,lt,mode,here,hit,cause,block,step,common⟩ :=
      test.witness y x danger
    have loss : Loss q x _ now later :=
      ⟨here,(cutsIff h laws (fun v => live v later) mode).mp block _ rfl here
        (laws.transmits _ _ cause.2.2.1 _ _ hit)⟩
    have out := (p4 h laws (live w now) mode.1 loss (Nat.le_of_lt lt) (step w)).2
    exact apartAt (out y _ hit cause block) common
  exact ⟨fun y x danger => (key _ _ danger).1,fun y x danger => (key _ _ danger).2⟩

end Ethica.Proofs.III
