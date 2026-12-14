import Ethica.Proofs.ReturnedJoy

namespace Ethica.Proofs.III

open I II PartII PartIII Affect ApprovalEffort FavouredBelief PromotingAction
open PowerVariation HelpfulImage Imagery ImaginedAffection PreservingLove
open RequitedLove ReturnedJoy

variable {X A W O F G S R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a v : X}
  {u : Audience F x} {plan : PromotingAction.Plan X}

namespace UngratefulResponse

/-- The alternative receptions are reports of one registered deed.
The name given to a condition is what the recipient knows about
the donor. The signal is what the donor hears in return. -/
structure Delivery (u : Audience F x) (G S R : Type) where
  report : S → Report G u
  names : S → X → Option u.Y
  signal : S → R

namespace Delivery

variable (b : Delivery u G S R) (w : S)

def empty (plan : PromotingAction.Plan X) (v : X) :=
  ∀ s, b.signal w = b.signal s → ¬ (b.report s).returned plan v (b.names s)

def excludesJoy (plan : PromotingAction.Plan X) (v : X) :=
  ∀ s, b.signal w = b.signal s → ¬ 0 < (b.report s).glory plan v

/-- The recipient may identify the benefactor by *another*
necessary condition even if the particular deed is anonymous. -/
def namesDonor (plan : PromotingAction.Plan X) (v : X) (s : S) :=
  ∃ y, (b.names s y).map (b.report s).people = some (b.report s).heard.observer.subject ∧
    ∀ req, plan.rule x req → plan.enough v req → req y

theorem joy (turn : plan.turns x true v) (s : S)
    (key : (b.report s).code (b.report s).deed = plan.key v) :
    0 < (b.report s).glory plan v ↔ seeks (b.report s).heard.depicted := by
  have test := ((b.report s).credit plan v turn key).2
  by_cases yes : (b.report s).pleased plan v
  · have high := test.mp yes
    have own : seeks (b.report s).heard.response :=
      (b.report s).heard.copy (up := true) high
    have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) own
    simpa [Report.glory,yes,high] using pos
  simp [Report.glory,yes,mt test.mpr yes]

theorem response (turn : plan.turns x true v) (s : S)
    (key : (b.report s).code (b.report s).deed = plan.key v) :
    (b.report s).returned plan v (b.names s) ↔
      0 < (b.report s).glory plan v ∧ b.namesDonor plan v s := by
  rw [b.joy turn s key]
  have eq : RequitedLove.reaction (b.report s).heard plan v true =
      (b.report s).heard.depicted := by
    have marks := funext fun k => propext
      ((RequitedLove.sign (b.report s).heard plan v true k).trans (and_iff_left turn.1))
    unfold RequitedLove.reaction
    rw [marks]
  constructor
  · intro warm
    have glad : seeks (b.report s).heard.depicted := eq ▸
      (show seeks (RequitedLove.reaction (b.report s).heard plan v true) from warm.1)
    exact ⟨glad,(creditIff _ _ _ glad turn _ _).mp warm⟩
  rintro ⟨glad,names⟩
  exact (creditIff _ _ _ glad turn _ _).mpr names

/-- Under the negative reading of reception, a remaining
prospect of self-regarding joy is precisely an attribution gap. -/
theorem gap (turn : plan.turns x true v) (seen : b.empty w plan v)
    (same : ∀ s, b.signal w = b.signal s →
      (b.report s).code (b.report s).deed = plan.key v) :
    ¬ b.excludesJoy w plan v ↔ ∃ s, b.signal w = b.signal s ∧
      seeks (b.report s).heard.depicted ∧ ¬ b.namesDonor plan v s := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro s hit glad
    exact none ⟨s,hit,(b.joy turn _ (same s hit)).mp glad,
      fun named => seen s hit ((b.response turn _ (same s hit)).mpr ⟨glad,named⟩)⟩
  rintro ⟨s,hit,yes,_⟩ all
  exact all s hit ((b.joy turn _ (same s hit)).mpr yes)

theorem refused (turn : plan.turns x true v) (seen : b.empty w plan v)
    (same : ∀ s, b.signal w = b.signal s →
      (b.report s).code (b.report s).deed = plan.key v)
    (recognise : ∀ s, b.signal w = b.signal s → seeks (b.report s).heard.depicted →
      b.names s (plan.key v) = some u.observer.subject) :
    b.excludesJoy w plan v := by
  intro s hit high
  exact seen s hit ((b.report s).shared plan v turn (same s hit) _
    (recognise s hit ((b.joy turn _ (same s hit)).mp high))
    ((b.joy turn _ (same s hit)).mp high)).1

/-- Interpret a registered mark as excluding the hoped-for
source when it carries just this decisive message. -/
def contrary {Y : Type} (plan : PromotingAction.Plan X) (v : X)
    (mark : Y → R → Prop) (source : Y) (z y : Y) :=
  mark z (b.signal w) ∧ y = source ∧ b.excludesJoy w plan v

end Delivery

/-- The love route uses the forecast secured by III.33. The
other route requires no previous attachment to the recipient.
In both cases the active setting must really have been selected
and must make the difference in the plan. -/
structure Deed (u : Audience F x) (c : Occasion d r panel x a true)
    (plan : PromotingAction.Plan X) (v : X) : Prop where
  act : Starts c plan v
  turn : plan.turns x true v
  benefit : seeks u.depicted

theorem fromLove (c : Occasion d r panel x a true) (love : RequitedLove.Bond u)
    (motive : love.loves) (aim : love.attends)
    (label : X → X → Option u.Y) (response : seeksReturn u plan c label)
    (positive : seeks u.depicted) :
    ∃ v, Deed u c plan v ∧ love.loves ∧ love.attends ∧
      (reply u plan v (label v)).love u.observer.subject true := by
  obtain ⟨op,start,turn,yes,_⟩ := response
  exact ⟨op,⟨start,turn,positive⟩,motive,aim,yes⟩

variable {B T V : Type} {g : Frame X B T} {j : Ideas g} {q : Observer j V}
  {trials : Trials q Nat} {causes : CausalAccount g} {checks : X → Prop}
  {source target : X} {n : Nat}

variable (p : Occasion trials causes checks source target true)

/-- Calibrate two imagined returns of the same gift to bodily
exercises at the giver's earlier contact with the cause of glory.
The loved source, the deed and the recipient have distinct roles. -/
structure Anticipation (s t : Report G u) : Prop where
  matched : s.comparable t
  low : seeks s.heard.depicted
  high : seeks t.heard.depicted
  wanted : s.heard.depicted.joy < t.heard.depicted.joy
  need : requiresBody causes q.subject checks
  base : TrialsOfPower (atTime trials p.base) causes checks
  first : TrialsOfPower (atTime trials p.start) causes checks
  up : control (atTime trials p.base) (atTime trials p.start) causes checks p.e
  down : control (atTime trials p.start) (atTime trials p.base) causes checks p.e
  initial : Capacity (bodily (atTime trials p.base) causes checks) s.finish
  final : Capacity (bodily (atTime trials p.start) causes checks) t.finish
  hit : BodilyDispositions.contact trials.event causes trials.date p.start q.subject source p.e

theorem expected (h : Ground g) {s t : Report G u} (hope : Anticipation p s t)
    (turn : plan.turns x true v)
    (one : s.code s.deed = plan.key v) (two : t.code t.deed = plan.key v) :
    s.glory plan v < t.glory plan v ∧
    (encounter trials (atTime trials p.base) causes checks p.start p.e).love source () := by
  have lower := (s.credit plan v turn one).2.mpr hope.low
  have upper := (t.credit plan v turn two).2.mpr hope.high
  have joy := ((s.order t hope.matched hope.low).2.mpr
    ((s.order t hope.matched hope.low).1.mp hope.wanted))
  have gain := (s.exercise t hope.matched hope.low h hope.need hope.base hope.first
    hope.up hope.down hope.initial hope.final).1.mp hope.wanted
  refine ⟨by simpa [Report.glory,lower,upper] using joy,
    gain,_,(atTime trials p.start).represented h hope.first.reg () p.e hope.hit.1,
    rfl,hope.hit,?_⟩
  exact fun a key live => ⟨(),(hope.up () _ key live).choose_spec.1⟩

/-- III.19 conditions on the image of the source of glory.
The negative report has to be registered in the same series.
No veto, increase, disappearance of an image or sadness is a
field of the test. -/
structure Test (mark : X → R → Prop) (message : R)
    (excludes : X → X → Prop) (n : Nat) : Prop where
  later : p.start ≤ p.date
  trace : ∃ z, trials.event p.date q.subject z ∧ g.needs z source
  fresh : ∀ z, trials.event p.date q.subject z → ¬ mark z message
  received : ∃ z, trials.event n q.subject z ∧ mark z message
  play : Replay trials causes checks source p.e p.start p.date
  now : TrialsOfPower (atTime trials p.date) causes checks
  control : ∀ z, trials.event p.date q.subject z → IncludesNature g z source →
    PowerVariation.control (atTime trials p.base) (atTime trials p.date) causes checks z
  conflict : ∀ a, new (bodily (atTime trials p.base) causes checks)
    (bodily (atTime trials p.start) causes checks) a → conflicts trials causes excludes n source a
  isolate : ∀ a, new (bodily (atTime trials p.base) causes checks)
    (bodily (atTime trials p.start) causes checks) a →
    ∀ z, trials.event p.date q.subject z → IncludesNature g z source →
      apart causes (trials.date p.date) (trials.date n) (j.idea z) (j.idea a)
  bounded : ∃ k, Capacity (thinking (atTime trials n) causes checks) k
  remains : ∀ y, thinking (atTime trials n) causes checks y →
    thinking (atTime trials p.date) causes checks y

variable {p}

/-- Gratitude in III.Def.Aff.34 adds an effort to benefit the
giver. Ruling out that effort need not rule out reciprocal love.
Require the means only in compatible cases of a warm reception. -/
theorem noEffort {b : Delivery u G S R} {w : S}
    (returning : S → Prop)
    (seen : ∀ s, b.signal w = b.signal s →
      ¬ ((b.report s).returned plan v (b.names s) ∧ returning s))
    (ready : ∀ s, b.signal w = b.signal s →
      (b.report s).returned plan v (b.names s) → returning s) :
    b.empty w plan v :=
  fun s same warm => seen s same ⟨warm,ready s same warm⟩

end UngratefulResponse

open UngratefulResponse

/-- III.42 on the reading of an ungrateful reception as no
return of love. The donor contemplates the stronger of two
favourable responses as a possibility, while a different response
is still open. The later sign excludes the relevant prospect.
From this we obtain an actual loss on the calibrated panel. -/
theorem p42 {B T V : Type} {g : Frame X B T} {j : Ideas g} {q : Observer j V}
    {trials : Trials q Nat} {causes : CausalAccount g} {checks : X → Prop}
    {source target : X} {n : Nat}
    {c : Occasion d r panel x a true} (deed : Deed u c plan v)
    (b : Delivery u G S R) (w low high : S)
    (same : ∀ s, (b.report s).code (b.report s).deed = plan.key v)
    (p : Occasion trials causes checks source target true)
    (h : Ground g) (reg : trials.Registered causes q.subject)
    (hope : Anticipation p (b.report low) (b.report high))
    (before : S → Prop) (possible : before high ∧ before w)
    (seen : b.empty w plan v)
    (recognise : ∀ s, b.signal w = b.signal s → seeks (b.report s).heard.depicted →
      b.names s (plan.key v) = some u.observer.subject)
    (mark : X → R → Prop)
    (test : Test p mark (b.signal w) (b.contrary w plan v mark source) n) :
    let excludes := b.contrary w plan v mark source
    seeks (RequitedLove.reaction u plan v true) ∧ ¬ seeks (RequitedLove.reaction u plan v false) ∧
    (b.report low).glory plan v < (b.report high).glory plan v ∧
    (∃ s, before s ∧ 0 < (b.report s).glory plan v) ∧
    (∃ s, before s ∧ ¬ 0 < (b.report s).glory plan v) ∧
    b.excludesJoy w plan v ∧
    presents trials q.subject (signature j) excludes p.start p.e p.date source ∧
    p.aim ∧ ¬ presents trials q.subject (signature j) excludes p.start p.e n source ∧
    moreWays (thinking (atTime trials n) causes checks)
      (thinking (atTime trials p.date) causes checks) ∧
    ∃ a z, Actual trials causes q.subject p.date z ∧ IncludesNature g z source ∧
      PursuingImages.toward p.q p.t p.m p.out (j.idea q.subject) (j.idea z) (trials.date p.date) ∧
      new (thinking (atTime trials p.base) causes checks)
        (thinking (atTime trials p.date) causes checks) (j.idea a) ∧
      new (thinking (atTime trials n) causes checks)
        (thinking (atTime trials p.date) causes checks) (j.idea a) ∧
      decisive causes (trials.date p.date) (trials.date n) (j.idea z) (j.idea a) := by
  intro excludes
  obtain ⟨rank,love⟩ := expected p h hope deed.turn (same _) (same _)
  have ruled := b.refused w deed.turn seen (fun s _ => same s) recognise
  have clear : ¬ veto trials q.subject excludes p.date source :=
    fun ⟨z,ev,mark,_⟩ => test.fresh z ev mark
  obtain ⟨z,hit,tag⟩ := test.received
  have stop : veto trials q.subject excludes n source := ⟨z,hit,tag,rfl,ruled⟩
  obtain ⟨_,common,_,inside,minimal⟩ := p.positive rfl
  obtain ⟨image,effort,_,absent,_,_,a,y,_,real,origin,act,up,lost,input⟩ :=
    III.p19 h p.op reg love hope.need hope.base hope.first test.later
      common test.trace clear test.play test.now test.control p.view p.dates p.law p.within
      inside minimal stop test.conflict test.isolate
  obtain ⟨k,cap⟩ := test.bounded
  exact ⟨(joyIff u plan v deed.benefit true).mpr deed.turn.1,
    mt (joyIff u plan v deed.benefit false).mp deed.turn.2,rank,
    ⟨high,possible.1,Nat.lt_of_le_of_lt (Nat.zero_le _) rank⟩,
    ⟨w,possible.2,ruled w rfl⟩,ruled,image,effort,absent,
    ⟨k+1,adjoinMovement cap.1 test.remains lost.1 lost.2,
      fun fits => Nat.not_succ_le_self _ (cap.2 _ fits)⟩,
    a,y,real,origin,act,up,lost,input⟩

end Ethica.Proofs.III
