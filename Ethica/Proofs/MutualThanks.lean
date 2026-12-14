import Ethica.Proofs.SharingUnderstanding
import Ethica.Proofs.SoughtRelief

namespace Ethica.Proofs.IV

open I II III PartII III.PromotingAction III.PowerVariation III.HelpfulImage
open III.StrengthOfDesire III.StrengthOfDesire.Circuit II.ConsequentIdeas III.Sustaining
open SharingUnderstanding JudgingDesire ConsciousValue RationalSources
open MutualReason AgreeingPower

variable {Y A V J F W : Type} {g : Frame Y A V} {q : Scope g Nat} {x y : Y}

namespace MutualThanks

/-- Two needs, each presenting the beneficiary with a range
of activities and a choice of admissible providers. -/
structure Need (q : Scope g Nat) (y : Y) where
  pool : Prop → (Y → Prop) → Prop
  allowed : Y → Prop
  works : ∀ p, organized q (pool p)
  possible : ∀ p, ∃ z, allowed z ∧ ∀ a, pool p a → a y → a z

namespace Need

variable (n : Need q y)

def common := ∃ z, n.allowed z ∧ ∀ p a, n.pool p a → a y → a z

def serves (stock : J → W → F) (question : W → Prop) :=
  ∃ policy : (J → F) → Y, ∀ w,
    n.allowed (policy (readings stock w)) ∧
    best q (n.pool (question w)) y (policy (readings stock w))

/-- Selecting a maximally useful provider in every case forces
access to the distinguishing fact unless one provider will do
for either need. Several providers can tie within each case. -/
theorem criterion (stock : J → W → F) (question : W → Prop) :
    n.serves stock question ↔ n.common ∨ From stock question := by
  classical
  constructor
  · rintro ⟨policy,all⟩
    by_cases same : n.common
    · exact .inl same
    right
    refine factor.mpr ⟨fun packet => best q (n.pool True) y (policy packet),?_⟩
    intro w
    obtain ⟨ok,top⟩ := all w
    apply propext
    constructor
    · intro yes
      apply Classical.byContradiction
      intro no
      rw [eq_false no] at top
      apply same
      refine ⟨_,ok,fun p => (maximum (n.works p)).mp ?_⟩
      by_cases a : p
      · rw [eq_true a]; exact yes
      rw [eq_false a]; exact top
    intro yes
    rw [eq_true yes] at top
    exact top
  rintro (⟨z,ok,works⟩|route)
  · exact ⟨fun _ => z,fun w => ⟨ok,(maximum (n.works _)).mpr (works _)⟩⟩
  obtain ⟨decode,right⟩ := factor.mp route
  let pick := fun p => Classical.choose (n.possible p)
  have status (p) := Classical.choose_spec (n.possible p)
  exact ⟨fun packet => pick (decode packet),fun w => by
    rw [← right w]; exact ⟨(status _).1,(maximum (n.works _)).mpr (status _).2⟩⟩

end Need

/-- A participant's earlier help uses the same actual output
as their own preservation. No equivalence of utilities is given. -/
theorem earlier (law : DatedLaws q) {w : V} (here : q.present x w 0)
    (team : shared q x y) : helps q x y 0 w := by
  have path := (directions team).1
  obtain ⟨_,supply,own,_,part,_⟩ := team
  obtain ⟨z,link,back⟩ := Sustaining.returns supply part own
  exact ⟨here,z,link,law.transmits _ _ link.2.2.1 w 0 here,back,along back path⟩

/-- Each reply uses local names for self and donor. The same
donor receives the offer and faces the specified practical need. -/
structure Reply (q : Scope g Nat) (x y : Y) where
  X : Type
  Attr : Type
  World : Type
  View : Type
  K : Type
  Keys : Type
  Fact : Type
  Prior : Type
  Msg : Type
  f : Frame X Attr World
  i : Ideas f
  o : Observer i View
  d : Trials o Nat
  r : CausalAccount f
  panel : X → Prop
  c : Circuit d r panel
  target : X
  act : X
  names : X → Y
  self : names o.subject = x
  donor : names target = y
  low : Nat
  high : Nat
  episode : FavouredBelief.Occasion d r panel target act true
  plan : Plan X
  lesson : Lesson Y Keys Fact Prop Prior Msg World
  need : Need q y

namespace Reply

variable (b : Reply q x y)

def forecast := b.plan.forecast b.target (b.c.source b.act)

/-- The earlier favour and present undertaking of III.Def.Aff.34
use two dated experiments. Their roles are explicitly matched.
More useful information is tested on the donor's choices. -/
def thanks (w : V) :=
  helps q y x 0 w ∧
  (SoughtRelief.feeling b.d (atTime b.d b.episode.base) b.r b.panel b.episode.date).love
    b.target () ∧ b.episode.aim ∧ Starts b.episode b.plan (b.c.source b.act) ∧
  command b.episode (b.c.source b.act) ∧
  b.need.serves (b.lesson.offered y (b.forecast true)) b.lesson.question ∧
  ¬ b.need.serves (b.lesson.offered y (b.forecast false)) b.lesson.question

/-- The two roles can be calibrated at common finite limits
without assuming that either one is grateful or even loved. -/
structure Trial (lo hi : Nat) where
  appraisal : Appraisal b.c b.episode b.low b.high b.K
  analysis : FiniteAnalysis b.f (· = b.c.source b.act)
  ready : Ready b.episode b.plan
  law : reports b.c b.episode b.plan
  first : Capacity (mind b.d b.r b.panel b.low) lo
  last : Capacity (mind b.d b.r b.panel b.high) hi
  source : ∀ j, Reason (b.d.during b.high) (b.lesson.stock j)
  proof : From b.lesson.stock b.lesson.question
  topic : ∀ w, b.lesson.question w ↔
    b.r.exerts w (b.i.idea (b.c.source b.act)) (b.i.idea b.act)

theorem effort {lo hi : Nat} (increase : lo < hi) (test : b.Trial lo hi) :
    Reason (b.d.during b.high) b.lesson.question ∧
    (SoughtRelief.feeling b.d (atTime b.d b.episode.base) b.r b.panel b.episode.date).love
      b.target () ∧ b.episode.aim ∧ Starts b.episode b.plan (b.c.source b.act) ∧
    command b.episode (b.c.source b.act) ∧
    (b.lesson.teaches y b.forecast ↔ b.lesson.reaches y) := by
  have j := test.appraisal
  have gain : moreWays (mind b.d b.r b.panel b.low) (mind b.d b.r b.panel b.high) :=
    ⟨hi,test.last.1,fun yes => (Nat.not_le_of_lt increase) (test.first.2 hi yes)⟩
  have know : certain b.c b.low b.high := by
    apply (comparison b.c j.lower j.higher).mpr
    simpa only [body,mind,moreWays,thresholds b.c.ground b.c.need j.lower.power,
      thresholds b.c.ground b.c.need j.higher.power] using gain
  obtain ⟨route,_,_,aim,move,issue,teach⟩ :=
    IV.p37 b.lesson test.source test.proof test.topic j know test.ready test.law
  obtain ⟨on,dep,path⟩ := j.traced test.analysis
  rw [j.matchLow,j.matchHigh] at gain
  exact ⟨route,⟨gain,_,b.d.represented b.c.ground b.c.reg _ _ on.event,
    b.c.source b.act,rfl,on.event,dep,path⟩,aim,move,issue,(teach y).1⟩

theorem offer {lo hi : Nat} (increase : lo < hi) (test : b.Trial lo hi)
    {w : V} (gift : helps q y x 0 w) :
    b.thanks w ↔ b.lesson.reaches y ∧ ¬ b.need.common := by
  obtain ⟨_,love,aim,move,issue,teach⟩ := b.effort increase test
  unfold thanks
  rw [b.need.criterion,b.need.criterion]
  constructor
  · rintro ⟨_,_,_,_,_,gain,absent⟩
    have no := fun h => absent (.inl h)
    exact ⟨teach.mp ⟨gain.resolve_left no,fun h => absent (.inr h)⟩,no⟩
  rintro ⟨known,no⟩
  have gave := teach.mpr known
  exact ⟨gift,love,aim,move,issue,.inr gave.1,fun bad => bad.elim no gave.2⟩

/-- The "only" direction for the sender. This does not use
Trial, in particular no derivation of the answer or assumption
of rational guidance over it. The sender's stock must cover
any side information available to the recipient. -/
theorem only {w : V} (given : b.thanks w)
    (roots : ∀ j, Reason (b.d.during b.high) (b.lesson.stock j))
    (prior : From b.lesson.stock (b.lesson.prior y)) :
    From b.lesson.stock b.lesson.question ∧
    Reason (b.d.during b.high) b.lesson.question := by
  classical
  obtain ⟨_,_,_,_,_,after,before⟩ := given
  have no := fun h => before ((b.need.criterion _ _).mpr (.inl h))
  obtain ⟨use,good⟩ := factor.mp (((b.need.criterion _ _).mp after).resolve_left no)
  obtain ⟨get,law⟩ := factor.mp prior
  have route : From b.lesson.stock b.lesson.question := by
    apply factor.mpr
    refine ⟨fun data => use (fun _ => (get data,
      if b.forecast true then some (b.lesson.send y data) else none)),?_⟩
    intro z
    simp only [law]
    exact good z
  exact ⟨route,origin roots route⟩

/-- A capacity gained through this service has a rational origin
for the donor if the packet itself is rationally available there.
The donor's standpoint is independent of the sender's. -/
theorem learned {X A O : Type} {f : Frame X A b.World} {i : Ideas f} (student : Observer i O)
    {w : V} (given : b.thanks w)
    (access : ∀ j, Reason student (b.lesson.offered y (b.forecast true) j)) :
    Reason student b.lesson.question := by
  obtain ⟨_,_,_,_,_,after,before⟩ := given
  have no := fun h => before ((b.need.criterion _ _).mpr (.inl h))
  exact origin access (((b.need.criterion _ _).mp after).resolve_left no)

end Reply
end MutualThanks
open MutualThanks

/-- IV.71. The same two people exchange roles. The superlative
concerns newly being able to select maximal services throughout
the tested circumstances. Access need not have a rational origin. -/
theorem mutualThanks (party : Bool → Y) (distinct : party true ≠ party false)
    (law : DatedLaws q) {w : V} (here : q.present (party true) w 0)
    (team : shared q (party true) (party false))
    (b : ∀ a, Reply q (party a) (party (!a))) {lo hi : Nat} (increase : lo < hi)
    (run : ∀ a, (b a).Trial lo hi) :
    (∀ a, (b a).o.subject ≠ (b a).target ∧
      helps q (party (!a)) (party a) 0 w ∧
      Reason ((b a).d.during (b a).high) (b a).lesson.question) ∧
    ((∀ a, (b a).thanks w) ↔
      ∀ a, (b a).lesson.reaches (party (!a)) ∧ ¬ (b a).need.common) := by
  have gift (a : Bool) : helps q (party (!a)) (party a) 0 w := by
    cases a
    · exact earlier law here team
    have there := transmits law (directions team).1 w 0 here
    obtain ⟨g,ok,on,also,one,two⟩ := team
    exact earlier law there ⟨g,ok,also,on,two,one⟩
  refine ⟨fun a => ⟨?_,gift a,((b a).effort increase (run a)).1⟩,
    forall_congr' fun a => (b a).offer increase (run a) (gift a)⟩
  intro eq
  have same := ((b a).self.symm.trans (congrArg (b a).names eq)).trans (b a).donor
  cases a
  · exact distinct same.symm
  exact distinct same

end Ethica.Proofs.IV
