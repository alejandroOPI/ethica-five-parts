import Ethica.Proofs.Rivalry
import Ethica.Proofs.ReturnedJoy
import Ethica.Proofs.OpposedTransition

namespace Ethica.Proofs.III

open I II PartII PartIII FavouredBelief ApprovalEffort Rivalry SharedPreference
open SharedTransition PowerVariation HelpfulImage Imagery ImaginedAffection Coactivation

variable {F X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X}

namespace JealousAttachment

variable (u : Audience F x) (p : Occasion d r panel x a true)
  (n : Occasion d r panel x a false)

/-- The original love concerns this person in the same sequence
of bodily trials. The selected ability is the only tested one
not already available before the encounter. -/
structure Prior : Prop where
  love : (PreservingLove.encounter d (atTime d p.base) r panel p.start p.e).love x ()
  need : requiresBody r o.subject panel
  base : TrialsOfPower (atTime d p.base) r panel
  first : TrialsOfPower (atTime d p.start) r panel
  now : TrialsOfPower (atTime d p.date) r panel
  others : ∀ b, panel b → b ≠ a → f.holds (d.date p.base) b
  play : Replay d r panel x p.e p.start p.date
  controlled : ∀ v, d.event p.date o.subject v → IncludesNature f v x →
    control (atTime d p.base) (atTime d p.date) r panel v

theorem renew (h : Ground f) (reg : d.Registered r o.subject) (prior : Prior p) :
    p.feels ∧ Path f.cause x a := by
  have first := (PreservingLove.loveIff h prior.need prior.base prior.first).mp prior.love
  obtain ⟨b,gain⟩ := SupportForImages.witness first.increase
  have eq : b = a := Classical.byContradiction fun ne =>
    gain.2 ⟨gain.1.1,(),member prior.need gain.1.1 (prior.others _ gain.1.1 ne)⟩
  subst b
  obtain ⟨small,shared,_,inside,minimal⟩ := p.positive rfl
  obtain ⟨cause,change,_⟩ := III.p12 h p.op reg p.depicted small shared prior.need
    first.contact gain first.other prior.play prior.base prior.now prior.controlled
    p.view p.dates p.law p.within inside minimal
  exact ⟨change,cause⟩

/-- The two claims are different. The viewer wants to remain the
only friend at the old level. The other friend is pictured as
receiving at least the reported degree. Each possible distribution
is indexed by the other friend's degree. -/
def precedence (old reported : Nat) : Allotment Nat u.Y X where
  openTo k y g := g = x ∧ ((y = u.observer.subject ∧ k < old) ∨
    (y = u.spectator ∧ reported ≤ k))

theorem obstacle (old reported : Nat) :
    ¬ (precedence u old reported).joint u.observer.subject u.spectator x ↔
      old ≤ reported := by
  constructor
  · intro none
    exact Nat.le_of_not_lt (fun less =>
      none ⟨reported,⟨rfl,.inl ⟨rfl,less⟩⟩,rfl,.inr ⟨rfl,Nat.le_refl _⟩⟩)
  rintro le ⟨k,⟨_,left⟩,_,right⟩
  exact Nat.not_lt_of_ge (Nat.le_trans le (right.resolve_left
    (fun h => u.distinct h.1.symm)).2) (left.resolve_right (fun h => u.distinct h.1)).2

theorem restraint {old reported : Nat}
    (gain : p.feels) (cmp : Comparison u p n (precedence u old reported) z) :
    n.feels ↔ old ≤ reported ∧ ¬ ApprovalEffort.bypass d r a z n.date :=
  (lossIff u p n _ gain cmp).trans (and_congr_left fun _ => obstacle u old reported)

/-- A pictured explanation of the new bond. Which conditions
give the rival access to a degree of friendship? Which of them
are attributed to the beloved? -/
structure Offer (X : Type) where
  grants : (X → Prop) → Nat → Prop
  present : X → Prop
  byWhom : X → Option X

namespace Offer
variable (b : Offer X)

def possible (state : X → Prop) (k : Nat) :=
  ∃ req l, b.grants req l ∧ k ≤ l ∧ ∀ y, req y → state y

def depends (x : X) (k : Nat) :=
  ¬ b.possible (fun y => b.present y ∧ b.byWhom y ≠ some x) k

theorem necessary (x : X) (k : Nat) :
    b.depends x k ↔ ∀ req l, b.grants req l → k ≤ l →
      (∀ y, req y → b.present y) → ∃ y, req y ∧ b.byWhom y = some x := by
  constructor
  · intro no req l rule le ready
    exact Classical.byContradiction fun miss => no ⟨req,l,rule,le,fun y mem =>
      ⟨ready y mem,fun eq => miss ⟨y,mem,eq⟩⟩⟩
  rintro all ⟨req,l,rule,le,active⟩
  obtain ⟨y,mem,eq⟩ := all req l rule le (fun y key => (active y key).1)
  exact (active y mem).2 eq

end Offer

/-- The audience scene supplies the image of the rival. Its
pleasure concerns the person x, identified separately by name.
The comparison supplies the image of the beloved with the rival
claim. The use of these scenes as parts of one episode is a reading. -/
def otherImage :=
  presents u.trials u.observer.subject (signature u.ideas) u.excludes
    u.start u.impact u.date u.spectator

theorem pictured : otherImage u :=
  u.imitation.1

/-- True names the beloved and false the rival. Two standards
of credit. Omission of the beloved's contribution removes the
obstacle. On the associative reading of III.15C, a rival cue
reviving the beloved's image can also receive credit. -/
def anger (b : Offer X) (old : Nat) (archive : Archive Bool K) (now : Nat) :
    V.Context Unit Bool Bool where
  joy _ := False
  sadness _ := n.feels
  withIdea _ who := if who then
    presents d o.subject (signature i) n.vetoes n.start n.e n.date x else otherImage u
  presents cue who := cue = who ∧
    if who then b.possible b.present old ∧ b.depends x old else archive.imaged now false true

theorem credit (b : Offer X) (old : Nat) (archive : Archive Bool K) (now : Nat) :
    let c := anger u n b old archive now
    (c.hate true () ↔ n.feels ∧ b.possible b.present old ∧ b.depends x old) ∧
    (c.hate false () ↔ n.feels ∧ archive.imaged now false true) := by
  intro c
  constructor
  · constructor
    · rintro ⟨loss,_,_,rfl,evidence⟩
      exact ⟨loss,evidence⟩
    exact fun ⟨loss,evidence⟩ => ⟨loss,true,n.depicted,rfl,evidence⟩
  constructor
  · rintro ⟨loss,_,_,rfl,evidence⟩
    exact ⟨loss,evidence⟩
  exact fun ⟨loss,evidence⟩ => ⟨loss,false,pictured u,rfl,evidence⟩

abbrev earlier := u.pictured.body.available (fun _ => False)
abbrev later := u.pictured.body.available (FellowFeeling.shown u.frame u.mark u.feeling)
abbrev start := u.pictured.body.number (fun _ => False)
abbrev finish := u.pictured.body.number (FellowFeeling.shown u.frame u.mark u.feeling)

noncomputable def response (tests : List Nat) (trial : Nat → Nat) :=
  exercised (fun j => thinking (atTime d j) r panel) (i.idea a) tests trial

/-- III.23's opposite reading of reports. A yes to a question
about the rival's powers selects the constrained trial. The
exercise of thought is measured on those actual trials. -/
theorem envyIff (loss : n.feels) {image : Nat → Prop}
    (yes : image n.date) (no : ¬ image n.base)
    {tests : List Nat} {before after : Nat → Nat}
    (first : Graded image n.date n.base tests (earlier u) before)
    (last : Graded image n.date n.base tests (later u) after) :
    response (d := d) (r := r) (panel := panel) (a := a) tests after <
      response (d := d) (r := r) (panel := panel) (a := a) tests before ↔
      crosses tests (start u) (finish u) := by
  let mind := fun j => thinking (atTime d j) r panel
  have change : new (mind n.date) (mind n.base) (i.idea a) := loss
  unfold response
  rw [OpposedTransition.sampled (mind := mind) yes no change (u.pictured.body.a.countBody _) last,
    OpposedTransition.sampled (mind := mind) yes no change (u.pictured.body.a.countBody _) first]
  exact reverseSlots (by decide : 0 < 1) _ _ _

/-- III.35S. Test a further reading on which every level
attained through the old return but not at baseline loses the
same exercise under rivalry. This compares the component tied
to the old return, not the total hatred or an earlier antipathy. -/
def channel (loss : n.feels) : Channel X :=
  ⟨thinking (atTime d n.base) r panel,thinking (atTime d n.date) r panel,i.idea a,loss⟩

noncomputable def deprived (loss : n.feels) (tests : List Nat) (lo hi : Nat) :=
  (channel n loss).response tests hi - (channel n loss).response tests lo

theorem strength {G H : Type} {v : Audience H x} (loss : n.feels)
    (s t : ReturnedJoy.Report G v) (plan : PromotingAction.Plan X) (op : X)
    (same : s.comparable t) (first : s.pleased plan op) (last : t.pleased plan op)
    (happy : Affect.seeks s.heard.depicted) (tests : List Nat) :
    deprived n loss tests s.start s.finish < deprived n loss tests t.start t.finish ↔
      s.glory plan op < t.glory plan op ∧ crosses tests s.finish t.finish := by
  have rank : s.glory plan op < t.glory plan op ↔ s.finish < t.finish := by
    simp only [ReturnedJoy.Report.glory,first,last,ite_true]
    exact (s.order t same happy).2
  have up : s.start < s.finish := (s.heard.pictured.body.direction _).1.mp happy
  unfold deprived
  rw [rank,← same.1,← (channel n loss).order]
  have le := (channel n loss).monotone tests (Nat.le_of_lt up)
  have strict := crossed tests s.finish t.finish
  have test := (channel n loss).order tests s.finish t.finish
  constructor
  · intro greater
    have increase : (channel n loss).response tests s.finish <
        (channel n loss).response tests t.finish := by omega
    exact ⟨strict (test.mp increase),increase⟩
  rintro ⟨_,increase⟩
  omega

/-- III.31 applied to the rival as an additional admirer. This
tests constancy of love, independently of the occasion inhibiting
the effort to retain precedence. -/
def reinforcement :=
  ∀ {T L : Type} (m : SharedPreference.Memory T L) (former : Nat → Prop) (date : Nat),
    m.firmer former (SharedPreference.Memory.add former date ((episode u u.names).love x ())) ↔
      m.intact date ∧ m.independent date former

end JealousAttachment

open JealousAttachment

/-- III.35. The alleged equality of rank matters through the
exclusive effort. Neither blaming the beloved nor assigning the
pain to the rival follows simply from a check on the exercise.
The last comparison tests sadness at the rival's pleasure. -/
theorem p35 (u : Audience F x) (p : Occasion d r panel x a true)
    (n : Occasion d r panel x a false) (plan : PromotingAction.Plan X)
    (h : Ground f) (reg : d.Registered r o.subject)
    (enjoys : Audience.reacts true u.depicted) (named : identifies u u.names x)
    (prior : Prior p) (support : PromotingAction.Ready p plan)
    {old reported previous : Nat} (alone : previous < old) (matchRank : old ≤ reported)
    (cmp : Comparison u p n (precedence u old reported) z)
    (closed : ¬ ApprovalEffort.bypass d r a z n.date)
    (b : Offer X) (grant : b.possible b.present reported)
    (archive : Archive Bool K) (now : Nat)
    {image : Nat → Prop} (yes : image n.date) (no : ¬ image n.base)
    {tests : List Nat} {before after : Nat → Nat}
    (first : Graded image n.date n.base tests (earlier u) before)
    (last : Graded image n.date n.base tests (later u) after) :
    let c := anger u n b old archive now
    previous < reported ∧ Path f.cause x a ∧ reinforcement u ∧
    (episode u u.names).love x () ∧ p.aim ∧ PromotingAction.Begins p plan ∧ n.feels ∧
    (c.hate true () ∧ c.hate false () ∧
      response (d := d) (r := r) (panel := panel) (a := a) tests after <
      response (d := d) (r := r) (panel := panel) (a := a) tests before ↔
      b.depends x old ∧ archive.imaged now false true ∧ crosses tests (start u) (finish u)) := by
  intro c
  obtain ⟨gain,cause⟩ := renew p h reg prior
  obtain ⟨aim,act⟩ := III.p28 p plan h reg gain support
  have loss := (restraint u p n gain cmp).mpr ⟨matchRank,closed⟩
  obtain ⟨req,l,rule,le,active⟩ := grant
  have offered : b.possible b.present old := ⟨req,l,rule,Nat.le_trans matchRank le,active⟩
  have stronger : reinforcement u := by
    intro T L m former date
    exact (III.p31 u enjoys u.names m (fun _ => former) date).1.trans (and_iff_right named)
  refine ⟨Nat.lt_of_lt_of_le alone matchRank,cause,stronger,(attached u u.names enjoys).mpr named,aim,act,loss,?_⟩
  have proof := credit u n b old archive now
  rw [show c = _ from rfl,proof.1,proof.2,envyIff u n loss yes no first last]
  simp [loss,offered]

end Ethica.Proofs.III
