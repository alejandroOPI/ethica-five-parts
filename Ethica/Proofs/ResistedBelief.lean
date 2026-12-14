import Ethica.Proofs.OpposedTransition
import Ethica.Proofs.FavouredBelief

namespace Ethica.Proofs.III

open I II PowerVariation SharedTransition OpposedTransition

namespace ResistedBelief

variable {X Y : Type} {mind : Nat → X → Prop} {token : X} {image : Nat → Prop}
  {n l low high : Nat} {tests : List Nat} {left right : Nat → Nat}
  {fewer more : Y → Prop}

/-- Each crossed question has an actual mental witness. The loss
in the pictured body goes with an exercise in the viewer. Read the
same pair in reverse for a gain in the person hated. -/
theorem difference (yes : image n) (no : ¬ image l)
    (change : new (mind n) (mind l) token)
    (lower : Graded image n l tests fewer left)
    (higher : Graded image n l tests more right) :
    (exercised mind token tests right < exercised mind token tests left ↔
      ∃ k ∈ tests, ¬ Fits fewer k ∧ Fits more k) ∧
    ∀ k ∈ tests, new (mind (right k)) (mind (left k)) token ↔
      ¬ Fits fewer k ∧ Fits more k := by
  refine ⟨gradedOrder yes no change lower higher,?_⟩
  intro k member
  rw [← lower.reads k member,← higher.reads k member]
  rcases lower.pair k member with first|first <;>
    rcases higher.pair k member with second|second <;>
    simp [first,second,new,yes,no,change.1,change.2]

/-- If no question distinguishes two unequal levels, the same
exercise occurs or fails on both reports for every tested item. -/
theorem blind (yes : image n) (no : ¬ image l)
    (change : new (mind n) (mind l) token)
    (small : Capacity fewer low) (large : Capacity more high)
    (lower : Graded image n l tests fewer left)
    (higher : Graded image n l tests more right)
    (order : low ≤ high) (miss : ¬ crosses tests low high) :
    exercised mind token tests right = exercised mind token tests left ∧
    ∀ k ∈ tests, (mind (right k) token ↔ mind (left k) token) := by
  have same (k) (member : k ∈ tests) : right k = left k := by
    have a := (lower.reads k member).trans (fitsIffCount small k)
    have b := (higher.reads k member).trans (fitsIffCount large k)
    have bad : ¬ (low < k ∧ k ≤ high) := fun both => miss ⟨k,member,both⟩
    rcases lower.pair k member with lo|lo <;> rcases higher.pair k member with hi|hi <;>
      rw [lo] at a <;> rw [hi] at b <;> simp [yes,no] at a b <;> first | exact hi.trans lo.symm | omega
  have neither := difference (mind := mind) yes no change lower higher
  have other := difference (mind := mind) yes no change higher lower
  constructor
  · apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      rw [gt_iff_lt,other.1]
      rintro ⟨k,_,off,on⟩
      exact off ((fitsIffCount large _).mpr (Nat.le_trans (small.2 _ on) order))
    apply Nat.le_of_not_gt
    rw [gt_iff_lt,neither.1]
    rintro ⟨k,mem,off,on⟩
    exact miss ⟨k,mem,Nat.lt_of_not_ge (mt (fitsIffCount small _).mpr off),large.2 _ on⟩
  exact fun k mem => by rw [same k mem]

section Scholium
variable {S O : Type} (j : Judgment S O Nat) (s : S)

/-- III.26S. Separate a reported effort from the additional policy
for adopting an opinion. No still possible estimate would give the
observer a strictly larger response. Ties remain open. -/
def adopts (score : Nat → Nat) :=
  ∀ v, j.signal s = j.signal v → score (j.reality v) ≤ score (j.interpret (j.signal s))

theorem preferred (score : Nat → Nat) (pick : adopts j s score) :
    score (j.reality s) < score (j.interpret (j.signal s)) ↔
      ∃ v, j.signal s = j.signal v ∧ score (j.reality s) < score (j.reality v) := by
  constructor
  · obtain ⟨v,ok,real⟩ := j.supported s
    exact fun yes => ⟨v,ok,real ▸ yes⟩
  exact fun ⟨v,ok,yes⟩ => Nat.lt_of_lt_of_le yes (pick v ok)

variable (c : Channel X) (questions : List Nat)

/-- At the tested levels the endorsed abilities of a hated person
are exactly those common to all compatible scenes. Untested abilities
are unrestricted. This characterizes the selection policy. -/
theorem enemyIff :
    adopts j s (c.reverseResponse questions) ↔
    ∀ k ∈ questions, (k ≤ j.interpret (j.signal s) ↔
      ∀ v, j.signal s = j.signal v → k ≤ j.reality v) := by
  constructor
  · intro pick k tested
    constructor
    · intro yes v same
      apply Nat.le_of_not_gt
      intro bad
      exact Nat.not_lt_of_ge (pick v same)
        ((c.reverseOrder questions _ _).mpr ⟨k,tested,bad,yes⟩)
    obtain ⟨v,ok,real⟩ := j.supported s
    exact fun all => real.symm ▸ all v ok
  intro common v same
  apply Nat.le_of_not_gt
  rw [gt_iff_lt,c.reverseOrder]
  rintro ⟨k,tested,low,high⟩
  exact Nat.not_lt_of_ge ((common k tested).mp high v same) low

/-- A parallel characterization for the subject or a loved person.
At a tested level just one compatible scene need support the claim. -/
theorem lovedIff :
    adopts j s (c.response questions) ↔
    ∀ k ∈ questions, (k ≤ j.interpret (j.signal s) ↔
      ∃ v, j.signal s = j.signal v ∧ k ≤ j.reality v) := by
  constructor
  · intro pick k tested
    constructor
    · obtain ⟨v,ok,real⟩ := j.supported s
      exact fun yes => ⟨v,ok,real ▸ yes⟩
    rintro ⟨v,same,yes⟩
    apply Nat.le_of_not_gt
    intro bad
    exact Nat.not_lt_of_ge (pick v same) ((c.order questions _ _).mpr ⟨k,tested,bad,yes⟩)
  intro possible v same
  apply Nat.le_of_not_gt
  rw [gt_iff_lt,c.order]
  rintro ⟨k,tested,low,high⟩
  exact Nat.not_lt_of_ge ((possible k tested).mpr ⟨v,same,high⟩) low

/-- Count the joy of belittling another by comparison with the
response to a just estimate. A supported underestimate on its own
need not increase the observer's power. -/
theorem disparagement (pick : adopts j s (c.reverseResponse questions)) :
    (c.reverseResponse questions (j.reality s) <
      c.reverseResponse questions (j.interpret (j.signal s)) ↔
      ∃ v, j.signal s = j.signal v ∧ crosses questions (j.reality v) (j.reality s)) ∧
    (c.reverseResponse questions (j.reality s) <
      c.reverseResponse questions (j.interpret (j.signal s)) →
      j.interpret (j.signal s) < j.reality s ∧ ¬ ClearAt j s) := by
  constructor
  · rw [preferred j s _ pick]
    simp only [c.reverseOrder]
  intro joy
  have under := crossed _ _ _ ((c.reverseOrder _ _ _).mp joy)
  obtain ⟨v,same,equal⟩ := j.supported s
  exact ⟨under,fun clear => Nat.lt_irrefl _ ((equal.trans (clear v same).symm) ▸ under)⟩

end Scholium


end ResistedBelief

open PartII PartIII AwareEffort ActualEssence Sustaining Imagery HelpfulImage
  ImaginedAffection PursuingImages SupportForImages SoughtRelief RecallRelief
  Coactivation HinderingImage ResistedBelief

variable {X A W O S N Act K J Y : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n j start : Nat} {a e x y u : X}
  {news : X → X → Prop} {keys : K → Option X} {arch : Archive X J}
  {tests : List Nat} {fewer more : Y → Prop} {left right : Nat → Nat}

namespace ResistedBelief

/-- Affirmation of the adverse report. A positive exercise by the
observer goes to the idea of a supplier. That supplier contributes
to a perceived sign excluding the higher level. Bare failure to
picture the higher level would not give this positive response. -/
def supports (d : Trials o Nat) (r : CausalAccount f) (q : Scope f Nat)
    (t : History f W Act) (m : Mechanism f Act K Prop) (out : Output X K Prop)
    (news : X → X → Prop) (n : Nat) (x a u : X) :=
  d.event n o.subject a ∧ (d.during n).sees (i.idea a) ∧ news a x ∧
    IdeaEvents.input r (d.date n) u a ∧
    IdeaEvents.input r (d.date n) (i.idea u) (i.idea a) ∧
    toward q t m out (i.idea o.subject) (i.idea u) (d.date n) ∧
    ∃ k, route q out (i.idea o.subject) (i.idea u) k ∧
      striving q t m out (i.idea o.subject) (d.date n) (i.idea u) k True

/-- The positive answer uses the same test as the request for
exclusion. Its truth follows from controlling the contributors
to this thought. It is not stipulated by the sign of the report. -/
theorem affirm (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel)
    (initial : TrialsOfPower (atTime d n) r panel)
    (later : TrialsOfPower (atTime d (n+1)) r panel)
    (gain : new (thinking (atTime d n) r panel)
      (thinking (atTime d (n+1)) r panel) (i.idea a))
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (sign : r.exerts (d.date (n+1)) u a → news a x)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date (n+1)) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (edge : Link q (i.idea o.subject) (i.idea u))
    (needed : indispensable q members (i.idea u))
    (monitor : ∃ k, (∀ b, out (i.idea o.subject) k b = some (i.idea u)) ∧
      ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
        (m.test act k ↔ r.exerts w (i.idea u) (i.idea a))) :
    supports d r q t m out news (n+1) x a u := by
  obtain ⟨z,active,eq⟩ := (correspondence h need later _).mp gain.1
  have idz : z = a := by simpa only [i.faithful] using congrArg i.object eq
  subst z
  have added : new (bodily (atTime d n) r panel) (bodily (atTime d (n+1)) r panel) a :=
    ⟨active,fun old => gain.2 ((correspondence h need initial _).mpr ⟨_,old,rfl⟩)⟩
  obtain ⟨_,_,_,_,_,body,thought⟩ := helped h need initial later fixed added
  obtain ⟨_,ev⟩ := later.observed a active
  obtain ⟨req,_,part,use⟩ := body.1
  obtain ⟨row,_,member,acts⟩ := thought.1
  have aware := awareness h op reg (n := n+1) (z := a) ev view dates law within
  have back := reaches law.supply needed _ law.own
  obtain ⟨k,send,read⟩ := monitor
  have via : route q out (i.idea o.subject) (i.idea u) k := ⟨⟨edge,back⟩,send⟩
  obtain ⟨_,_,_,every⟩ := aware
  have exerciseNow := (onRoute h op law.returning via (every _ rfl).1.1).1
  obtain ⟨on,_,b,actual,_,_,emitted⟩ := id exerciseNow
  have yes := (read _ b on actual).mpr (acts _ member)
  exact ⟨ev,d.represented h reg _ _ ev,sign (use _ part),body.1,thought.1,
    ⟨_,k,via,.inl rfl,back,exerciseNow⟩,k,via,(eq_true yes) ▸ emitted⟩

end ResistedBelief

/-- III.26. Read a comparison of two reports in both directions.
The request of III.13 precedes the response. III.23 supplies the
opposed changes and the actual return of the monitored supplier.
Select a crossed test and check the positive effort on that very
occasion. Neither effort is an adopted judgment. -/
theorem p26 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel)
    (loss : Constraint d before r panel n x a u)
    (report : presents d o.subject (signature i) news start e n x)
    (hate : (feeling d before r panel n).hate x ())
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (retain : retainedRules d r panel n)
    {code : X → J → Prop}
    (couple : ∀ cue, Request q t m out keys (i.idea o.subject) (d.date n) cue →
      ∀ k, arch.active n cue k → carries d o.subject code (n+1) k)
    (back : outlet d n a x arch code news)
    (lower : Graded (fun j => presents d o.subject (signature i) news start e j x)
      n (n+1) tests fewer left)
    (higher : Graded (fun j => presents d o.subject (signature i) news start e j x)
      n (n+1) tests more right)
    (notice : ∃ k ∈ tests, ¬ Fits fewer k ∧ Fits more k)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ j, (j = n ∨ j = n+1) → ∀ v, view.atLevel 1 (d.date j) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (input : MonitoredInput (q := q) (o := o) (members := members) (keys := keys)
      (out := out) (t := t) (m := m) (r := r) (u := u) (a := a))
    (early : j < n)
    (trace : RetainedPair (arch := arch) (j := j) (n := n) (u := u) (y := y))
    (opposed : ∀ v, f.holds v y → ¬ f.holds v x) :
    let mind := fun l => thinking (atTime d l) r panel
    r.exerts (d.date (n+1)) u a ∧
    exercised mind (i.idea a) tests right < exercised mind (i.idea a) tests left ∧
    (∃ k ∈ tests, ¬ Fits fewer k ∧ Fits more k ∧ left k = n+1 ∧ right k = n ∧
      (feeling d (atTime d (right k)) r panel (left k)).joy () ∧
      (feeling d (atTime d (left k)) r panel (right k)).sadness ()) ∧
    supports d r q t m out news (n+1) x a u ∧
    Request q t m out keys (i.idea o.subject) (d.date n) u ∧
    Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x := by
  obtain ⟨met,other,cut,keep⟩ := trace
  obtain ⟨edge,needed,monitor⟩ := input
  intro mind
  obtain ⟨z,carrier,_⟩ := loss.1
  obtain ⟨_,ask,_,effort⟩ := requestOfConstraint h op reg carrier.event loss.2 view dates law
    (within _ (.inl rfl)) edge needed monitor early met other cut keep opposed
  obtain ⟨restored,sign,_,off,_,compare,c,yes,no,token,_⟩ :=
    III.p23 h reg need loss report hate now after fixed retain effort couple back tests
  obtain ⟨order,passages⟩ := compare lower higher
  have gain := order.mpr notice
  have change := c.active
  rw [yes,no,token] at change
  obtain ⟨k,test,newAt⟩ := FavouredBelief.select gain
  obtain ⟨under,over⟩ :=
    ((difference (mind := mind) report off change lower higher).2 k test).mp newAt
  have affects := (passages k test).mp ⟨under,over⟩
  have lo := (lower.pair k test).resolve_left fun eq =>
    under ((lower.reads k test).mp (eq.symm ▸ report))
  have hi := (higher.pair k test).resolve_right fun eq =>
    off (eq ▸ (higher.reads k test).mpr over)
  rw [lo,hi] at newAt
  obtain ⟨key,_,send,read⟩ := monitor
  exact ⟨restored,gain,⟨k,test,under,over,lo,hi,affects⟩,
    ResistedBelief.affirm h op reg need now after newAt fixed (fun _ => sign) view dates law
      (within _ (.inr rfl)) edge needed ⟨key,send,read⟩,ask,effort⟩

end Ethica.Proofs.III
