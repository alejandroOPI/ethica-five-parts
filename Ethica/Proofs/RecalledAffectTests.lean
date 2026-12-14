import Ethica.Proofs.RecalledAffect
import Ethica.Proofs.HelpfulImageTests
import Ethica.Proofs.PowerVariationTests

namespace Ethica.Proofs.III.RecalledAffectTests

open I II PartII Coactivation Imagery BodilyDispositions PowerVariation HelpfulImage
open RecalledAffect HelpfulImageTests

/-- On the encounter date, 2 affects body 1 through 3, and 3
in turn affects it through 6. The two tests of power ask about
5 and 6 separately, each relative to the fatigued body. -/
def a : Topic Nat := ⟨3,5,true⟩
def b : Topic Nat := ⟨2,6,true⟩

def single (u : Nat) := fun v => v = u

def met (t x : Nat) := t = 1 ∧ (x = 3 ∨ x = 2)
def archive := imprint met 2

/-- On the later probes 5 carries the cue for 3 and 4 the
companion mark for 2. Neither original object is then present.
Mark 2 belongs to the intervening pattern, whether or not that
pattern activates 6. -/
def ink (x z k : Nat) :=
  x = k ∧ ((x = 3 ∧ (z = 5 ∨ z = 6)) ∨ (x = 2 ∧ (z = 3 ∨ z = 4)))

theorem see3 : contact d.event account d.date 1 1 3 6 := by
  refine ⟨⟨rfl,.inr (.inr (.inr (.inr rfl))),rfl,.inl rfl⟩,
    by decide,_,Rule.old,.inl rfl,.inr rfl,?_⟩
  rintro _ (rfl|rfl)
  · exact ⟨rfl,.inl rfl⟩
  · exact ⟨rfl,.inr (.inl rfl)⟩

theorem mem (n : Nat) (past : 1 < n) : Memory d account archive ink 1 n := by
  refine ⟨past,?_,?_,fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id⟩
  · rintro x ⟨_,rfl|rfl⟩
    · exact ⟨6,see3⟩
    · exact ⟨3,hit⟩
  · intro x old e contact k
    obtain ⟨ev,_,req,law,_,source,_⟩ := contact
    have left : edge x e := account.produces e req law x source
    change ink x e k ↔ x = k
    change met 1 x at old
    rcases old.2 with rfl|rfl
    · have eq : e = 6 := by unfold edge at left; omega
      simp [ink,eq]
    · have eq : e = 3 ∨ e = 4 := by unfold edge at left; omega
      exact ⟨And.left,fun same => ⟨same,.inr ⟨rfl,eq⟩⟩⟩

theorem clear (n x) : ¬ veto d 1 excludes n x := by
  rintro ⟨_,_,bad⟩
  exact bad

theorem cue (n : Nat) (atProbe : n = 1 ∨ n = 2 ∨ n = 3) :
    Image d account ink excludes 1 n 3 := by
  refine ⟨6,see3,(II.p17 d ground reg see3 (.inr rfl)
    ⟨3,rfl,.inl ⟨rfl,.inr rfl⟩⟩ (by omega) (clear n 3)).mpr ?_⟩
  rintro k ⟨eq,_⟩
  refine ⟨5,⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,?_⟩,eq,.inl ⟨rfl,.inl rfl⟩⟩
  rcases atProbe with rfl|rfl|rfl <;> decide

theorem initial : Image d account ink excludes 1 1 2 := by
  refine ⟨3,hit,(II.p17 d ground reg hit (.inr rfl)
    ⟨2,rfl,.inr ⟨rfl,.inl rfl⟩⟩ (Nat.le_refl 1) (clear 1 2)).mpr ?_⟩
  exact fun _ mark => ⟨3,hit.1,mark⟩

theorem link (n x : Nat) (atProbe : n = 2 ∨ n = 3) :
    coupled d 1 archive ink n x := by
  intro _ y k key active
  have eq : y = k := key
  obtain ⟨_,_,persist⟩ := active
  obtain ⟨_,⟨u,⟨_,old⟩,label⟩,_⟩ := (archive.retainedIff _ _ _).mp persist
  have which : y = 3 ∨ y = 2 := (eq.trans (show u = k from label).symm).symm ▸ old
  rcases which with rfl|rfl
  · refine ⟨5,⟨rfl,.inr (.inr (.inr (.inl rfl))),rfl,?_⟩,eq,.inl ⟨rfl,.inl rfl⟩⟩
    rcases atProbe with rfl|rfl <;> decide
  · refine ⟨4,⟨rfl,.inr (.inl rfl),?_⟩,eq,.inr ⟨rfl,.inr rfl⟩⟩
    rcases atProbe with rfl|rfl <;> simp [live,stage,pattern]

theorem remembered (n) (atProbe : n = 2 ∨ n = 3) :
    Image d account ink excludes 1 n 2 :=
  companion d ground reg (mem n (by omega)) (cue := 3) ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩
    (link _ _ atProbe) (clear _ _) (cue _ (.inr atProbe))

theorem required {x} (part : panel x) : requiresBody account o.subject (single x) :=
  fun _ eq => need _ ((show _ = x from eq).symm ▸ part)

theorem trials (n) {x} (part : panel x) : TrialsOfPower (day n) account (single x) := by
  refine ⟨(power n).reg,?_,?_⟩
  · rintro _ ⟨(rfl : _ = x),act⟩
    exact (power n).observed _ ⟨part,act⟩
  · rintro s _ (rfl : _ = x)
    exact (power n).remove s _ part

theorem felt {n : Nat} {u : Topic Nat} (up : u.helps = true) (part : panel u.effect)
    (showing : Image d account ink excludes 1 n u.source)
    (works : live (true,stage n) u.effect) :
    Felt d (day 4) account (single u.effect) ink excludes 1 n u := by
  have here : bodily (day n) account (single u.effect) u.effect :=
    ⟨rfl,(),member (required part) rfl works⟩
  have none (y) : ¬ bodily (day 4) account (single u.effect) y := by
    rintro ⟨eq,_,act⟩
    have present : live (true,stage 4) y := occurs act
    have test : panel y := (show y = u.effect from eq).symm ▸ part
    rcases test with rfl|rfl <;> simp [live,stage] at present
  unfold Felt shift
  simp only [up,ite_true]
  refine ⟨showing,⟨here,none _⟩,
    (correspondence ground (required part) (trials n part) _).mpr ⟨_,here,rfl⟩,?_⟩
  intro seen
  obtain ⟨y,yes,_⟩ := (correspondence ground (required part) (trials 4 part) _).mp seen
  exact none y yes

theorem paired :
    Felt d (day 4) account (single 5) ink excludes 1 1 a ∧
    Felt d (day 4) account (single 6) ink excludes 1 1 b :=
  ⟨felt (u := a) rfl (.inl rfl) (cue _ (.inl rfl)) ⟨rfl,by decide⟩,
   felt (u := b) rfl (.inr rfl) initial ⟨rfl,.inl rfl⟩⟩

private theorem off (n u x : Nat) (part : panel u) :
    control (day n) (day 4) account (single u) x := by
  intro _ y eq present
  change live (true,stage 4) y at present
  have check : panel y := (show y = u from eq).symm ▸ part
  rcases check with rfl|rfl <;> simp [live,stage] at present

theorem rightControl (n) (probe : n = 2 ∨ n = 3) :
    Comparison d (day 4) account (single 6) n := by
  refine ⟨4,?_,off _ _ _ (.inr rfl)⟩
  rintro _ _ (rfl : _ = 6) _
  refine ⟨(),?_,?_⟩
  all_goals
    intro z ne
    rcases probe with rfl|rfl <;>
      simp [ideas,atTime,day,d,stage,account,acts] at ne ⊢ <;> grind [live]

theorem leftControl (n) :
    Comparison d (day 4) account (single 5) n := by
  refine ⟨1,?_,off _ _ _ (.inl rfl)⟩
  rintro _ _ (rfl : _ = 5) _
  refine ⟨(),?_,?_⟩
  all_goals
    intro z ne
    simp [ideas,atTime,day,d,account,acts,ne] at ne ⊢ <;> grind

theorem actB : Route d account ink archive 1 2 b := by
  refine ⟨2,rfl,?_⟩
  rw [ite_eq_left (show b.helps = true from rfl)]
  refine ⟨3,hit,useAgain.partners _ (.inr rfl),?_⟩
  intro z ev mark
  have which : z = 3 ∨ z = 4 := (mark.2.resolve_left (by simp [b])).2
  rcases which with rfl|rfl
  · have no : live (true,stage 2) 3 := ev.2.2
    cases no
  exact ⟨fun _ eq => replaceable _ (.inr eq),
    fun _ => ⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩⟩

/-- Effect 5 is sustained by the body itself. Restoration here
need not be a new contribution from the represented object. -/
theorem actA : Route d account ink archive 1 2 a := by
  refine ⟨3,rfl,?_⟩
  rw [ite_eq_left (show a.helps = true from rfl)]
  refine ⟨6,see3,?_,?_⟩
  · intro z _ yes
    change acts (true,.encounter) z 5 at yes
    change acts (true,.recall) z 5
    have eq : z = 1 := yes.2.1
    subst z
    exact ⟨rfl,rfl,by decide⟩
  · intro z _ _
    constructor
    · rintro _ (rfl : _ = a.effect) req law uses
      change Rule 5 req at law
      cases law <;> simp at *
    · intro yes
      have no : (6 : Nat) = 1 := yes.2.1
      cases no

theorem trigger (n) (probe : n = 2 ∨ n = 3) :
    Felt d (day 4) account (single 5) ink excludes 1 n a :=
  felt (u := a) rfl (.inl rfl) (cue n (.inr probe)) ⟨rfl,by rcases probe with rfl|rfl <;> decide⟩

theorem responseA : Responsive d (day 4) account (single 5) archive ink excludes 1 2 a :=
  ⟨clear _ _,required (.inl rfl),trials _ (.inl rfl),trials _ (.inl rfl),actA,leftControl _⟩

theorem responseB : Responsive d (day 4) account (single 6) archive ink excludes 1 2 b :=
  ⟨clear _ _,required (.inr rfl),trials _ (.inr rfl),trials _ (.inr rfl),actB,
    rightControl _ (.inl rfl)⟩

/-- Both directions can fire at the later date. The co-present
objects are absent. The interventions test the body's own response
in one case and the current carrier's contribution in the other. -/
theorem together :
    ¬ frame.holds (d.date 2) 2 ∧ ¬ frame.holds (d.date 2) 3 ∧
    (Felt d (day 4) account (single 5) ink excludes 1 2 a ∧ Source d (day 4) account 2 a) ∧
    (Felt d (day 4) account (single 6) ink excludes 1 2 b ∧ Source d (day 4) account 2 b) := by
  have both := p14 d ground reg (mem _ (by decide : 1 < 2))
    (fun _ which _ _ => ⟨rfl,which⟩) paired
    (link _ _ (.inl rfl)) (link _ _ (.inl rfl)) responseA responseB
  have other := both.1 (trigger 2 (.inl rfl))
  exact ⟨specific.1,specific.2.1,both.2 other.1,other⟩

/-- Hold fixed the original pair, the archive, the returned mark,
the cue affect and the III.11 comparisons. On the idle replay
no rule can produce 6. Both objects are still imagined, but the
second affect fails to return. -/
theorem idle :
    Memory d account archive ink 1 3 ∧
    coupled d 1 archive ink 3 3 ∧
    Felt d (day 4) account (single 5) ink excludes 1 3 a ∧
    Image d account ink excludes 1 3 2 ∧
    Comparison d (day 4) account (single 6) 3 ∧
    ¬ Felt d (day 4) account (single 6) ink excludes 1 3 b ∧
    ¬ Route d account ink archive 1 3 b := by
  have store := mem 3 (by decide)
  have pair := link 3 3 (.inr rfl)
  have first := trigger 3 (.inr rfl)
  have second := remembered 3 (.inr rfl)
  have same := rightControl 3 (.inr rfl)
  have test := required (x := 6) (.inr rfl)
  have base := trials 4 (x := 6) (.inr rfl)
  have now := trials 3 (x := 6) (.inr rfl)
  have missing : ¬ Felt d (day 4) account (single 6) ink excludes 1 3 b := by
    intro feel
    obtain ⟨req,rule,active⟩ :=
      ((returnIff d ground test base now paired.2 second).mp feel).mp rfl
    have yes : live (true,.idle) 6 := account.sufficient _ req rule _ active
    simp [live] at yes
  exact ⟨store,pair,first,second,same,missing,fun route => missing
    (fromImage d (cue := 3) (a := b) ground reg store ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩ pair
      (clear 3 2) test base now route same paired.2 first.1).1⟩

end Ethica.Proofs.III.RecalledAffectTests

namespace Ethica.Proofs.III.RecalledAffectTests.Loss

open I II Coactivation Imagery BodilyDispositions PowerVariation HelpfulImage
open RecalledAffect PowerVariationTests
open II.IdeaEventTests (Trial on)

/-- Retain the exercises on 2 and 10 from III.11. A second
external contributor 4 joins 8 in producing 9. At the middle
trial the body can produce 2; in the original and the final trial
its remaining resources do not permit the input from 3. -/
def f : Frame Nat Nat Trial :=
  { frame with cause := fun z e => frame.cause z e ∨ (z = 4 ∧ e = 9)
               needs := fun e z => frame.needs e z ∨ (z = 4 ∧ e = 9) }

def i : Ideas f where
  thought := ideas.thought
  extension := ideas.extension
  distinct := ideas.distinct
  idea := ideas.idea
  object := ideas.object
  faithful := ideas.faithful
  aspect := ideas.aspect
  thinking := ideas.thinking

abbrev original := account .both

def r : CausalAccount f where
  rule e req := original.rule e req ∨ (e = 9 ∧ req = fun z => z = 1 ∨ z = 4 ∨ z = 8)
  exerts w z e := original.exerts w z e ∨ (e = 9 ∧ z = 4)
  produces := by
    rintro e req (law|⟨rfl,rfl⟩) z yes
    · exact .inl (original.produces _ _ law _ yes)
    rcases yes with rfl|rfl|rfl
    · exact .inl (original.produces _ _ rfl _ (.inr (.inl ⟨rfl,.inl rfl⟩)))
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl (original.produces _ _ rfl _ (.inr (.inl ⟨rfl,.inr rfl⟩)))
  external := by
    rintro e req (law|⟨rfl,rfl⟩) z yes
    · exact original.external _ _ law _ yes
    omega
  present := by
    rintro w z e (hit|⟨_,rfl⟩)
    · exact original.present _ _ _ hit
    exact .inl rfl
  covers := by
    intro w e yes
    obtain ⟨req,law,active⟩ := original.covers _ _ yes
    exact ⟨req,.inl law,fun z mem => .inl (active z mem)⟩
  sufficient := by
    rintro e req (law|⟨rfl,rfl⟩) w use
    · by_cases nine : e = 9
      · subst e
        have here := use 1 (need .both _ (.inr rfl) _ law)
        simpa [f,frame,IdeaEventTests.frame,on] using original.present _ 1 9 (here.resolve_right fun eq => (by decide : 1 ≠ 4) eq.2)
      exact original.sufficient e req law _ (fun z yes =>
        (use z yes).resolve_right (fun eq => nine eq.1))
    simpa [f,frame,IdeaEventTests.frame,on] using original.present _ 1 9 ((use 1 (.inl rfl)).resolve_right
      fun eq => (by decide : 1 ≠ 4) eq.2)

theorem rootOnly {x} (sub : Substance f x) : x = 0 := (sub.2 0 (.inl (.inl rfl))).symm

theorem h : Ground f := by
  have zero : Substance f 0 := by
    refine ⟨Or.inl rfl,?_⟩
    intro y yes
    simpa [f,frame,edge,premise] using yes
  refine ⟨?_,fun _ _ h => h,⟨(true,true),0,Or.inl rfl,fun _ mode => (mode.2.1
    (rootOnly mode.1).symm).elim⟩,⟨r.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (rootOnly sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl (.inl rfl)⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [rootOnly sx,rootOnly sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [rootOnly sx,rootOnly sy]
    exact fun _ => Iff.rfl

def observer : Observer i Trial where
  act := subject.act
  before := subject.before
  asymmetric := subject.asymmetric
  thinking := subject.thinking
  now := subject.now
  actual := subject.actual
  fidelity := subject.fidelity
  subject := 1
  a3 := subject.a3
  focus := subject.focus
  absent := subject.absent
  object := subject.object
  includes := subject.includes
  view := subject.view

def d : Trials observer Nat where
  date n := (true,decide (n = 1))
  actual n := (day (decide (n = 1))).actual ()
  fidelity n := (day (decide (n = 1))).fidelity ()
  event n := (day (decide (n = 1))).event ()

theorem registered (n) : Registration (d.during n) r (d.event n) := by
  refine ⟨fun _ e _ _ => PowerVariationTests.dated e,?_,?_⟩
  · intro x e mem ev
    obtain ⟨req,rule,part,use⟩ := (law (decide (n = 1)) .both).active _ _ mem ev
    exact ⟨req,.inl rule,part,fun z yes => .inl (use z yes)⟩
  · intro x e _ _ z active v same
    have eq : d.date n = v := same
    exact eq ▸ active

theorem contact9 (x : Nat) (obj : x = 4 ∨ x = 8) :
    contact d.event r d.date 0 1 x 9 := by
  refine ⟨⟨rfl,.inr rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,by omega,_,
    .inr ⟨rfl,rfl⟩,.inl rfl,.inr obj,?_⟩
  rintro z (rfl|rfl|rfl)
  · exact .inl ⟨.inr (.inl ⟨rfl,.inl rfl⟩),.inr (.inl ⟨rfl,rfl⟩)⟩
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl ⟨.inr (.inl ⟨rfl,.inr rfl⟩),.inl rfl⟩

theorem ev9 (n) : d.event n 1 9 := ⟨rfl,.inr rfl,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem reg : d.Registered r 1 :=
  ⟨registered,⟨0,9,ev9 0,II.p12 _ h (registered 0) _ rfl _ (ev9 0)⟩,
    fun no => (no rfl).elim⟩

theorem requires : requiresBody r observer.subject (single 2) := by
  rintro _ (rfl : _ = 2) req (rule|⟨bad,_⟩)
  · exact PowerVariationTests.need .both 2 (.inl rfl) req rule
  cases bad

theorem ready (n) : TrialsOfPower (atTime d n) r (single 2) := by
  refine ⟨⟨fun _ => registered n,⟨(),9,ev9 n,II.p12 _ h (registered n) _ rfl _ (ev9 n)⟩,
    fun no => (no rfl).elim⟩,?_,?_⟩
  · rintro _ ⟨(rfl : _ = 2),s,act⟩
    exact ⟨s,rfl,.inl rfl,occurs act⟩
  rintro s _ (rfl : _ = 2) hit
  obtain ⟨v,off,others⟩ := (power (decide (n = 1)) .both rfl).remove () 2 (.inl rfl) hit
  refine ⟨v,off,?_⟩
  rintro z ne (act|⟨bad,_⟩)
  · exact .inl (others z ne act)
  cases (show 10 = 9 from bad)

theorem compare (n m) : control (atTime d n) (atTime d m) r (single 2) 3 := by
  rintro _ _ (rfl : _ = 2) here
  obtain ⟨_,first,second⟩ := controlled (decide (n = 1)) (decide (m = 1)) () 2 (.inl rfl) here
  refine ⟨(),?_,?_⟩
  · rintro z ne (act|⟨bad,_⟩)
    · exact .inl (first z ne act)
    cases bad
  rintro z ne (act|⟨bad,_⟩)
  · exact .inl (second z ne act)
  cases (show 10 = 9 from bad)

def meeting (t x : Nat) := t = 0 ∧ (x = 4 ∨ x = 8)
def store := imprint meeting 2
def color (x e k : Nat) := x = k ∧ e = 9
def quiet (_ _ : Nat) := False

theorem memory : Memory d r store color 0 2 := by
  refine ⟨by decide,fun _ met => ⟨9,contact9 _ met.2⟩,?_,
    fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id⟩
  intro x _ e hit k
  refine ⟨And.left,fun eq => ⟨eq,?_⟩⟩
  rcases hit.1.2.1 with rfl|rfl
  · have impossible : on (true,false) 2 := hit.1.2.2
    simp [on] at impossible
  rfl

theorem present (x) (hx : x = 4 ∨ x = 8) (n) : Image d r color quiet 0 n x := by
  refine ⟨9,contact9 _ hx,(II.p17 d h reg (contact9 _ hx) (.inr rfl)
    ⟨x,rfl,rfl⟩ (Nat.zero_le _) (show ¬ veto d 1 quiet n x by
      rintro ⟨_,_,no⟩; exact no)).mpr ?_⟩
  exact fun _ yes => ⟨9,ev9 n,yes⟩

def topic : Topic Nat := ⟨8,2,false⟩

theorem old : Felt d (atTime d 1) r (single 2) color quiet 0 0 topic := by
  have good : bodily (atTime d 1) r (single 2) 2 :=
    ⟨rfl,(),member requires rfl (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))⟩
  have no (y) : ¬ bodily (atTime d 0) r (single 2) y := by
    rintro ⟨(rfl : _ = 2),_,act⟩
    have impossible : on (true,false) 2 := occurs act
    simp [on] at impossible
  refine ⟨present 8 (.inr rfl) 0,⟨good,no _⟩,
    (correspondence h requires (ready 1) _).mpr ⟨_,good,rfl⟩,?_⟩
  intro seen
  obtain ⟨y,yes,_⟩ := (correspondence h requires (ready 0) _).mp seen
  exact no y yes

def cost : HinderingImage.Resource r observer.subject 2 where
  limit w := if w.2 then 2 else 1
  load z := if z = 9 then 1 else 0
  cost u := if u = 3 then 1 else 0
  joint := by
    intro w z u _ hit
    by_cases eq : u = 3
    · subst u
      have here : on w 3 := r.present _ _ _ hit
      have yes : w.2 = true := by simpa [on] using here
      by_cases nine : z = 9 <;> simp [yes,nine]
    by_cases nine : z = 9 <;> cases w.2 <;> simp [eq,nine]

theorem route : Route d r color store 0 2 topic := by
  refine ⟨8,rfl,?_⟩
  rw [ite_eq_right (by decide : ¬ topic.helps = true)]
  refine ⟨cost,?_⟩
  rintro z _ ⟨_,rfl⟩ req (law|⟨bad,_⟩)
  · change req = row .both 2 at law
    subst req
    exact ⟨3,.inl ⟨rfl,.inr rfl⟩,by decide⟩
  cases (show 2 = 9 from bad)

/-- Day 1 permits both the carrier of the image and the input from 3.
On day 2 the same mark reappears with too little budget for that input.
The loss of 2 and of its thought 10 recurs at the cue. -/
theorem negative :
    Felt d (atTime d 1) r (single 2) color quiet 0 2 topic ∧
    Source d (atTime d 1) r 2 topic :=
  fromImage d (cue := 4) (a := topic) h reg memory ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩
    (fun _ _ _ code _ => ⟨9,ev9 2,code,rfl⟩)
    (by rintro ⟨_,_,bad⟩; exact bad) requires (ready 1) (ready 2) route
    ⟨3,compare 1 2,compare 2 1⟩ old (present 4 (.inl rfl) 2)

end Ethica.Proofs.III.RecalledAffectTests.Loss
