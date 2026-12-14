import Ethica.Proofs.PassionStrength
import Ethica.Proofs.Comparative

namespace Ethica.Proofs.IV

open I II III PartIII III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.RecalledAffect III.KindsOfAffect III.HinderingImage PassionStrength

variable {X A W O C : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {a s t n : Nat} {b : Bool} {z e : X}

namespace CounteringAffect

/-- All the original calls have ceased relative to their starting
point. Other calls on the panel can arise at the same time. -/
def checked (a s t : Nat) (b : Bool) :=
  ∀ e, force c a s b e → ¬ force c a t b e

/-- A call disappears just when the same exercise has shifted
the other way. Its replacement is a conscious answer of the
opposite sign on that very wire. -/
theorem contrary (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (yes : force c a s b e) :
    (¬ force c a t b e ↔ force c s t (!b) e) ∧ ¬ force c s t b e := by
  rw [readings c first mid] at yes
  rw [readings c first last,readings c mid last,readings c mid last]
  cases b <;> simp [RecalledAffect.shift,PowerVariation.new,yes.1,yes.2]

/-- The strict comparison needs one exercise which was stable
on the first transition and changes on the second. This holds
even when there are gains and losses on the same panel. -/
theorem strictIff (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (old : Capacity (force c a s b) n) (ends : checked c a s t b) :
    moreWays (force c a s b) (force c s t (!b)) ↔
      ∃ e, force c a t (!b) e ∧ force c s t (!b) e := by
  have includeOld (e) (hit : force c a s b e) :=
    (contrary c first mid last hit).1.mp (ends e hit)
  have fresh (e) (hit : force c s t (!b) e) :
      (¬ force c a s b e) ↔ force c a t (!b) e := by
    rw [readings c mid last] at hit
    rw [readings c first mid,readings c first last]
    cases b <;> simp [RecalledAffect.shift,PowerVariation.new,hit.1,hit.2]
  constructor
  · intro more
    obtain ⟨e,yes,no⟩ := SupportForImages.witness more
    exact ⟨e,(fresh e yes).mp no,yes⟩
  rintro ⟨e,extra,yes⟩
  exact ⟨n+1,adjoinMovement old.1 includeOld yes ((fresh e yes).mpr extra),
    fun fit => Nat.not_succ_le_self _ (old.2 _ fit)⟩

/-- Equality of the whole opposing and original families, with
no finiteness condition, just when no additional call was made. -/
theorem exactReturn (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (ends : checked c a s t b) :
    force c a s b = force c s t (!b) ↔
      ¬ ∃ e, force c a t (!b) e ∧ force c s t (!b) e := by
  constructor
  · rintro eq ⟨e,extra,yes⟩
    rw [← eq] at yes
    rw [readings c first mid] at yes
    rw [readings c first last] at extra
    cases b
    · exact extra.2 yes.1
    exact yes.2 extra.1
  intro none
  funext e
  apply propext
  refine ⟨fun yes => (contrary c first mid last yes).1.mp (ends e yes),?_⟩
  intro yes
  have no : ¬ force c a t (!b) e := fun bad => none ⟨e,bad,yes⟩
  rw [readings c first last] at no
  rw [readings c mid last] at yes
  rw [readings c first mid]
  cases b <;> simp [RecalledAffect.shift,PowerVariation.new,yes.1,yes.2] at no ⊢ <;> exact no

/-- III.5 on an exercise reading. A common whole must have a
realization and require its parts at every realization. Exclusion
concerns exercising the bodily rules, not absolute nonexistence. -/
def exercises (r : CausalAccount f) (body : X) : World X where
  internalTo y u := (∃ w, IdeaEvents.input r w body u) ∧
    ∀ w, IdeaEvents.input r w body u → IdeaEvents.input r w body y
  canDestroy y u := ∀ w, IdeaEvents.input r w body y → ¬ IdeaEvents.input r w body u
  expressesPower y := ∃ w, IdeaEvents.input r w body y
  resists u y := ∀ w, IdeaEvents.input r w body y → ¬ IdeaEvents.input r w body u

theorem opposed (r : CausalAccount f) (body : X) : E3P5 (exercises r body) := by
  apply e3p5_of_lifting
  · rintro y u cut ⟨⟨w,on⟩,part⟩
    exact cut w (part w on) on
  exact fun _ _ _ part cut w on live => cut w on (part.2 w live)

/-- Test an incoming load against an input in each alternative
rule for the old exercise. The bound is on joint use alone. -/
def crowds (r : CausalAccount f) (body z e : X) :=
  ∃ budget : Resource r body e, ∀ req, r.rule e req →
    ∃ y, req y ∧ ∀ w, budget.limit w < budget.load z + budget.cost y

theorem excludes {body : X} (pressure : crowds r body z e) :
    (exercises r body).canDestroy z e ∧ ¬ Compatible (exercises r body) z e := by
  obtain ⟨budget,tight⟩ := pressure
  have block : (exercises r body).canDestroy z e := by
    rintro w ⟨_,_,own,active⟩ ⟨req,rule,_,work⟩
    obtain ⟨y,key,over⟩ := tight req rule
    exact Nat.not_le_of_lt (over w) (budget.joint w z y (active _ own) (work _ key))
  exact ⟨block,opposed r body _ _ block⟩

/-- No test of the size or sign of the new affect enters the
resource comparison. The registered affection is itself perceived
by II.12. The contested exercise and its idea are displaced. -/
theorem displacement (mid : c.Trial s) (last : c.Trial t) (event : d.event t o.subject z)
    (on : body d r panel s e) (pressure : crowds r o.subject z e) :
    ¬ d.event s o.subject z ∧ (d.during t).sees (i.idea z) ∧
      ¬ Compatible (CounteringAffect.exercises r o.subject) z e ∧
      force c s t false e ∧ thoughts d r panel s t false e := by
  obtain ⟨cut,conflict⟩ := excludes pressure
  have old : IdeaEvents.input r (d.date s) o.subject e := by
    obtain ⟨_,_,yes⟩ := on
    exact yes
  have blocked : ¬ body d r panel t e := by
    rintro ⟨_,_,hit⟩
    exact cut _ ((c.reg.laws t).active _ _ o.includes event) hit
  have answer : force c s t false e := (congrFun (readings c mid last false) e).mpr ⟨on,blocked⟩
  exact ⟨fun earlier => cut _ ((c.reg.laws s).active _ _ o.includes earlier) old,
    d.represented c.ground c.reg _ _ event,conflict,answer,
    (congrFun (thinkingChange c mid last false) e).mp answer⟩

end CounteringAffect

open CounteringAffect

/-- IV.7 and its corollary for a gain displaced by another
bodily affection. The same load must crowd one exercise already
present before the gain to obtain strict force by this route.
The general criterion for either sign is strictIff. -/
theorem counteringAffect (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (felt : ∃ e, force c a s true e) (old : Capacity (force c a s true) n)
    (event : d.event t o.subject z) (finite : ¬ Substance f z)
    (physical : c.p.express z i.extension)
    (concepts : Concepts f c.p.express C) (pass : Passage concepts)
    (roles : ExplanationBy concepts)
    (compete : ∀ e, force c a s true e → crowds r o.subject z e)
    (reserve : ∃ e, body d r panel a e ∧ body d r panel s e ∧ crowds r o.subject z e) :
    (∀ role, roles.via role z ↔ role = .inl i.extension) ∧
    ¬ d.event s o.subject z ∧ (d.during t).sees (i.idea z) ∧ checked c a s t true ∧
    (∀ e, force c a s true e → ¬ Compatible (CounteringAffect.exercises r o.subject) z e ∧
      c.calls s t false e ∧ thoughts d r panel s t false e) ∧
    moreWays (force c a s true) (force c s t false) ∧
    moreWays (thoughts d r panel a s true) (thoughts d r panel s t false) := by
  obtain ⟨_,_,all⟩ := II.fromRoles c.ground c.p.articulate c.p.efficacy concepts pass roles
  have respond (e) (yes : force c a s true e) :=
    displacement c mid last event
      (((congrFun (readings c first mid true) e).mp yes).1) (compete e yes)
  obtain ⟨e,yes⟩ := felt
  have stop : checked c a s t true :=
    fun u hit => (contrary c first mid last hit).1.mpr (respond u hit).2.2.2.1
  obtain ⟨u,before,now,cost⟩ := reserve
  have extra := (displacement c mid last event now cost).2.2.2.1
  have missing := ((congrFun (readings c mid last false) u).mp extra).2
  have more := (strictIff c first mid last old stop).mpr
    ⟨u,(congrFun (readings c first last false) u).mpr ⟨before,missing⟩,extra⟩
  refine ⟨(all z _ finite physical).2,(respond e yes).1,(respond e yes).2.1,stop,?_,more,?_⟩
  · intro x hit
    obtain ⟨_,_,no,call,idea⟩ := respond x hit
    exact ⟨no,call.2,idea⟩
  rwa [← thinkingChange c first mid,← thinkingChange c mid last]

end Ethica.Proofs.IV
