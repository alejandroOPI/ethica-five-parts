import Ethica.Proofs.WeakerDesire
import Ethica.Proofs.TemporalDistance

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.HelpfulImage
open PassionStrength PresentCause ConsciousValue

variable {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {a u v : Nat} {b : Bool}

namespace EasierChecks

theorem wanted (m : c.Means) (first : c.Trial a) (small : c.Trial u) (large : c.Trial v)
    (nested : Circuit.extendsPower d r panel b u v) :
    ∀ x, c.wants m a u b x → c.wants m a v b x := by
  intro x old
  obtain ⟨z,hit,use,rfl⟩ := (c.wantsIff m first small _).mp old
  exact (c.wantsIff m first large _).mpr ⟨z,Circuit.keep nested hit,use,rfl⟩

variable (demand : E → X → Prop) (conflict : X → X → Prop)

/-- A rival episode calls for operations incompatible with every
operation sought in the comparison. This tests what could be
done together, without treating a desire as its execution. -/
def blocks (goal : X → Prop) (e : E) :=
  ∀ x, goal x → ∃ z, demand e z ∧ conflict z x

/-- The very same menu of rival episodes is used on both sides. -/
def easier (weak strong : X → Prop) :=
  (∀ e, blocks demand conflict strong e → blocks demand conflict weak e) ∧
  ∃ e, blocks demand conflict weak e ∧ ¬ blocks demand conflict strong e

variable {weak strong : X → Prop}

theorem includes (sub : ∀ x, weak x → strong x) :
    ∀ e, blocks demand conflict strong e → blocks demand conflict weak e :=
  fun _ larger x hit => larger x (sub x hit)

theorem strictIff (sub : ∀ x, weak x → strong x) :
    easier demand conflict weak strong ↔
      ∃ e, blocks demand conflict weak e ∧
        ∃ x, strong x ∧ ¬ weak x ∧ ∀ z, demand e z → ¬ conflict z x := by
  constructor
  · rintro ⟨_,e,all,no⟩
    refine ⟨e,all,Classical.byContradiction ?_⟩
    intro none
    apply no
    intro x larger
    apply Classical.byContradiction
    intro clear
    exact none ⟨x,larger,fun small => clear (all x small),
      fun z hit bad => clear ⟨z,hit,bad⟩⟩
  rintro ⟨e,all,x,yes,_,free⟩
  refine ⟨includes demand conflict sub,e,all,?_⟩
  intro stop
  obtain ⟨z,hit,against⟩ := stop x yes
  exact free z hit against

/-- A rival desire arises from a conscious gain credited to a thing
pictured as present. The time of its execution is a separate index. -/
structure Pleasure (c : Circuit d r panel) where
  means : c.Means
  base : Nat
  now : Nat
  result : Nat
  before : c.Trial base
  current : c.Trial now
  final : c.Trial result
  good : certain c base now
  present : ∃ t x e, ∃ p : Reports c t x e, p.date true = now
  engaged : ∃ x, c.wants means base now true x

variable (menu : E → Pleasure c)

def asks (e : E) := c.wants (menu e).means (menu e).base (menu e).now true

def opposes (_c : Circuit d r panel) :=
  (CounteringAffect.exercises r o.subject).canDestroy

theorem agreeable (e : E) :
    ∃ x, (SoughtRelief.feeling d (atTime d (menu e).base) r panel (menu e).now).love x () ∧
      ∃ t z, ∃ p : Reports c t x z, p.date true = (menu e).now ∧ appears p true := by
  obtain ⟨t,x,z,p,same⟩ := (menu e).present
  have yes := comparison c (menu e).before (menu e).current |>.mp (menu e).good
  refine ⟨x,⟨?_,?_⟩,t,z,p,same,(PresentCause.contrast p).1⟩
  · change moreWays (mind d r panel (menu e).base) (mind d r panel (menu e).now)
    simpa only [body,mind,moreWays,PowerVariation.thresholds c.ground c.need (menu e).before.power,
      PowerVariation.thresholds c.ground c.need (menu e).current.power] using yes
  rw [← same]
  exact credit p _ true

/-- No blocked operation is jointly exercisable with all the
rival demands. This conclusion says nothing about wanting it. -/
theorem barred (e : E) (stops : blocks (asks menu) (opposes c) weak e)
    (acts : ∀ z, asks menu e z → d.event (menu e).result o.subject z) :
    ∀ x, weak x → ¬ IdeaEvents.input r (d.date (menu e).result) o.subject x := by
  intro x wanted
  obtain ⟨z,yes,against⟩ := stops x wanted
  exact against _ (ImaginedAffection.actual d c.ground c.reg (acts z yes)).input

/-- A realized comparison using IV.15's test of cessation. It
depends on what is still requested after each rival episode. -/
def quenchesMore (m : c.Means) (a u v : Nat) :=
  (∀ e, WeakerDesire.extinguished c m a v (menu e).result →
    WeakerDesire.extinguished c m a u (menu e).result) ∧
  ∃ e, WeakerDesire.extinguished c m a u (menu e).result ∧
    ¬ WeakerDesire.extinguished c m a v (menu e).result

theorem quenchIff (m : c.Means) (first : c.Trial a) (small : c.Trial u) (large : c.Trial v)
    (nested : Circuit.extendsPower d r panel true u v) :
    quenchesMore menu m a u v ↔
      ∃ e, WeakerDesire.extinguished c m a u (menu e).result ∧
        ∃ x, c.wants m a v true x ∧ ¬ c.wants m a u true x ∧
          c.wants m a (menu e).result true x := by
  have sub := wanted m first small large nested
  constructor
  · rintro ⟨_,e,quiet,left⟩
    refine ⟨e,quiet,Classical.byContradiction ?_⟩
    intro none
    exact left fun x yes survives => none ⟨x,yes,fun old => quiet x old survives,survives⟩
  rintro ⟨e,quiet,x,yes,_,survives⟩
  exact ⟨fun _ gone y old => gone y (sub y old),e,quiet,fun stop => stop x yes survives⟩

variable {t k l : Nat} {x z : X}

/-- Read IV.9C at the instant itself. -/
def today (p : TemporalDistance.Pair c t x z)
    (now : p.offset true = 0) (future : 0 < p.offset false) :=
  TemporalDistance.reports p 0 (Nat.zero_le _)
    (by unfold TemporalDistance.distance; omega)
    (by unfold TemporalDistance.distance; omega)

/-- If a rival can distinguish the demands at all, it must spare
an operation belonging to a fresh exercise. -/
theorem difference (m : c.Means) (first : c.Trial a) (small : c.Trial u)
    (large : c.Trial v) (nested : Circuit.extendsPower d r panel true u v) :
    easier demand conflict (c.wants m a u true) (c.wants m a v true) ↔
      ∃ e, blocks demand conflict (c.wants m a u true) e ∧
        ∃ y, force c a v true y ∧ ¬ force c a u true y ∧ c.useful m y ∧
          ∀ w, demand e w → ¬ conflict w (m.move (c.wire y)) := by
  rw [strictIff demand conflict (wanted m first small large nested)]
  constructor
  · rintro ⟨e,all,w,yes,no,free⟩
    obtain ⟨y,change,use,rfl⟩ := (c.wantsIff m first large w).mp yes
    have key := change.1.1
    refine ⟨e,all,y,⟨key,(c.callsIff first large key).mpr change⟩,?_,use,free⟩
    intro old
    exact no ((c.wantsIff m first small _).mpr
      ⟨y,(c.callsIff first small key).mp old.2,use,rfl⟩)
  rintro ⟨e,all,y,gain,_,use,free⟩
  refine ⟨e,all,_,(c.wantsIff m first large _).mpr
    ⟨y,(c.callsIff first large gain.1).mp gain.2,use,rfl⟩,?_,free⟩
  intro old
  obtain ⟨w,hit,stop⟩ := all _ old
  exact free w hit stop

/-- A sufficient physical test for a common defeat. Apply IV.15's
pressure argument to the additional gain. The rival also crowds
every gain already present in the lesser report. -/
theorem bothQuenched (m : c.Means) (e : E) {z : X}
    (first : c.Trial a) (small : c.Trial u) (large : c.Trial v)
    (down : Circuit.extendsPower d r panel false v (menu e).result)
    (rival : asks menu e z) (acts : ∀ y, asks menu e y → d.event (menu e).result o.subject y)
    (contest : ∀ y, force c u v true y ∨ force c a u true y →
      CounteringAffect.crowds r o.subject z y)
    (reserve : ∃ y, body d r panel u y ∧ ¬ body d r panel (menu e).result y)
    (finite : Capacity (body d r panel (menu e).result) k) :
    certain c (menu e).result u ∧
    WeakerDesire.extinguished c m a u (menu e).result ∧
    WeakerDesire.extinguished c m a v (menu e).result := by
  have ev := acts z rival
  obtain ⟨_,below,loss,_⟩ := WeakerDesire.pressure c small large (menu e).final down ev
    (fun y gain => contest y (.inl gain)) reserve finite
  have back : Circuit.extendsPower d r panel false a (menu e).result := by
    intro y live
    apply Classical.byContradiction
    intro new
    have old := below y live
    have gain := (congrFun (readings c first small true) y).mpr ⟨old,new⟩
    have stop := (CounteringAffect.excludes (contest y (.inr gain))).1
    obtain ⟨_,_,on⟩ := live
    exact stop _ (ImaginedAffection.actual d c.ground c.reg ev).input on
  exact ⟨loss,WeakerDesire.quiet c m first (menu e).final back,
    WeakerDesire.quiet c m first (menu e).final back⟩

end EasierChecks

open EasierChecks

/-- IV.16. The future gain is itself a known good. Compare it
with the gain from the same cause pictured as present. The same
pleasant rivals confront both. A strict comparison of their
opportunities needs an actual separating episode. -/
theorem p16 {t k l : Nat} {x z : X} (p : TemporalDistance.Pair c t x z)
    (now : p.offset true = 0) (future : 0 < p.offset false)
    (m : c.Means) (menu : E → Pleasure c) (first : c.Trial a)
    (good : certain c a (p.date false))
    (use : ∀ y, force c a (p.date false) true y → c.useful m y)
    (nested : Circuit.extendsPower d r panel true (p.date false) (p.date true))
    (responsive : tracks (today p now future) a true)
    (weak : Capacity (force c a (p.date false) true) k)
    (strong : Capacity (force c a (p.date true) true) l) :
    certain c a (p.date true) ∧ k < l ∧ (∃ w, c.wants m a (p.date false) true w) ∧
    (∀ e, blocks (asks menu) (opposes c) (c.wants m a (p.date true) true) e →
      blocks (asks menu) (opposes c) (c.wants m a (p.date false) true) e) ∧
    (easier (asks menu) (opposes c) (c.wants m a (p.date false) true)
        (c.wants m a (p.date true) true) ↔
      ∃ e, blocks (asks menu) (opposes c) (c.wants m a (p.date false) true) e ∧
        ∃ y, force c a (p.date true) true y ∧ ¬ force c a (p.date false) true y ∧
          c.useful m y ∧ ∀ w, asks menu e w → ¬ opposes c w (m.move (c.wire y))) := by
  have kept : retained (today p now future) a true := by
    intro y key _ on
    exact iff_of_true ((supplier (p.trial true) key).mpr
      (nested y ((supplier (p.trial false) key).mp (on.mpr rfl)))) rfl
  have stronger := (IV.p9 c (today p now future) first kept weak strong).2.2.2.2.mpr responsive
  have positive := (comparison c first (p.trial false)).mp good
  obtain ⟨z,live,old⟩ := SupportForImages.witness positive
  have gain := (congrFun (readings c first (p.trial false) true) z).mpr ⟨live,old⟩
  refine ⟨(comparison c first (p.trial true)).mpr ?_,stronger,
    ⟨_,(c.wantsIff m first (p.trial false) _).mpr ⟨z,⟨live,old⟩,use z gain,rfl⟩⟩,
    includes _ _ (wanted m first (p.trial false) (p.trial true) nested),
    difference _ _ m first (p.trial false) (p.trial true) nested⟩
  obtain ⟨j,⟨family,hits,distinct⟩,no⟩ := (comparison c first (p.trial false)).mp good
  exact ⟨j,⟨family,fun y => nested _ (hits y),distinct⟩,no⟩

end Ethica.Proofs.IV
