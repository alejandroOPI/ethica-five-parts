import Ethica.Proofs.TruthAndForce

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.HelpfulImage III.ActiveJoy
open PassionStrength CounteringAffect ConsciousValue

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) (m : c.Means) {a s t k n l : Nat} {x z : X}

namespace WeakerDesire

/-- The operation which maintains a gain could restore it on
an exact reversal. This tests identity of the means alone. -/
theorem reverse (first : c.Trial a) (mid : c.Trial s) :
    c.wants m a s true = c.wants m s a false := by
  funext u
  apply propext
  rw [c.wantsIff m first mid,c.wantsIff m mid first]
  rfl

/-- The initial request for maintenance has ceased, relative to
its original baseline. Repair can recruit the very same control. -/
def extinguished (a s t : Nat) :=
  ∀ u, c.wants m a s true u → ¬ c.wants m a t true u

theorem quiet (first : c.Trial a) (last : c.Trial t)
    (below : Circuit.extendsPower d r panel false a t) :
    extinguished c m a s t := by
  intro u _ yes
  obtain ⟨e,change,_⟩ := (c.wantsIff m first last u).mp yes
  exact change.2 (below e change.1)

/-- IV.7. A new load competes with every gained exercise under
pressure to restore an earlier exercise. Without compensating
additions the final state lies strictly below the original one. -/
theorem pressure (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (down : Circuit.extendsPower d r panel false s t)
    (event : d.event t o.subject z)
    (contest : ∀ e, force c a s true e → crowds r o.subject z e)
    (reserve : ∃ e, body d r panel a e ∧ ¬ body d r panel t e)
    (finite : Capacity (body d r panel t) k) :
    checked c a s t true ∧ Circuit.extendsPower d r panel false a t ∧
    certain c t a ∧ Circuit.stronger d r panel false a t := by
  have ends : checked c a s t true := by
    intro e gain
    have on := ((congrFun (readings c first mid true) e).mp gain).1
    exact (contrary c first mid last gain).1.mpr
      (displacement c mid last event on (contest e gain)).2.2.2.1
  have below : Circuit.extendsPower d r panel false a t := by
    intro e final
    apply Classical.byContradiction
    intro no
    exact ends e ((congrFun (readings c first mid true) e).mpr ⟨down _ final,no⟩)
      ((congrFun (readings c first last true) e).mpr ⟨final,no⟩)
  obtain ⟨e,old,no⟩ := reserve
  have lower : force c a t false e :=
    (congrFun (readings c first last false) e).mpr ⟨old,no⟩
  have certainNow := TruthAndForce.contraryValue c (b := true) first last below finite lower
  refine ⟨ends,below,certainNow,?_⟩
  have more := (comparison c last first).mp certainNow
  change moreWays (mind d r panel t) (mind d r panel a)
  simpa only [mind,body,moreWays,thresholds c.ground c.need last.power,
    thresholds c.ground c.need first.power] using more

/-- Controls are images of exercised wires. Whatever the external
cause, a finite panel puts an upper bound on this measure. -/
theorem bound {b : Bool} (cap : Capacity panel n)
    (fits : Fits (c.wants m a s b) k) : k ≤ n := by
  obtain ⟨us,yes,diff⟩ := fits
  have existsInput (j) : ∃ e, panel e ∧ m.move (c.wire e) = us j := by
    obtain ⟨e,on,eq,_⟩ := yes j
    exact ⟨e,on,eq⟩
  let pick j := Classical.choose (existsInput j)
  have ok (j) : panel (pick j) ∧ m.move (c.wire (pick j)) = us j :=
    Classical.choose_spec (existsInput j)
  refine cap.2 _ ⟨pick,fun j => (ok j).1,?_⟩
  intro j h same
  exact diff ((ok j).2.symm.trans ((congrArg (fun e => m.move (c.wire e)) same).trans (ok h).2))

/-- IV.3 can be true of the very same field of sources without
permitting indefinitely increasing desire on a fixed panel. -/
theorem ceiling (rank : PowerOrder X) (singular : X → Prop) (ax : Stronger rank singular)
    (human : singular o.subject) (cap : Capacity panel n) :
    (∃ chain, Ascent rank singular o.subject chain) ∧
    ¬ ∀ limit, ∃ u v b, Fits (c.wants m u v b) (limit+1) := by
  refine ⟨(IV.p3 rank singular ax _ human).2.1,?_⟩
  intro all
  obtain ⟨_,_,_,large⟩ := all n
  exact Nat.not_succ_le_self _ (bound c m cap large)

/-- A control is deployed when this exercise calls for repair.
The implication is about the whole family of trials. It need
not make this the only possible origin of the bodily action. -/
def deploys (s : Nat) (e : X) :=
  ∀ v, c.Trial v → c.calls s v false e → d.event v o.subject (m.move (c.wire e))

end WeakerDesire

open WeakerDesire

/-- IV.15. Follow a certain gain through a competing bodily
affection, comparing demands for effective controls by III.37.
The additional input test is what licenses activity at the first
answer. A loss from competition need not itself be passive. -/
theorem p15 (first : c.Trial a) (mid : c.Trial s) (last : c.Trial t)
    (ev : BodyEvidence o c.p r o.subject K)
    (fixed : control (atTime d a) (atTime d s) r panel x)
    (ext : ∀ y, panel y → i.aspect y = i.extension)
    (dates : ∀ y, new (body d r panel a) (body d r panel s) y →
      ReflectiveOrder.CompleteAt (d.during s) y)
    (known : certain c a s)
    (read : ∀ e, force c a s true e → readable c s e)
    (use : ∀ e, force c a s true e → c.useful m e)
    (up : Circuit.extendsPower d r panel true a s)
    (down : Circuit.extendsPower d r panel false s t)
    (reserve : body d r panel a z)
    (loss : ¬ r.exerts (d.date t) o.subject z)
    (usable : c.useful m z) (action : deploys c m s z)
    (contest : ∀ e, force c a s true e → crowds r o.subject (m.move (c.wire z)) e)
    (finite : Capacity (body d r panel t) k)
    (small : Capacity (c.wants m a s true) n)
    (large : Capacity (c.wants m s t false) l) :
    (∃ e, reflected c x a s e ∧ ActiveJoy.joint c a s e ∧ freshInput c a s e ∧
      c.wants m a s true (m.move (c.wire e)) ∧ c.wants m s t false (m.move (c.wire e))) ∧
    (c.wants m s t false (m.move (c.wire z)) ∧ d.event t o.subject (m.move (c.wire z))) ∧
    checked c a s t true ∧ extinguished c m a s t ∧ certain c t a ∧
    n ≤ l ∧ (n < l ↔ c.fresh m s a t false) := by
  have lost : ¬ body d r panel t z := by
    rintro ⟨_,_,_,_,key,on⟩
    exact loss (on _ key)
  have deficit : RecalledAffect.shift false (body d r panel s) (body d r panel t) z :=
    ⟨up _ reserve,lost⟩
  have trigger := (c.callsIff mid last reserve.1).mpr deficit
  have event := action t last trigger
  obtain ⟨stops,below,lower,less⟩ :=
    pressure c first mid last down event contest ⟨z,reserve,lost⟩ finite
  obtain ⟨growth,e,newThought,reflect,call⟩ :=
    TruthAndForce.identified c (b := false) first mid ev fixed ext dates known
  have check : panel e := by
    obtain ⟨v,test,eq⟩ := newThought.1.1
    have id : v = e := by simpa only [i.faithful] using congrArg i.object eq
    exact id ▸ test
  have gain : force c a s true e := ⟨check,call⟩
  have works : ActiveJoy.joint c a s e :=
    ⟨growth,newThought,call,byAnswer c (read e gain) gain.2.2⟩
  have back := (contrary c first mid last gain).1.mp (stops e gain)
  have old : Capacity (c.wants m s a false) n := by rwa [← WeakerDesire.reverse c m first mid]
  obtain ⟨_,_,le,iff,_⟩ := III.p37 c m mid first last
    (show Circuit.stronger d r panel false s a from growth) less up below old large
  exact ⟨⟨e,reflect,works,contributor c works,
    (c.wantsIff m first mid _).mpr ⟨e,(c.callsIff first mid check).mp gain.2,use e gain,rfl⟩,
    (c.wantsIff m mid last _).mpr ⟨e,(c.callsIff mid last check).mp back.2,use e gain,rfl⟩⟩,
    ⟨(c.wantsIff m mid last _).mpr ⟨z,deficit,usable,rfl⟩,event⟩,
    stops,WeakerDesire.quiet c m first last below,lower,le,iff⟩

end Ethica.Proofs.IV
