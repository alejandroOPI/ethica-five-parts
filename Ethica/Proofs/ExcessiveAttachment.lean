import Ethica.Proofs.LimitedPleasure

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.HelpfulImage III.AwareEffort III.ActualEssence
open PersistentPassion PassionStrength CounteringAffect

variable {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {a n h p q : Nat}

namespace ExcessiveAttachment

/-- No list of at most n operations can include all the requested
means together with even one operation exclusive to a rival. -/
def leavesOut (wish : X → Prop) (n : Nat) :=
  ∀ agenda : X → Prop, (∀ k, Fits agenda k → k ≤ n) →
    (∀ x, wish x → agenda x) → ∀ y, ¬ wish y → ¬ agenda y

theorem full {wish : X → Prop} (takes : Fits wish n) : leavesOut wish n := by
  intro agenda limit includes y outside inPlan
  have over := limit _ (adjoinMovement takes includes inPlan outside)
  exact Nat.not_succ_le_self n over

/-- The same comparison as III.37, at the boundary where a
further means would fill the available places. -/
theorem boundary (m : c.Means) {l : Nat}
    (before : c.Trial a) (first : c.Trial l) (last : c.Trial n)
    (onset : stronger d r panel true a l) (increase : stronger d r panel true l n)
    (initial : Circuit.extendsPower d r panel true a l) (nested : Circuit.extendsPower d r panel true l n)
    (early : Capacity (c.wants m a l true) p) (late : Capacity (c.wants m a n true) q) :
    (p < q ↔ c.fresh m a l n true) ∧
    (p < q → leavesOut (c.wants m a n true) q ∧
      ∃ u, c.wants m a n true u ∧ ¬ c.wants m a l true u) := by
  have iff := (III.p37 c m before first last onset increase initial nested early late).2.2.2.1
  refine ⟨iff,fun more => ⟨full late.1,?_⟩⟩
  obtain ⟨e,gain,_,use,new⟩ := iff.mp more
  refine ⟨_,(c.wantsIff m before last _).mpr ⟨e,gain,use,rfl⟩,?_⟩
  intro prior
  obtain ⟨z,old,ok,eq⟩ := (c.wantsIff m before first _).mp prior
  exact new z old ok eq

/-- Reconstruct love from a new bodily exercise, retained powers
and a perceived trace of the external source. -/
theorem attachment (before : c.Trial a) (now : c.Trial n)
    (small : Capacity (body d r panel a) p)
    (kept : ∀ z, body d r panel a z → body d r panel n z)
    {e x : X} (gain : force c a n true e)
    (trace : ∃ z, d.event n o.subject z ∧ f.cause x z) :
    (SoughtRelief.feeling d (atTime d a) r panel n).love x () := by
  rw [readings c before now] at gain
  obtain ⟨z,hit,src⟩ := trace
  refine ⟨⟨p+1,(thresholds c.ground c.need now.power _).mp
    (adjoinMovement small.1 kept gain.1 gain.2),fun old => Nat.not_succ_le_self _
      (small.2 _ ((thresholds c.ground c.need before.power _).mpr old))⟩,
    _,d.represented c.ground c.reg _ _ hit,z,rfl,hit,natureOfCause c.ground.cognition src,.edge src⟩

end ExcessiveAttachment

open ExcessiveAttachment

/-- IV.44. Pool possible gains as in IV.6. The local demand
excludes a rival exercise as in IV.43. Distinct useful controls
also give persistent desire exceeding the competing list and
leaving no spare place at the indicated limit. -/
theorem p44 (s : Series c a true E) (m : c.Means)
    (pool : s.pools h) (jobs : Fin (q+1) → X)
    (possible : ∀ j, s.possible h (jobs j))
    (use : ∀ j, c.useful m (jobs j))
    (distinct : Function.Injective (fun j => m.move (c.wire (jobs j))))
    (prior : Capacity (body d r panel a) p)
    (kept : ∀ u t, t ≤ h → ∀ z, body d r panel a z → body d r panel (s.date u t) z)
    (trace : ∀ u t, t ≤ h → ∃ z, d.event (s.date u t) o.subject z ∧ f.cause (s.source u) z)
    (y : X) (conflict : crowds r o.subject y (jobs 0))
    (other : X → Prop) (rivals : Capacity other q) :
    ∃ u, o.subject ≠ s.source u ∧ ∀ t, t ≤ h →
      let n := s.date u t
      (SoughtRelief.feeling d (atTime d a) r panel n).love (s.source u) () ∧
      ¬ d.event n o.subject y ∧ moreWays other (c.wants m a n true) ∧
      leavesOut (c.wants m a n true) (q+1) ∧
      ∀ j, c.wants m a n true (m.move (c.wire (jobs j))) ∧
        striving c.q c.t c.m c.out (i.idea o.subject) (d.date n)
          (c.partner (jobs j)) (c.wire (jobs j)) (true = true) := by
  obtain ⟨u,all⟩ := s.together pool jobs possible
  refine ⟨u,(s.contact u).2.1,fun t le => ?_⟩
  have asked (j) := all j t le
  have want (j) : c.wants m a (s.date u t) true (m.move (c.wire (jobs j))) := by
    apply (c.wantsIff m s.initial (s.tested u t) _).mpr
    exact ⟨jobs j,(congrFun (readings c s.initial (s.tested u t) true) _).mp (asked j),use j,rfl⟩
  have fits : Fits (c.wants m a (s.date u t) true) (q+1) := ⟨_,want,distinct⟩
  refine ⟨attachment s.initial (s.tested u t) prior (kept u t le) (asked 0) (trace u t le),
    ?_,⟨q+1,fits,fun too => Nat.not_succ_le_self _ (rivals.2 _ too)⟩,full fits,
    fun j => ⟨want j,((asked j).2.2 _ rfl).2⟩⟩
  intro hit
  have first := (congrFun (readings c s.initial (s.tested u t) true) _).mp (asked 0)
  obtain ⟨_,_,input⟩ := first.1
  exact (excludes conflict).1 _ ((c.reg.laws _).active _ _ o.includes hit) input

end Ethica.Proofs.IV
