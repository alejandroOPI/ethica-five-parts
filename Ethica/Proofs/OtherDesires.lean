import Ethica.Proofs.WeakerDesire
import Ethica.Proofs.ActiveLimit

namespace Ethica.Proofs.IV.OtherDesires

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open PassionStrength CounteringAffect WeakerDesire ConsciousValue

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) (m : c.Means) {a s t k n : Nat} {z u : X}

/-- A challenge to the earlier gain. It has to be wanted to
repair something already available at baseline. It must be
different from every operation wanted to maintain the gain.
The test concerns the actual operation, not just its forecast. -/
def rival (a s : Nat) (u : X) :=
  ¬ c.wants m a s true u ∧
  ∃ t, c.Trial t ∧ c.wants m s t false u ∧ d.event t o.subject u ∧
    (∀ e, force c a s true e → crowds r o.subject u e) ∧
    ∃ z, body d r panel a z ∧ c.calls s t false z ∧ c.useful m z ∧ m.move (c.wire z) = u

/-- A lost contribution to a standing exercise can recruit a rival.
This requires both separating its means and having access to a
trial in which its contribution actually fails. -/
theorem recruit (mid : c.Trial s) (last : c.Trial t)
    (up : Circuit.extendsPower d r panel true a s)
    (old : body d r panel a z) (loss : ¬ r.exerts (d.date t) o.subject z)
    (use : c.useful m z) (action : deploys c m s z)
    (apart : ∀ e, force c a s true e → m.move (c.wire e) ≠ m.move (c.wire z))
    (conflict : ∀ e, force c a s true e → crowds r o.subject (m.move (c.wire z)) e) :
    rival c m a s (m.move (c.wire z)) := by
  have off : ¬ body d r panel t z := by
    rintro ⟨_,_,_,_,key,works⟩
    exact loss (works _ key)
  have call := (c.callsIff (b := false) mid last old.1).mpr ⟨up _ old,off⟩
  refine ⟨?_,t,last,(c.wantsIff m mid last _).mpr ⟨z,⟨up _ old,off⟩,use,rfl⟩,
    action t last call,conflict,z,old,call,use,rfl⟩
  intro yes
  obtain ⟨e,on,eq,hit,_⟩ := yes
  exact apart e ⟨on,hit⟩ eq

/-- Each rival forces reversal on all gains. Even after a full
reversal other exercises could start making the same requests.
The no-additions hypothesis rules that out. -/
theorem quench (first : c.Trial a) (mid : c.Trial s) (hit : rival c m a s u) :
    ∃ t, c.Trial t ∧ c.wants m s t false u ∧ d.event t o.subject u ∧
      checked c a s t true ∧
      (Circuit.extendsPower d r panel false s t → extinguished c m a s t) := by
  obtain ⟨_,t,last,want,event,contest,_⟩ := hit
  have ends : checked c a s t true := by
    intro e gain
    have on := ((congrFun (readings c first mid true) e).mp gain).1
    exact (contrary c first mid last gain).1.mpr
      (displacement c mid last event on (contest e gain)).2.2.2.1
  refine ⟨t,last,want,event,ends,fun down => WeakerDesire.quiet c m first last ?_⟩
  intro e here
  apply Classical.byContradiction
  intro no
  exact ends e ((congrFun (readings c first mid true) _).mpr ⟨down e here,no⟩)
    ((congrFun (readings c first last true) _).mpr ⟨here,no⟩)

/-- When two hidden explanations of the loss remain possible
in the sense of III.59, the very response issuing the rival
request is passive. -/
theorem passive (mid : c.Trial s) (hit : rival c m a s u)
    (ways : ∀ v, c.Trial v → ∀ e, body d r panel a e → c.calls s v false e →
      ActiveLimit.alternatives c v e) :
    ∃ t e, c.wants m s t false u ∧ m.move (c.wire e) = u ∧ c.calls s t false e ∧
      OriginOfAction.passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e) := by
  obtain ⟨_,t,last,want,_,_,e,old,call,_,eq⟩ := hit
  have change := (congrFun (thinkingChange c mid last false) e).mp ⟨old.1,call⟩
  exact ⟨t,e,want,eq,call,(ActiveLimit.declined c mid last change (ways t last e old call)).2.1⟩

/-- It suffices to find separately vulnerable exercises whose
assigned operations differ. The failures can occur on different
trials. No simultaneous defeat of those exercises is required. -/
theorem many (mid : c.Trial s) (up : Circuit.extendsPower d r panel true a s)
    (reserve : Fin k → X) (old : ∀ j, body d r panel a (reserve j))
    (loss : ∀ j, ∃ t, c.Trial t ∧ ¬ r.exerts (d.date t) o.subject (reserve j))
    (use : ∀ j, c.useful m (reserve j)) (action : ∀ j, deploys c m s (reserve j))
    (apart : ∀ j e, force c a s true e → m.move (c.wire e) ≠ m.move (c.wire (reserve j)))
    (conflict : ∀ j e, force c a s true e → crowds r o.subject (m.move (c.wire (reserve j))) e)
    (unique : Function.Injective (fun j => m.move (c.wire (reserve j)))) :
    Fits (rival c m a s) k := by
  refine ⟨_,?_,unique⟩
  intro j
  obtain ⟨_,last,off⟩ := loss j
  exact recruit c m mid last up (old j) off (use j) (action j) (apart j) (conflict j)

/-- All possible trials share this bound. It counts only the
baseline exercises, even on an infinite panel of possible gains. -/
theorem bound (size : Capacity (body d r panel a) n)
    (many : Fits (rival c m a s) k) : k ≤ n := by
  obtain ⟨family,yes,distinct⟩ := many
  have source (j) : ∃ e, body d r panel a e ∧ m.move (c.wire e) = family j := by
    obtain ⟨_,_,_,_,_,_,e,old,_,_,eq⟩ := yes j
    exact ⟨e,old,eq⟩
  let pick j := Classical.choose (source j)
  have ok (j) : body d r panel a (pick j) ∧ m.move (c.wire (pick j)) = family j :=
    Classical.choose_spec (source j)
  refine size.2 k ⟨pick,fun j => (ok j).1,?_⟩
  intro j h eq
  exact distinct ((ok j).2.symm.trans ((congrArg (fun e => m.move (c.wire e)) eq).trans (ok h).2))

end Ethica.Proofs.IV.OtherDesires
