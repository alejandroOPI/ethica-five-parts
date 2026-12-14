import Ethica.Proofs.DirectValue
import Ethica.Proofs.CounteringAffect
import Ethica.Proofs.PersistentPassion

namespace Ethica.Proofs.IV

open I II III II.BodilyDispositions III.PowerVariation III.HelpfulImage
open III.StrengthOfDesire III.StrengthOfDesire.Circuit
open PersistentPassion PassionStrength CounteringAffect WiderCapacity

variable {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {a n m k h : Nat} {e z y : X}

namespace LimitedPleasure

/-- A local gain can exclude a different exercise for a whole
interval. Use IV.6's pooling on the response to one exercise,
and IV.7's resource limit on a rival. -/
theorem locked (s : Series c a true E) (pool : s.pools h)
    (available : s.possible h e) (conflict : crowds r o.subject y e) :
    ∃ u, s.lasting h u e ∧ ∀ t, t ≤ h → ¬ d.event (s.date u t) o.subject y := by
  obtain ⟨u,lasts⟩ := s.one pool available
  refine ⟨u,lasts,fun t le hit => ?_⟩
  have on := lasts t le
  rw [readings c s.initial (s.tested u t)] at on
  obtain ⟨_,_,input⟩ := on.1
  exact (excludes conflict).1 _ ((c.reg.laws _).active _ _ o.includes hit) input

/-- A subsequent opportunity requires a free competing channel
and a working means of entry. These are tested at the decision
date. Neither is required to persist throughout the next trial. -/
def readyFor (_c : Circuit d r panel) (m : Nat) (e z : X) :=
  ¬ body d r panel m e ∧ body d r panel m z

/-- Keep the original occasion as an option. A second trial can
be attempted if its stated requirements were met. -/
def menu (d : Trials o Nat) (n k : Nat) (permit : Prop) :
    Trials o {s : Nat // s = n ∨ s = k ∧ permit} where
  date s := d.date s.val
  actual s := d.actual s.val
  fidelity s := d.fidelity s.val
  event s := d.event s.val

theorem benefit (c : Circuit d r panel) (high : c.Trial n)
    (permit : Prop) (hit : d.event k o.subject y) (u v : W)
    (old : ∀ x, d.event n o.subject x → (f.holds u x ↔ f.holds v x))
    (fresh : ¬ (f.holds u y ↔ f.holds v y)) :
    increase (atTime d n) (menu d n k permit) o.subject (fun x w => f.holds w x) ↔ permit := by
  constructor
  · rintro ⟨_,q,yes,no⟩
    apply Classical.byContradiction
    intro denied
    apply no
    refine retained _ _ _ _ ?_ _ yes
    rintro x ⟨⟨s,when⟩,z,found,seen,rfl⟩
    rcases when with rfl|⟨_,bad⟩
    · exact ⟨(),z,found,seen,rfl⟩
    exact (denied bad).elim
  intro allowed
  have reg : (menu d n k permit).Registered r o.subject := by
    obtain ⟨x,ev⟩ := high.event
    exact ⟨fun s => c.reg.laws s.val,
      ⟨⟨n,.inl rfl⟩,x,ev,d.represented c.ground c.reg n _ ev⟩,fun no => (no o.includes).elim⟩
  exact physical _ _ c.ground high.power.reg reg
    (fun _ ⟨_,ev⟩ => ⟨⟨n,.inl rfl⟩,ev⟩) u v (fun x ⟨_,ev⟩ => old x ev)
    ⟨⟨k,.inr ⟨rfl,allowed⟩⟩,hit⟩ fresh

/-- The movement restored by an interruption is one that
actually competes for resources with the original gain. -/
theorem opens (c : Circuit d r panel) (high : c.Trial n) (now : c.Trial m)
    (peak : body d r panel n e) (spare : body d r panel n z)
    (hit : d.event k o.subject y) (conflict : crowds r o.subject y e)
    (u v : W) (old : ∀ x, d.event n o.subject x → (f.holds u x ↔ f.holds v x))
    (fresh : ¬ (f.holds u y ↔ f.holds v y)) :
    ¬ d.event n o.subject y ∧
    (increase (atTime d n) (menu d n k (readyFor c m e z)) o.subject (fun x w => f.holds w x) ↔
      force c n m false e ∧ ¬ force c n m false z) := by
  have blocked : ¬ d.event n o.subject y := by
    obtain ⟨_,_,input⟩ := peak
    exact fun ev => (excludes conflict).1 _ ((c.reg.laws _).active _ _ o.includes ev) input
  refine ⟨blocked,?_⟩
  rw [benefit c high _ hit u v old fresh,readings c high now]
  simp [readyFor,RecalledAffect.shift,PowerVariation.new,peak,spare]

/-- Even if unrelated events change, the direct sign of the
localized gain and its check are determined on the common
events plus the affected exercises. No net count is needed. -/
theorem direct (c : Circuit d r panel) (before : c.Trial a) (high : c.Trial n)
    (now : c.Trial m) (gain : force c a n true e) (stop : ¬ force c a m true e) :
    DirectValue.improves (atTime d a) (atTime d n) panel ∧
    DirectValue.improves (atTime d m) (atTime d n) panel ∧
    ¬ DirectValue.worsens (atTime d m) (atTime d n) panel := by
  have against := (contrary c before high now gain).1.mp stop
  rw [readings c before high] at gain
  rw [readings c high now] at against
  exact ⟨(DirectValue.directIff c.ground c.need before.power high.power).mpr ⟨e,gain⟩,
    (DirectValue.directIff c.ground c.need now.power high.power).mpr ⟨e,against⟩,
    DirectValue.noHarm _ _ _⟩

end LimitedPleasure

open LimitedPleasure

/-- IV.43. At a single part the increase and its reversal
admit the direct comparison of IV.41. Compare this with the
opportunities open after the interruption by IV.38. -/
theorem p43 (c : Circuit d r panel) (before : c.Trial a)
    (high : c.Trial n) (now : c.Trial m)
    (joy : moreWays (mind d r panel a) (mind d r panel n))
    (pain : moreWays (mind d r panel m) (mind d r panel n))
    (kept : ∀ x, repertoire (atTime d a).event o.subject x →
      repertoire (atTime d n).event o.subject x)
    (fewer : ∀ x, repertoire (atTime d m).event o.subject x →
      repertoire (atTime d n).event o.subject x)
    (localGain : force c a n true e) (reserve : body d r panel a z)
    (spare : body d r panel n z)
    (hit : d.event k o.subject y) (conflict : crowds r o.subject y e)
    (u v : W) (old : ∀ x, d.event n o.subject x → (f.holds u x ↔ f.holds v x))
    (fresh : ¬ (f.holds u y ↔ f.holds v y)) :
    let test := fun x w => f.holds w x
    increase (atTime d a) (atTime d n) o.subject test ∧
    increase (atTime d m) (atTime d n) o.subject test ∧
    ¬ increase (atTime d n) (atTime d m) o.subject test ∧
    e ≠ z ∧ ¬ d.event n o.subject y ∧
    (increase (atTime d n) (menu d n k (readyFor c m e z)) o.subject test ↔
      ¬ force c a m true e ∧ ¬ force c n m false z) := by
  have start := DirectValue.gain c.ground c.need before.power high.power joy kept
  have endValue := DirectValue.gain c.ground c.need now.power high.power pain fewer
  have opposite := (contrary c before high now localGain).1
  rw [readings c before high] at localGain
  obtain ⟨blocked,criterion⟩ := opens c high now localGain.1 spare hit conflict u v old fresh
  exact ⟨start.1,endValue.1,endValue.2,fun eq => localGain.2 (eq.symm ▸ reserve),blocked,
    criterion.trans (and_congr_left' opposite.symm)⟩

end Ethica.Proofs.IV
