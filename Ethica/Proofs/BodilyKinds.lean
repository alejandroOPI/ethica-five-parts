import Ethica.Proofs.AffectKinds
import Ethica.Proofs.Imitation

namespace Ethica.Proofs.III

open PartIII Affect

/-- In a single trial, isolate one potential cue. Other features
can be present in the affection but do not reach this test. -/
structure ProbeTrial where
  d : Display
  cue : d.Cue
  isolated : ∀ z, d.received z → z = cue
  specific : I.Content d.own.a.frame d.event (d.mark cue) → d.shown cue

namespace ProbeTrial
variable (r : ProbeTrial)

/-- The disposition is measured by comparing bodily capacities
under stimulation and at rest, before looking at the actual object. -/
def capacity (up : Bool) :=
  let before := r.d.own.number (fun _ => False)
  let after := r.d.own.number (· = r.cue)
  ¬ r.d.inhibited r.cue ∧ if up then before < after else after < before

def feeling (up : Bool) := if up then seeks r.d.response else avoids r.d.response

theorem response (up : Bool) :
    r.feeling up ↔ r.d.shown r.cue ∧ r.capacity up := by
  have input : r.d.received r.cue ↔ r.d.shown r.cue ∧ ¬ r.d.inhibited r.cue :=
    ⟨fun h => ⟨r.specific h.2.1,h.2.2⟩,fun h =>
      ⟨r.d.presentation.1,r.d.presentation.2 _ h.1,h.2⟩⟩
  have direction := r.d.own.direction r.d.received
  have compare : r.feeling up ↔ if up then
      r.d.own.number (fun _ => False) < r.d.own.number r.d.received
    else r.d.own.number r.d.received < r.d.own.number (fun _ => False) := by
    cases up
    · exact direction.2.1
    · exact direction.1
  rw [compare]
  by_cases hit : r.d.received r.cue
  · have eq : r.d.received = (· = r.cue) :=
      funext fun z => propext ⟨r.isolated z,fun e => e.symm ▸ hit⟩
    obtain ⟨mark,free⟩ := input.mp hit
    simp only [eq,capacity,mark,free,not_false_eq_true,true_and]
  · have eq : r.d.received = fun _ => False :=
      funext fun z => propext ⟨fun yes => hit ((r.isolated z yes) ▸ yes),False.elim⟩
    have miss := mt input.mpr hit
    simp [eq,capacity,← and_assoc,miss]

end ProbeTrial

/-- A crossed series of trials. Sources can vary independently of
recipients. Hold the source's mark fixed across recipients and
the recipient's bodily comparison fixed across sources. -/
structure Encounters (B X T : Type) where
  trial : B → X → T → ProbeTrial
  mark : X → T → Prop
  power : B → T → Bool → Prop
  sameMark : ∀ b x t, (trial b x t).d.shown (trial b x t).cue ↔ mark x t
  samePower : ∀ b x t up, (trial b x t).capacity up ↔ power b t up

variable {B X T : Type} (e : Encounters B X T)

namespace Encounters

def feeling (b : B) (x : X) (t : T) := (e.trial b x t).feeling
def objectTests (b : B) (t : T) := ∃ up, e.power b t up

theorem sign (b : B) (x : X) (t : T) (up : Bool) :
    e.feeling b x t up ↔ e.mark x t ∧ e.power b t up := by
  rw [feeling,ProbeTrial.response,e.sameMark,e.samePower]

theorem objects (b : B) (x y : X) :
    e.feeling b x = e.feeling b y ↔
      ∀ t, e.objectTests b t → (e.mark x t ↔ e.mark y t) := by
  constructor
  · rintro eq t ⟨up,live⟩
    have h := congrFun (congrFun eq t) up
    simpa only [e.sign,live,and_true] using iff_of_eq h
  · intro agrees
    funext t up
    rw [propext (e.sign b x t up),propext (e.sign b y t up)]
    exact propext (⟨fun h => ⟨(agrees t ⟨up,h.2⟩).mp h.1,h.2⟩,
      fun h => ⟨(agrees t ⟨up,h.2⟩).mpr h.1,h.2⟩⟩)

theorem people (x : X) (b c : B) :
    e.feeling b x = e.feeling c x ↔
      ∀ t, e.mark x t → e.power b t = e.power c t := by
  constructor
  · intro eq t yes
    funext up
    have h := congrFun (congrFun eq t) up
    apply propext
    simpa only [e.sign,yes,true_and] using iff_of_eq h
  · intro agrees
    funext t up
    rw [propext (e.sign b x t up),propext (e.sign c x t up)]
    exact propext (and_congr_right fun yes => iff_of_eq (congrFun (agrees t yes) up))

end Encounters

/-- III.56. Even a recipient insensitive to some marks may suffice.
Only realized differences need an effective test. -/
theorem classifiedObjects (b : B) :
    (∀ x y, e.mark x = e.mark y → e.feeling b x = e.feeling b y) ∧
    (Matching e.mark (e.feeling b) ↔
      ∀ x y, e.mark x ≠ e.mark y →
        ∃ t, e.objectTests b t ∧ e.mark x t ≠ e.mark y t) := by
  have same (x y) (eq : e.mark x = e.mark y) :=
    (e.objects b x y).mpr (fun t _ => iff_of_eq (congrFun eq t))
  refine ⟨same,fun fits x y ne => ?_,fun distinguish x y => ⟨fun eq => ?_,same x y⟩⟩
  · apply Classical.byContradiction
    exact fun no => ne ((fits x y).mp ((e.objects b x y).mpr fun t live =>
      iff_of_eq (Classical.byContradiction fun d => no ⟨t,live,d⟩)))
  · apply Classical.byContradiction
    intro ne
    obtain ⟨t,live,diff⟩ := distinguish x y ne
    exact diff (propext ((e.objects b x y).mp eq t live))

/-- III.57. At a common object equality of tested powers suffices.
The converse depends on which marks this particular object presents. -/
theorem classifiedPeople (x : X) :
    (∀ b c, e.power b = e.power c → e.feeling b x = e.feeling c x) ∧
    (Matching e.power (fun b => e.feeling b x) ↔
      ∀ b c, e.power b ≠ e.power c →
        ∃ t, e.mark x t ∧ e.power b t ≠ e.power c t) := by
  have same (b c) (eq : e.power b = e.power c) :=
    (e.people x b c).mpr (fun t _ => congrFun eq t)
  refine ⟨same,fun fits b c ne => ?_,fun distinguish b c => ⟨fun eq => ?_,same b c⟩⟩
  · apply Classical.byContradiction
    exact fun no => ne ((fits b c).mp ((e.people x b c).mpr fun t live =>
      Classical.byContradiction fun d => no ⟨t,live,d⟩))
  · apply Classical.byContradiction
    intro ne
    obtain ⟨t,live,diff⟩ := distinguish b c ne
    exact diff ((e.people x b c).mp eq t live)

namespace Encounters

/-- Pool different recipients or different stimuli. Neither has to
carry a complete set of tests on its own. -/
theorem pooled :
    (Matching e.mark (fun x b => e.feeling b x) ↔
      ∀ x y, e.mark x ≠ e.mark y →
        ∃ b t, e.objectTests b t ∧ e.mark x t ≠ e.mark y t) ∧
    (Matching e.power e.feeling ↔
      ∀ b c, e.power b ≠ e.power c →
        ∃ x t, e.mark x t ∧ e.power b t ≠ e.power c t) := by
  constructor
  · refine ⟨fun fits x y ne => ?_,fun separate x y => ⟨fun eq => ?_,
      fun eq => funext fun b => (classifiedObjects e b).1 x y eq⟩⟩
    · apply Classical.byContradiction
      exact fun no => ne ((fits x y).mp (funext fun b => (e.objects b x y).mpr fun t live =>
        iff_of_eq (Classical.byContradiction fun d => no ⟨b,t,live,d⟩)))
    · apply Classical.byContradiction
      intro ne
      obtain ⟨b,t,live,diff⟩ := separate x y ne
      exact diff (propext ((e.objects b x y).mp (congrFun eq b) t live))
  · refine ⟨fun fits b c ne => ?_,fun separate b c => ⟨fun eq => ?_,
      fun eq => funext fun x => (classifiedPeople e x).1 b c eq⟩⟩
    · apply Classical.byContradiction
      exact fun no => ne ((fits b c).mp (funext fun x => (e.people x b c).mpr fun t live =>
        Classical.byContradiction fun d => no ⟨x,t,live,d⟩))
    · apply Classical.byContradiction
      intro ne
      obtain ⟨x,t,live,diff⟩ := separate b c ne
      exact diff ((e.people x b c).mp (congrFun eq x) t live)

end Encounters
end Ethica.Proofs.III
