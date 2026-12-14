import Ethica.Proofs.BodilyKinds
import Ethica.Proofs.DesireKinds

namespace Ethica.Proofs.III.Encounters

open PartIII

variable {B X T Y S A W H Rule Move N : Type} (e : Encounters B X T)

/-- Compare the actual joys (or pains) only. An object eliciting
no response of the specified sign supplies no instance of that affect. -/
def experienced (b : B) (up : Bool) := {x : X // ∃ t, e.feeling b x t up}
def ofSign (b : B) (up : Bool) (x : e.experienced b up) :=
  fun t => e.feeling b x.val t up

theorem species (b : B) (up : Bool) :
    let kinds := fun x : e.experienced b up => e.mark x.val
    let signs := e.ofSign b up
    (Matching kinds signs ↔
      ∀ x y : e.experienced b up, kinds x ≠ kinds y →
        ∃ t, e.power b t up ∧ kinds x t ≠ kinds y t) ∧
    (Matching kinds signs →
      ∃ f : Realized kinds → Realized signs, ∃ g : Realized signs → Realized kinds,
        (∀ z, (f ⟨kinds z,z,rfl⟩).val = signs z) ∧
        (∀ u, g (f u) = u) ∧ ∀ v, f (g v) = v) := by
  intro kinds signs
  have tested (x y : e.experienced b up) :
      signs x = signs y ↔ ∀ t, e.power b t up → kinds x t = kinds y t := by
    constructor
    · intro eq t live
      have h := congrFun eq t
      simpa only [signs,ofSign,e.sign,live,and_true] using h
    · intro same
      funext t
      by_cases live : e.power b t up
      · simpa only [signs,ofSign,e.sign,live,and_true] using same t live
      · simp only [signs,ofSign,e.sign,live,and_false]
  refine ⟨⟨fun fits x y ne => ?_,fun separates x y => ⟨fun eq => ?_,
    fun eq => (tested x y).mpr fun t _ => congrFun eq t⟩⟩,matchBijection⟩
  · apply Classical.byContradiction
    exact fun no => ne ((fits x y).mp ((tested x y).mpr fun t live =>
      Classical.byContradiction fun d => no ⟨t,live,d⟩))
  · apply Classical.byContradiction
    intro ne
    obtain ⟨t,live,diff⟩ := separates x y ne
    exact diff ((tested x y).mp eq t live)

variable {world : World Y} {f : I.Frame Y A W} {p : I.Production f}
  {o : I.Order f H Rule} {l : Life world S Move}

/-- All three potential failures of III.56 for elicited desire.
The object must reach the body, the resulting feeling must select
a setting, and the subject must vary its exertion there. -/
theorem elicited (b : B) (d : Dynamics l o N) (who : Y) (law : Embodiment l o p)
    (prompt : (T → Bool → Prop) → Option Y) :
    let setting := fun x => prompt (e.feeling b x)
    Matching e.mark (fun x => Desire.directed d who (setting x)) ↔
      (∀ x y, e.mark x ≠ e.mark y →
        ∃ t, e.objectTests b t ∧ e.mark x t ≠ e.mark y t) ∧
      PartII.Determines setting (e.feeling b) ∧
      ∀ x y, setting x ≠ setting y →
        Desire.disposition d who (setting x) ≠ Desire.disposition d who (setting y) := by
  intro setting
  obtain ⟨stable,criterion⟩ := classifiedObjects e b
  constructor
  · intro matchAct
    have feelings : Matching e.mark (e.feeling b) :=
      fun x y => ⟨fun eq => (matchAct x y).mp
        (congrArg (fun z => Desire.directed d who (prompt z)) eq),stable x y⟩
    exact ⟨criterion.mp feelings,(Desire.objects d who law feelings prompt).mp matchAct⟩
  · rintro ⟨test,other⟩
    exact (Desire.objects d who law (criterion.mpr test) prompt).mpr other

end Ethica.Proofs.III.Encounters
