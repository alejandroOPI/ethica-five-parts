import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.OriginOfAction III.ActualEssence III.ActiveJoy

section Main

variable {X A W O N : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) (m : c.Means) (state : W → N)
  {s t : Nat} {b : Bool}

namespace MeasuredDesire

/-- At the same constitution take each input row independently from
a compatible history. The resulting assignment need not itself occur. -/
def replay (t : Nat) (k : c.K) (pick : X → c.K → W) :=
  c.m.answer (c.t.source (d.date t)) (i.idea o.subject) k
    (fun x j => Readout c.t c.m (pick x j) x j)

/-- Count a key once, whatever its target. Its actual contribution
must return to the subject and survive every such recombination. -/
def power (t : Nat) (k : c.K) :=
  ∃ y z, striving c.q c.t c.m c.out (i.idea o.subject) (d.date t) y k z ∧
    ∀ pick, (∀ x j, state (d.date t) = state (pick x j)) → replay c t k pick = z

def motivated (s t : Nat) (b : Bool) (origin : X → Prop) (u : X) :=
  ∃ e, panel e ∧ c.calls s t b e ∧ c.useful m e ∧
    m.move (c.wire e) = u ∧ origin e

/-- A move needs one active origin, even if it has other motives. -/
def rational (s t : Nat) (b : Bool) := motivated c m s t b (active c t)

def clearOnly (s t : Nat) (b : Bool) := motivated c m s t b
  (fun e => clear (d.during t) c.t c.m (i.idea o.subject) (c.wire e))

theorem weaker {u : X} (reason : rational c m s t b u) : clearOnly c m s t b u := by
  obtain ⟨e,mem,ask,use,eq,act⟩ := reason
  exact ⟨e,mem,ask,use,eq,fun v same => congrArg Prod.fst (act v same)⟩

theorem wanted {u : X} (reason : rational c m s t b u) : c.wants m s t b u := by
  obtain ⟨e,mem,ask,⟨op,key⟩,eq,_⟩ := reason
  subst u
  exact ⟨e,mem,rfl,ask,op,(m.plan.turnsIff _ _ true).mpr key⟩

/-- III.3 fixes each immediate input, so the local law still gives
the very answer carried on the conscious route of III.37. -/
theorem stable {e : X}
    (internal : ∀ v, state (d.date t) = state v →
      view (d.during t) (d.date t) = view (d.during t) v)
    (ask : c.calls s t b e) (act : active c t e) :
    power c state t (c.wire e) := by
  have hit := (ask.2 _ rfl).2
  refine ⟨_,_,hit,?_⟩
  intro pick same
  obtain ⟨_,rfl,_,_,read⟩ := hit
  refine Eq.trans ?_ ((readIff c.ground c.op _ _ _ _).mp read)
  unfold replay value
  apply c.m.localAnswer
  intro x j edge z
  have fixed := (activeIff c t e).mp act x j edge (pick x j)
    (internal _ (same x j))
  rw [readIff c.ground c.op,readIff c.ground c.op]
  exact iff_of_eq (congrArg (· = z) fixed.symm)

end MeasuredDesire

open MeasuredDesire

/-- IV.61. Every finite family of distinct rationally desired moves
can be matched to as many distinct exercises of the subject's power. -/
theorem measuredDesire61
    (internal : ∀ v, state (d.date t) = state v →
      view (d.during t) (d.date t) = view (d.during t) v)
    {n : Nat} (demand : Fits (rational c m s t b) n) :
    Fits (power c state t) n := by
  obtain ⟨u,yes,inj⟩ := demand
  let e := fun j => Classical.choose (yes j)
  have spec (j) : panel (e j) ∧ c.calls s t b (e j) ∧ c.useful m (e j) ∧
      m.move (c.wire (e j)) = u j ∧ active c t (e j) := Classical.choose_spec (yes j)
  refine ⟨fun j => c.wire (e j),fun j =>
    stable c state internal (spec j).2.1 (spec j).2.2.2.2,?_⟩
  intro a b eq
  exact inj ((spec a).2.2.2.1.symm.trans ((congrArg m.move eq).trans (spec b).2.2.2.1))

theorem MeasuredDesire.bound
    (internal : ∀ v, state (d.date t) = state v →
      view (d.during t) (d.date t) = view (d.during t) v)
    {n k : Nat} (desires : Capacity (rational c m s t b) n)
    (exercises : Capacity (power c state t) k) : n ≤ k :=
  exercises.2 n (measuredDesire61 c m state internal desires.1)

end Main

namespace MeasuredDesireTests
open MeasuredDesire

section Full
open III.HelpfulImageTests III.StrengthOfDesireTests

theorem full (b : Bool) :
    Fits (rational circuit (means false) (if b then 4 else 2) (if b then 2 else 4) b) 2 ∧
    Fits (power circuit id (if b then 2 else 4)) 2 := by
  suffices dem : Fits (rational circuit (means false) (if b then 4 else 2)
      (if b then 2 else 4) b) 2 from
    ⟨dem,measuredDesire61 circuit _ id (fun _ eq => eq) dem⟩
  obtain ⟨u,all,inj⟩ := (both false b).1
  refine ⟨u,fun j => ?_,inj⟩
  obtain ⟨e,test,eq,ask,_⟩ := all j
  exact ⟨e,test,ask,useful false e,eq,exactView _ _ _ (fun _ h => h)⟩

end Full

open III.ActiveLimitTests
open III.HelpfulImageTests (Scene World)

def repair : circuit.Means where
  move _ := 7
  plan := (StrengthOfDesireTests.means true).plan

/-- The two indistinguishable failures each give a negative answer
on the upper wire. Combining the upper input of idle with the lower
input of fatigue instead gives an affirmative answer. The lower
wire changes too. -/
def mix (_ : Nat) (k : Bool) : World :=
  (true,if k then .idle else .fatigue)

theorem changed (k : Bool) :
    replay circuit 1 k mix ≠ value history rule 11 k (d.date 1) := by
  have actual : value history rule 11 k (d.date 1) = answer (d.date 1) 11 k :=
    (((op.law _ 11 (answer (d.date 1) 11)).mp rfl).2 k).symm
  rw [actual]
  change rule.answer 0 11 k (fun x j => Readout history rule (mix x j) x j) ≠ _
  have read (w : World) (j : Bool) : Readout history rule w 14 j True ↔ answer w 14 j := by
    change (∃ a, a = answer w 14 ∧ a j = True) ↔ _
    simp
  change (SupportForImagesTests.group 11 ∧ ActiveLimitTests.filter 11 k
    (Readout history rule (mix 14 true) 14 true True)
    (Readout history rule (mix 14 false) 14 false True)) ≠ _
  rw [propext (read _ _),propext (read _ _)]
  cases k <;> simp [ActiveLimitTests.filter,answer,mix,d,SupportForImagesTests.group]

theorem empty : ¬ Fits (power circuit code 1) 1 := by
  rintro ⟨keys,on,_⟩
  obtain ⟨_,_,⟨_,rfl,_,_,read⟩,fixed⟩ := on 0
  have same (x : Nat) (j : Bool) : code (d.date 1) = code (mix x j) := by
    cases j <;> rfl
  exact changed (keys 0) ((fixed mix same).trans ((readIff circuit.ground circuit.op
    _ _ _ _).mp read).symm)

/-- Weaken activity to clarity of the output itself. There is now
one desired repair and no independently stable returning key. -/
theorem clearInsufficient :
    (∀ v, code (d.date 1) = code v → view (d.during 1) (d.date 1) = view (d.during 1) v) ∧
    Fits (clearOnly circuit repair 0 1 false) 1 ∧
    ¬ Fits (rational circuit repair 0 1 false) 1 ∧ ¬ Fits (power circuit code 1) 1 := by
  have call := ActiveLimitTests.contrast.2.2.1
  have use : circuit.useful repair 6 := StrengthOfDesireTests.useful true 6
  refine ⟨fun _ eq => eq,?_,fun dem =>
    empty (measuredDesire61 circuit repair code (fun _ eq => eq) dem),empty⟩
  exact ⟨fun _ => 7,fun _ => ⟨6,rfl,call,use,rfl,ActiveLimit.settled circuit call⟩,
    fun _ _ _ => Subsingleton.elim _ _⟩

end MeasuredDesireTests

end Ethica.Proofs.IV
