import Ethica.Proofs.Humility
import Ethica.Proofs.EncounterJudgment
import Ethica.Proofs.GuidedLife

namespace Ethica.Proofs.IV

open I II III II.EncounterJudgment II.ConsequentIdeas III.OriginOfAction
open III.KindsOfAffect III.ActiveJoy III.StrengthOfDesire

variable {X A W O K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} {old base now : Nat} {e z : X}
  {b : EvidenceBook i W K} {can : (K → Prop) → Prop}

namespace Remorse

/-- Review of a particular earlier desire. The consulted entries
are about the old occasion and need not exhaust what was then
clear. The sadness is compared with its own reference trial. -/
structure Episode (c : Circuit d r panel) (b : EvidenceBook i W K)
    (can : (K → Prop) → Prop) (old base now : Nat) (e : X) : Prop where
  earlier : old < now
  desire : ∃ fromDate up, c.calls fromDate old up e
  free : seemsFree b can (d.date old) c.t (i.idea o.subject)
  sadness : thoughts d r panel base now false e

/-- The act fixed by the retrospective record is the one in
which the old conscious request actually occurred. -/
theorem deed (episode : Remorse.Episode c b can old base now e) :
    ∃ stock k a fromDate up, can stock ∧ stock k ∧
      i.object (b.idea (d.date old) k) = c.t.event (i.idea o.subject) a ∧
      b.licenses (d.date old) stock (fun w => c.t.acts w (i.idea o.subject) a) ∧
      c.calls fromDate old up e ∧ c.m.test a (c.wire e) = (up = true) := by
  obtain ⟨stock,use,k,a,entry,denotes,act,known⟩ := episode.free.1
  obtain ⟨date,up,call⟩ := episode.desire
  obtain ⟨_,_,rfl,_,_,answer⟩ := call.2 _ rfl
  obtain ⟨_,_,all⟩ := I.totalOperation c.ground c.p c.op
  obtain ⟨result,_,one⟩ := (all (d.date old) (i.idea o.subject)).2
  obtain ⟨said,actual,eq⟩ := answer
  have same := (one a act).trans (one said actual).symm
  exact ⟨stock,k,a,date,up,use,entry,denotes,known,call,same.symm ▸ eq⟩

def defeated (c : Circuit d r panel) (n : Nat) (e : X) :=
  passion (d.during n) c.t c.m (i.idea o.subject) (c.wire e)

def twice (c : Circuit d r panel) (old now : Nat) (e : X) :=
  old < now ∧ defeated c old e ∧ defeated c now e

def named (b : EvidenceBook i W K) (can : (K → Prop) → Prop) (w : W) (z : X) :=
  ∃ stock, can stock ∧ ∃ k, stock k ∧ i.object (b.idea w k) = z

/-- For one actual input to this exercise, a clear contribution
would leave a retrievable name. Test an input with a distinct
source that causes the occurrence of the act. -/
def trace (c : Circuit d r panel) (b : EvidenceBook i W K)
    (can : (K → Prop) → Prop) (old : Nat) (e : X) :=
  ∃ z j, z ≠ i.idea o.subject ∧ c.m.uses (z,j) (i.idea o.subject,c.wire e) ∧
    (clear (d.during old) c.t c.m z j → named b can (d.date old) z)

/-- For a history in which the act's event is the acting mode,
any distinct input of this kind determines an actual act there.
No conclusion about what the person can remember follows. -/
theorem omitted (episode : Remorse.Episode c b can old base now e)
    (event : ∀ a, c.t.event (i.idea o.subject) a = i.idea o.subject)
    (apart : z ≠ i.idea o.subject) {j : c.K}
    (uses : c.m.uses (z,j) (i.idea o.subject,c.wire e)) :
    ¬ named b can (d.date old) z := by
  rintro ⟨stock,use,k,hit,eq⟩
  apply episode.free.2
  refine ⟨stock,use,k,hit,?_⟩
  rw [eq]
  intro v _
  obtain ⟨_,_,all⟩ := I.totalOperation c.ground c.p c.op
  obtain ⟨a,act,_⟩ := (all v (i.idea o.subject)).2
  exact ⟨apart,a,act.1,by rw [event]; exact c.m.causal _ _ uses⟩

theorem first (episode : Remorse.Episode c b can old base now e)
    (event : ∀ a, c.t.event (i.idea o.subject) a = i.idea o.subject)
    (retains : Remorse.trace c b can old e) :
    defeated c old e := by
  obtain ⟨z,j,apart,used,remember⟩ := retains
  exact (origins c.ground c.op (d.during old) _ _).2.mpr
    ⟨z,j,used,fun clear => omitted episode event apart used (remember clear)⟩

/-- Awareness with no cause named is weaker than licensed assent
to absolute independence. The latter is blocked even here. -/
theorem appearance (episode : Remorse.Episode c b can old base now e)
    (mode : ¬ Substance f (i.idea o.subject)) :
    ¬ independent c.t (i.idea o.subject) (d.date old) ∧
      ∀ prompt image, ¬ b.assents can prompt image (independent c.t (i.idea o.subject))
        (d.date old) := by
  obtain ⟨stock,use,_⟩ := episode.free.1
  obtain ⟨⟨y,all⟩,_,blocked⟩ := freedomBlocked b can (d.date old) c.t (i.idea o.subject)
    c.ground c.op mode ⟨stock,use⟩
  exact ⟨fun alone => alone ⟨y,all _⟩,blocked⟩

end Remorse

open Remorse

/-- IV.54. Separate the defect at the later response from the
one at the earlier desire. The latter follows under a condition
on the retention of an input to that very response. -/
theorem remorse (episode : Remorse.Episode c b can old base now e)
    (prior : c.Trial base) (current : c.Trial now)
    (hidden : ActiveLimit.alternatives c now e) :
    defeated c now e ∧
    ¬ OwnLaws.byNature c.t c.m (view (d.during now)) (d.date now) (i.idea o.subject) (c.wire e) ∧
    (∀ {B : Type} (facts : W → B), Reason (d.during now) facts →
      ¬ GuidedLife.guides facts c.t c.m (i.idea o.subject) (c.wire e) (d.date now)) ∧
    (twice c old now e ↔ ∃ z j, c.m.uses (z,j) (i.idea o.subject,c.wire e) ∧
      ¬ clear (d.during old) c.t c.m z j) ∧
    ((∀ a, c.t.event (i.idea o.subject) a = i.idea o.subject) →
      Remorse.trace c b can old e → twice c old now e) := by
  obtain ⟨_,late,passive,_,no⟩ := Humility.source c prior current episode.sadness hidden
  exact ⟨late,no,fun _ known guided =>
    passive (GuidedLife.understanding c.ground c.op known guided),
    ⟨fun both => (origins c.ground c.op (d.during old) _ _).2.mp both.2.1,
      fun bad => ⟨episode.earlier,(origins c.ground c.op (d.during old) _ _).2.mpr bad,late⟩⟩,
    fun event remember => ⟨episode.earlier,Remorse.first episode event remember,late⟩⟩

end Ethica.Proofs.IV
