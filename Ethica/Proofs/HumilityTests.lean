import Ethica.Proofs.Humility
import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.IV.HumilityTests

open I II III III.PowerVariation III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.OriginOfAction III.ActiveJoy III.FeltIncapacity III.PursuingImages
open III.ActualEssence III.ActiveLimitTests
open III.HelpfulImageTests (World Scene ground ideas)
open III.SupportForImagesTests (group other)
open Humility

/-- Stop sending the second answer to the partner. The mechanism
still consults both inputs. Every required link retains a route. -/
def send : Output Nat Bool Prop := fun x k _ => if k then some (other x) else none

def limited : Circuit d account panel :=
  { circuit with
    out := send
    via := fun e key => ⟨(circuit.via e key).1,fun _ => rfl⟩
    law := { circuit.law with
      register := fun y link => by
        obtain ⟨k,route⟩ := circuit.law.register y link
        exact ⟨true,fun v => route v⟩ } }

private theorem valid (n) : limited.Trial n :=
  ⟨(good n).power,(good n).event,(good n).within,(good n).readable,(good n).standBy,(good n).sole⟩

private theorem absent : ∀ e, ¬ body d account panel 1 e :=
  fun e hit => (by decide : (1:Nat) ≠ 0) ((liveIff 1 e).mp hit).2

private theorem unable : inability limited 1 6 :=
  (inabilityIff limited (valid 1) rfl).mpr (absent _)

private theorem aim : pursuit d limited.q limited.t limited.m limited.out
    (fun z (_ : Unit) => z = 4) 4 0 := by
  have via := limited.via 6 rfl
  have live := (((limited.callsIff (valid 0) (valid 1) (b := false) (a := 6) rfl).mpr
    ⟨(liveIff 0 6).mpr ⟨rfl,rfl⟩,absent 6⟩).1 _ rfl).1.1
  exact fun _ _ => ⟨4,four 0,rfl,_,_,via,.inl rfl,via.1.2,live⟩

theorem whole : Profiles.Settled (view (d.during 1)) (Humility.power limited) (d.date 1) := by
  have same := (source limited (valid 0) (valid 1) (e := 6) loss (ways 1)).2.2.2.1
  apply (AwareEffort.profileIff limited.ground limited.op _ _).mpr
  intro v eq y k _ key
  change Bool at k
  cases k
  · cases key <;> contradiction
  exact same v eq

theorem restrained :
    inability limited 1 6 ∧ moreWays (mind d account panel 1) (mind d account panel 0) ∧
    clear (d.during 1) history rule 11 true ∧ passion (d.during 1) history rule 11 true ∧
    ¬ OwnLaws.byNature history rule (Humility.power limited) (d.date 1) 11 true ∧
    ¬ ConsequentIdeas.Reason (d.during 1) (OriginOfAction.account history rule 11 true) := by
  have link : engaged limited (fun z (_ : Unit) => z = 4) () 0 6 := by
    rintro _ _ rfl
    exact ⟨rfl,⟨.inl rfl,.inr (.inr ⟨rfl,rfl⟩)⟩,by
      simp [HelpfulImageTests.edge,ideas]⟩
  obtain ⟨sad,_,_,_,yes,passive,_,off,_,notOwn⟩ :=
    humblePassion limited (valid 0) (valid 1) rfl aim rfl link unable
      (CapacityTests.empty absent) (fun y hit => (absent y hit).elim) (ways 1)
  exact ⟨unable,sad,yes,passive,notOwn whole,off⟩

private theorem reports (x k w) : value history rule x k w = answer w x k :=
  (readIff ground op w x k _).mp ⟨_,rfl,rfl⟩

/-- Restore the unobserved second line. The entire profile now
detects that this is idle recall. Without changing the report
or the loss it can settle both inputs, though the agent cannot. -/
theorem extraLine :
    inability circuit 1 6 ∧
    passion (d.during 1) history rule 11 true ∧
    ¬ Profiles.Settled (view (d.during 1)) (Humility.power circuit) (d.date 1) ∧
    OwnLaws.byNature history rule (Humility.power circuit) (d.date 1) 11 true := by
  obtain ⟨seen,passive,off,_⟩ := source circuit (good 0) (good 1) (e := 6) loss (ways 1)
  have own : OwnLaws.byNature history rule (Humility.power circuit) (d.date 1) 11 true := by
    apply (OwnLaws.criterion ground op).mpr
    intro v same
    have second : Humility.power circuit (d.date 1) 14 false True :=
      ⟨11,rfl,(circuit.via 6 rfl).1,rfl,_,rfl,
        eq_true (show answer (d.date 1) 11 false from ⟨.inl rfl,rfl⟩)⟩
    rw [same] at second
    obtain ⟨_,rfl,_,_,read⟩ := second
    have hit : answer v 11 false :=
      (reports 11 false v).mp (((readIff ground op _ _ _ _).mp read).mpr trivial)
    have idle : v.2 = Scene.idle := hit.2
    apply (accountIff ground op).mpr
    intro z k _ val
    rw [readIff ground op,readIff ground op,reports,reports]
    simp [answer,d,idle]
  exact ⟨seen,passive,fun settled => (Humility.reason circuit off _ settled).1 own,own⟩

/-- Vary the view instead. The clear negative answer and the
loss are unchanged. With the full circumstances available the
negative judgment itself now passes IV.D8's local test. -/
theorem detailed :
    inability Detail.precise 1 6 ∧
    moreWays (mind Detail.full account panel 1) (mind Detail.full account panel 0) ∧
    OwnLaws.byNature history rule (view (Detail.full.during 1)) (d.date 1) 11 true ∧
    ¬ ActiveLimit.alternatives Detail.precise 1 6 ∧
    ¬ value history rule 11 true (d.date 1) := by
  obtain ⟨sad,_,_,_,_,_,active,_,no⟩ := Detail.paired
  have seen := (inabilityIff Detail.precise (Detail.ok 1) (a := 6) rfl).mpr (absent 6)
  obtain ⟨_,_,_,_,_,denied⟩ := Humility.measured Detail.precise seen
  exact ⟨seen,sad,OwnLaws.fromAction ground op (fun _ => id) active,no,denied⟩

end Ethica.Proofs.IV.HumilityTests
