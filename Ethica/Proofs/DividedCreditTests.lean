import Ethica.Proofs.AttributionTests
import Ethica.Proofs.DividedCredit

namespace Ethica.Proofs.III.DividedCreditTests

open V CreditTests

variable (joy : Bool)

def alone : Division (single joy) joy where
  units _ := [2,2]
  support := by intro t _ x; simp [single,names]

def paired : Division (splitCredit joy true) joy where
  units t := [2,t]
  support := by intro t _ x; simp [splitCredit,names,or_comm]

def expanded : Division (splitCredit joy true) joy where
  units t := [t,2,2]
  support := by intro t _ x; simp [splitCredit,names,or_comm]

def weighted : Division (splitCredit joy true) joy where
  units t := [2,t,t]
  support := by intro t _ x; simp [splitCredit,names,or_comm]

/-- The same image that defeated strict inclusion in CreditTests.shared
gives strict loss for either sign when each part has two credits. -/
theorem retainedLoss :
    (∀ t, (splitCredit joy true).attachment 2 joy t ↔ (single joy).attachment 2 joy t) ∧
    ¬ properPart ((splitCredit joy true).attachment 2 joy) ((single joy).attachment 2 joy) ∧
    (paired joy).strength 2 parts < (alone joy).strength 2 parts := by
  exact ⟨(shared joy).2.2.1,(shared joy).2.2.2,
    (alone joy).strict (paired joy) 2 (fun _ => Iff.rfl) (initial joy) (explained joy true)
      ⟨fun _ eq => eq,fun _ eq => eq⟩ compelled (fun _ _ => rfl) parts
      (fun t => (feels joy _ t).mpr)⟩

private theorem full (t) : (single joy).attachment 2 joy t ↔ t ∈ parts := by
  simp [single,Context.attachmentIff,names,← feels]

private theorem joint (t) : (splitCredit joy true).attachment 2 joy t ↔ t ∈ parts :=
  ((shared joy).2.2.1 t).trans (full joy t)

/-- The same four parts and the same joint causes. With a larger
budget the agent can gain. Even a known budget of three per part
does not uniquely determine the agent's resulting strength. -/
theorem amounts :
    (alone joy).strength 2 parts = 8 ∧
    (paired joy).strength 2 parts = 5 ∧
    (expanded joy).strength 2 parts = 9 ∧
    (weighted joy).strength 2 parts = 6 := by
  simp [Division.strength,amount,full,joint,parts,Division.share,alone,paired,expanded,weighted]

theorem reversal :
    picture.compelled 2 ∧ picture.Represents 2 (splitCredit joy true) joy ∧
    (∀ t, ((expanded joy).units t).length = ((weighted joy).units t).length) ∧
    (weighted joy).strength 2 parts < (alone joy).strength 2 parts ∧
    (alone joy).strength 2 parts < (expanded joy).strength 2 parts := by
  obtain ⟨a,_,e,w⟩ := amounts joy
  exact ⟨compelled,explained joy true,fun _ => rfl,by omega,by omega⟩

/-- Move a unit from part 2 to part 4 while keeping all causes.
The per-part comparison no longer applies. -/
def shifted : Division (splitCredit joy true) joy where
  units t := if t = 2 then [2] else if t = 4 then [2,t,t] else [2,t]
  support := by
    intro t _ x
    split
    · subst t; simp [splitCredit,names]
    · split <;> simp [splitCredit,names,or_comm]

theorem redistributed :
    ((shifted joy).units 4).length > ((alone joy).units 4).length ∧
    (shifted joy).total parts = (alone joy).total parts ∧
    (shifted joy).strength 2 parts < (alone joy).strength 2 parts := by
  have fixed : (shifted joy).total parts = (alone joy).total parts := by
    simp [Division.total,amount,parts,shifted,alone,splitCredit,single,← feels]
  exact ⟨by change 3 > 2; decide,fixed,
    (alone joy).strictTotal (shifted joy) 2 (fun _ => Iff.rfl) (initial joy) (explained joy true)
      ⟨fun _ eq => eq,fun _ eq => eq⟩ compelled parts (fun t => (feels joy _ t).mpr) fixed⟩

/-- Sampling just part 2 misses all three distinct determinants. -/
theorem missed :
    (paired joy).strength 2 [2] = (alone joy).strength 2 [2] ∧
    (paired joy).strength 2 [2] = 2 := by
  simp [Division.strength,amount,full,joint,parts,Division.share,alone,paired]

end Ethica.Proofs.III.DividedCreditTests
