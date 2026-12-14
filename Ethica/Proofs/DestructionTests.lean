import Ethica.Proofs.Destruction
import Ethica.Proofs.HistoryTests

namespace Ethica.Proofs.III.DestructionTests

open I I.HistoryTests I.LimitTests II PartIII

def calendar : Scope (model false) Bool where
  present x w t := x ≤ 1 ∨ t = false ∨ w = true
  direct _ _ := False
  via y x := 2 ≤ x ∧ y = x+1

def nature (x : Nat) (w : Bool) := if x < 4 then false else w

theorem loss : Loss calendar 2 false false true := by simp [Loss,calendar]

theorem longer : OpenDuration calendar nature 2 false true :=
  fun _ _ => ⟨true,rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩

theorem record : RecordsLife calendar (line false) (copy false) 2 true 0 True := by
  intro w
  rw [I.HistoryTests.read]
  simp [report,calendar]

theorem exits : ¬ LocalDescent nature (line false) (copy false) (· < 4) 2 0 := by
  rintro ⟨_,_,_,a,start,steps⟩
  have one : (a 1).1 = (a 0).1+1 := (steps 0).2.1.2.1
  have two : (a 2).1 = (a 1).1+1 := (steps 1).2.1.2.1
  have bound : (a 2).1 < 4 := (steps 2).1
  rw [start] at one
  simp only at one
  omega

theorem external :
    ∃ v y j, nature 2 false = nature 2 v ∧ calendar.present 2 v false ∧ calendar.present 2 v true ∧
      Enters (f := model false) (· < 4) 2 y ∧ Varies (line false) (copy false) false v (y,j) ∧
      PartII.Path (model false).cause y 2 :=
  traceLoss calendar nature (foundation false) product (operation false) (by decide)
    record longer exits loss

/-- Include the whole causal tail in the individual. All outsiders
now give identical answers, with the same laws and the same loss. -/
theorem internalDrift :
    LocalDescent nature (line false) (copy false) (2 ≤ ·) 2 0 ∧
    ¬ ∃ y j, Enters (f := model false) (2 ≤ ·) 2 y ∧
      Varies (line false) (copy false) false true (y,j) ∧ PartII.Path (model false).cause y 2 := by
  have cases := originOfLoss calendar nature (foundation false) product (operation false)
    (inside := (2 ≤ ·)) (by decide) record loss (v := true) rfl (Or.inr (Or.inr rfl))
  suffices no : ¬ ∃ y j, Enters (f := model false) (2 ≤ ·) 2 y ∧
      Varies (line false) (copy false) false true (y,j) ∧ PartII.Path (model false).cause y 2 from
    ⟨cases.resolve_right no,no⟩
  rintro ⟨y,j,⟨out,_⟩,varies,_⟩
  have fixed : report false false y = report false true y := by
    funext k
    simp [report,out]
  apply varies
  intro z
  simp only [Readout,line,copy,fixed]

/-- 2 belongs essentially to 3. A destructive capacity is recorded
for 2 alone, although both cease at the same time. -/
def scene : World Nat where
  internalTo x z := x = z ∨ (x = 2 ∧ z = 3)
  canDestroy y x := y = 4 ∧ x = 2
  expressesPower _ := True
  resists _ _ := False

def joint : Scope (model false) Bool := { calendar with
  present := fun x w t => (x ≠ 2 ∧ x ≠ 3) ∨ t = false ∨ w = true }

theorem constitution : ConstitutionAt joint nature scene false true where
  continues := by
    intro z w _
    by_cases h : z < 4
    · exact ⟨true,by simp [nature,h],Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)⟩
    exact ⟨w,rfl,Or.inr (Or.inl rfl),Or.inl ⟨by omega,by omega⟩⟩
  essential := by
    rintro x z (rfl | ⟨rfl,rfl⟩) w t <;> simp [joint]
  shared := by
    rintro x z (rfl | ⟨rfl,rfl⟩) w v same
    · exact same
    · rfl
  fatal := by
    rintro y x ⟨rfl,rfl⟩
    refine ⟨false,by simp [Loss,joint],?_⟩
    intro v _ _ facts
    have eq : false = v := facts 4 rfl
    simp [← eq,joint]

theorem separation :
    E3P5 scene ∧ ¬ DestructionLifts scene ∧ StructuralOpposition scene ∧
      ¬ ActiveStriving scene ∧ ¬ OppositionImpliesResistance scene := by
  obtain ⟨opposed,iff⟩ := structuralAt joint nature (foundation false) product constitution
    (fun _ _ _ _ => trivial)
  have no : ¬ ActiveStriving scene := fun active => (active 2).2 4 ⟨rfl,rfl⟩
  exact ⟨essentialContraries joint nature constitution,
    fun lift => (by have h : 3 = (2 : Nat) := (lift 4 2 3 (Or.inr ⟨rfl,rfl⟩) ⟨rfl,rfl⟩).2; omega),
    opposed,no,fun bridge => no (iff.mpr bridge)⟩

end Ethica.Proofs.III.DestructionTests
