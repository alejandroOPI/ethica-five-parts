import Ethica.Proofs.BodilyKinds
import Ethica.Proofs.DeterminationTests
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.III.BodilyKindsTests

open I DeterminationTests CapacityTests PartIII Affect

def viewer (b : Bool) : Nat := if b then 10 else 1
def source (x : Bool) : Nat := if x then 7 else 4
def visit (b x : Bool) : Nat := (if b then 8 else 2) + (if x then 3 else 0)
def mark (t : Bool) : Nat := if t then 16 else 13

/-- The four contacts take place in one frame. Both sources
involve 13. Only source 7 involves 16. -/
def links (y z : Nat) :=
  (∃ b x, z = visit b x ∧ (y = viewer b ∨ y = source x)) ∨
    (z = 4 ∧ y = 13) ∨ (z = 7 ∧ (y = 13 ∨ y = 16))

def shared : II.Ideas (network links) := { ideas links with
  aspect := fun n => if n % 3 = 1 then 1 else 0
  thinking := by
    intro x
    change (if (3*x+3) % 3 = 1 then 1 else 0) = 0
    split <;> omega }

def personAt (b x active : Bool) : II.Mind shared where
  subject := viewer b
  body := viewer b
  now := true
  event z e := (z = viewer b ∧ active = true ∧ e = visit b x) ∨ (z ≠ viewer b ∧ e = 1)
  sees y := active = true ∧ y = shared.idea (visit b x)
  act y := y = shared.idea (viewer b)
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  a3 := by
    rintro _ rfl ne
    exact (ne (by rw [shared.faithful])).elim
  focus := by
    intro z eq
    exact (shared.faithful z).symm.trans ((congrArg shared.object eq).trans (shared.faithful _))
  transient := ⟨false,by cases b <;> change ¬ (_ = 0 ∨ false = true) <;> decide⟩
  localize := by
    rintro _ (⟨_,on,rfl⟩|⟨bad,_⟩) _
    · exact ⟨on,rfl⟩
    · exact (bad rfl).elim
  occurrence _ _ _ := Or.inr rfl
  discriminate := by
    intro z other
    refine ⟨1,Or.inr ⟨other,rfl⟩,fun seen => ?_⟩
    have ne : 1 ≠ visit b x := by cases b <;> cases x <;> decide
    exact ne ((shared.faithful 1).symm.trans
      ((congrArg shared.object seen.2).trans (shared.faithful _)))
  extended := by cases b <;> rfl

def scaleFor (b x : Bool) : Measures Bool where
  Entity := Nat
  Attribute := Nat
  State := Bool
  frame := network links
  ground := laws links
  ideas := shared
  observer := personAt b x
  reports := by
    rintro _ _ ⟨on,rfl⟩
    rw [shared.faithful]
    exact ⟨Or.inl ⟨rfl,on,rfl⟩,rfl⟩
  events active := if active then 1 else 0
  thoughts active := if active then 1 else 0
  countBody := by
    rintro (_|_)
    · exact empty (by rintro _ (⟨_,bad,_⟩|⟨bad,_⟩); cases bad; exact bad rfl)
    · exact single (visit b x) (Or.inl ⟨rfl,rfl,rfl⟩)
        (by rintro _ (⟨_,_,eq⟩|⟨bad,_⟩); exact eq; exact (bad rfl).elim)
  countMind := by
    rintro (_|_)
    · exact empty (fun _ h => Bool.false_ne_true h.1)
    · exact single (shared.idea (visit b x)) ⟨rfl,rfl⟩ (fun _ h => h.2)
  physical := id
  mental := id
  bodyScale _ _ := id
  mindScale _ _ := id

noncomputable section

open Classical in
def body (b x rise : Bool) : Disposition Unit where
  State := Bool
  a := scaleFor b x
  state f := if f () then rise else !rise
  fixed _ _ := rfl

def scene (alt b x t : Bool) : Display where
  Cue := Unit
  own := body b x (if alt && t then b else true)
  depicted := body b x true
  viewer := personAt b x true
  sameBody _ := rfl
  other := source x
  external := by change source x ≠ viewer b; cases x <;> cases b <;> decide
  event := visit b x
  occurs := Or.inl ⟨rfl,rfl,rfl⟩
  affects v o e := (network links).cause v e ∧ (network links).cause o e
  physical := by rintro _ _ _ h _ (rfl|rfl); exact h.1; exact h.2
  contact := by
    have nz : visit b x ≠ 0 := by cases b <;> cases x <;> decide
    exact ⟨Or.inr ⟨nz,Or.inl ⟨b,x,rfl,Or.inl rfl⟩⟩,
      Or.inr ⟨nz,Or.inl ⟨b,x,rfl,Or.inr rfl⟩⟩⟩
  record n e := n = 0 ∧ e = visit b x
  excluded _ _ := False
  time := 0
  entry := ⟨rfl,rfl⟩
  clear := id
  mark _ := .inl (mark t)
  inhibited _ := alt = false ∧ t = true ∧ b = false

/-- The distinctive mark can occur only along a path through
the second source or its two contacts. -/
theorem route {z y : Nat} (h : Involves (network links) z y) :
    y = 16 → z = 16 ∨ z = 7 ∨ z = 5 ∨ z = 11 := by
  induction h with
  | self => exact fun eq => Or.inl eq
  | via step _ ih =>
    intro eq
    have next := ih eq
    change _ = 0 ∨ (_ ≠ 0 ∧ links _ _) at step
    rcases step with zero|⟨_,⟨i,j,atVisit,name⟩|⟨_,common⟩|⟨endAt,_⟩⟩
    · omega
    · cases i <;> cases j <;> simp [viewer,source,visit] at name atVisit <;> omega
    · omega
    · exact Or.inr (Or.inl endAt)

def feature (x t : Bool) := t = false ∨ x = true
def power (b t up : Bool) := (t = false ∨ b = true) ∧ up = true
def otherPower (b t up : Bool) := up = (if t then b else true)

theorem shown (alt b x t : Bool) : (scene alt b x t).shown () ↔ feature x t := by
  change Involves (network links) (source x) (mark t) ↔ _
  constructor
  · intro path
    cases t
    · exact Or.inl rfl
    cases x
    · have no := route path rfl
      change 4 = 16 ∨ 4 = 7 ∨ 4 = 5 ∨ 4 = 11 at no
      omega
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · cases x
      · exact .via (Or.inr ⟨by decide,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩) (.self _)
      · exact .via (Or.inr ⟨by decide,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩) (.self _)
    · cases t
      · exact .via (Or.inr ⟨by decide,Or.inr (Or.inr ⟨rfl,Or.inl rfl⟩)⟩) (.self _)
      · exact .via (Or.inr ⟨by decide,Or.inr (Or.inr ⟨rfl,Or.inr rfl⟩)⟩) (.self _)

def probe (alt b x t : Bool) : ProbeTrial where
  d := scene alt b x t
  cue := ()
  isolated := by rintro _ _; exact Subsingleton.elim (α := Unit) _ _
  specific := by
    intro actual
    apply (shown alt b x t).mpr
    cases t
    · exact Or.inl rfl
    cases x
    · change Involves (network links) (visit b false) 16 at actual
      have bad := route actual rfl
      cases b <;> simp [visit] at bad
    · exact Or.inr rfl

theorem strength (alt b x t up : Bool) :
    (probe alt b x t).capacity up ↔ (if alt then otherPower else power) b t up := by
  simp only [ProbeTrial.capacity,probe,scene,Disposition.number,body,scaleFor,
    ite_true,ite_false]
  cases alt <;> cases b <;> cases t <;> cases up <;> simp [power,otherPower]

def series : Encounters Bool Bool Bool where
  trial := probe false
  mark := feature
  power := power
  sameMark := shown false
  samePower := strength false

def conflict : Encounters Bool Bool Bool where
  trial := probe true
  mark := feature
  power := otherPower
  sameMark := shown true
  samePower := strength true

/-- The mark shared by the two sources always gives one unit of
joy. The other mark gives no response for the inhibited recipient. -/
theorem readings (b x t : Bool) :
    (series.trial b x t).d.response =
      if t = false ∨ (x = true ∧ b = true) then positive 1 else positive 0 := by
  let d := scene false b x t
  have signal : d.received () ↔ t = false ∨ (x = true ∧ b = true) := by
    have eq : d.received () ↔ d.shown () ∧ ¬ d.inhibited () :=
      ⟨fun h => ⟨(probe false b x t).specific h.2.1,h.2.2⟩,fun h =>
        ⟨d.presentation.1,d.presentation.2 _ h.1,h.2⟩⟩
    rw [eq,shown]
    change (feature x t ∧ ¬ (false = false ∧ t = true ∧ b = false)) ↔ _
    cases t <;> cases b <;> simp [feature]
  change (body b x true).change d.received = _
  by_cases yes : t = false ∨ x = true ∧ b = true
  · have hit := signal.mpr yes
    rw [ite_eq_left yes]
    simp only [Disposition.change,body,hit,ite_true,ite_false]
    rfl
  · have no := mt signal.mp yes
    rw [ite_eq_right yes]
    simp only [Disposition.change,body,no,ite_false]
    rfl

theorem missed :
    series.mark false ≠ series.mark true ∧ series.power false ≠ series.power true ∧
    series.feeling false false = series.feeling false true ∧
    series.feeling false false = series.feeling true false := by
  refine ⟨fun eq => ?_,fun eq => ?_,(series.objects _ _ _).mpr ?_,(series.people _ _ _).mpr ?_⟩
  · have same := congrFun eq true
    simp [series,feature] at same
  · have same := congrFun (congrFun eq true) true
    simp [series,power] at same
  · rintro (_|_) ⟨up,h⟩
    · simp [series,feature]
    · simp [series,power] at h
  · rintro (_|_) h
    · funext up; simp [series,power]
    · simp [series,feature] at h

theorem distinguishSources (b : Bool) :
    Matching series.mark (series.feeling b) ↔ b = true := by
  constructor
  · intro ok
    cases b
    · exact (missed.1 ((ok _ _).mp missed.2.2.1)).elim
    · rfl
  · rintro rfl
    apply (classifiedObjects series true).2.mpr
    rintro (_|_) (_|_) diff <;> first | exact (diff rfl).elim |
      exact ⟨true,⟨true,Or.inr rfl,rfl⟩,by simp [series,feature]⟩

theorem distinguishPeople (x : Bool) :
    Matching series.power (fun b => series.feeling b x) ↔ x = true := by
  constructor
  · intro ok
    cases x
    · exact (missed.2.1 ((ok _ _).mp missed.2.2.2)).elim
    · rfl
  · rintro rfl
    apply (classifiedPeople series true).2.mpr
    intro b c diff
    refine ⟨true,Or.inr rfl,fun same => diff ?_⟩
    funext t
    cases t
    · funext up; simp [series,power]
    · exact same

theorem opposed :
    (∀ b x, conflict.feeling b x false true) ∧
    conflict.feeling false true true false ∧ conflict.feeling true true true true ∧
    ¬ conflict.feeling false false true false := by
  simp [conflict.sign,show conflict.mark = feature from rfl,
    show conflict.power = otherPower from rfl,feature,otherPower]

end
end Ethica.Proofs.III.BodilyKindsTests
