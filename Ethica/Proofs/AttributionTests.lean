import Ethica.Proofs.NecessityTests

namespace Ethica.Proofs.III.CreditTests

open I I.Witness V PartIII Affect

/-- The agent 2 acts by producing event 3. The four causes of
this event in the Part I witness will index four portions. -/
def parts : List Nat := [0,2,4,6]

def scene (joy : Bool) (give : Nat → Nat → Prop) : Context Nat Nat Nat where
  joy t := joy = true ∧ t ∈ parts
  sadness t := joy = false ∧ t ∈ parts
  withIdea := give
  presents := Eq

variable (joy : Bool)

def single := scene joy (fun _ p => p = 2)
def splitCredit (overlap : Bool) := scene joy (fun t p => p = t ∨ (overlap = true ∧ p = 2))

theorem feels (give : Nat → Nat → Prop) (t) :
    t ∈ parts ↔ (scene joy give).feeling joy t := by
  cases joy <;> simp [scene,Context.feeling]

theorem names (give : Nat → Nat → Prop) (t y) :
    (scene joy give).cause y t ↔ give t y := by
  simp [scene,Context.cause]

abbrev picture := ActImage.atAction 2 order.history true 3

theorem drivers (y) : picture.action y ↔ y ∈ parts := by
  change I.Determines order.history true y 2 3 ↔ _
  simp [I.Determines,Order.history,order,frame,parts]
  omega

theorem compelled : picture.compelled 2 := ⟨4,by decide,(drivers 4).mpr (by decide)⟩

theorem initial : (simpleImage 2).Represents 2 (single joy) joy where
  covered t _ := ⟨2,(names joy _ _ _).mpr rfl⟩
  names y := by
    simp only [single,names,← feels,simpleImage]
    exact ⟨fun ⟨_,_,eq⟩ => Or.inl eq,
      fun yes => ⟨2,by decide,yes.elim id id⟩⟩

theorem explained (overlap : Bool) :
    picture.Represents 2 (splitCredit joy overlap) joy where
  covered t _ := ⟨t,(names joy _ _ _).mpr (Or.inl rfl)⟩
  names y := by
    simp only [splitCredit,names,← feels,drivers]
    constructor
    · rintro ⟨t,mem,rfl|both⟩
      · exact Or.inr mem
      · exact Or.inl both.2
    · rintro (rfl | mem)
      · exact ⟨2,by decide,Or.inl rfl⟩
      · exact ⟨y,mem,Or.inl rfl⟩

theorem sole : ActImage.exclusive (splitCredit joy false) joy := by
  intro t _ u v left right
  simp [splitCredit,names] at left right
  exact left.trans right.symm

/-- Naming every other determinant need not take any part away.
This is a countermodel to the inference from joint causation alone. -/
theorem shared :
    picture.compelled 2 ∧ picture.Represents 2 (splitCredit joy true) joy ∧
    (∀ t, (splitCredit joy true).attachment 2 joy t ↔ (single joy).attachment 2 joy t) ∧
    ¬ properPart ((splitCredit joy true).attachment 2 joy) ((single joy).attachment 2 joy) := by
  have same (t) : (splitCredit joy true).attachment 2 joy t ↔ (single joy).attachment 2 joy t := by
    simp [Context.attachmentIff,splitCredit,single,names,← feels]
  exact ⟨compelled,explained joy true,same,fun ⟨_,t,old,no⟩ => no ((same t).mpr old)⟩

theorem transfer :
    properPart ((splitCredit joy false).attachment 2 joy) ((single joy).attachment 2 joy) ∧
    (splitCredit joy false).attachment 2 joy 2 := by
  have result := dividedAgency (single joy) (splitCredit joy false) 2 joy (fun _ => Iff.rfl)
    _ _ (initial joy) (explained joy false) ⟨fun _ eq => eq,fun _ eq => eq⟩ compelled
  exact ⟨result.2.2.2 (sole joy),((splitCredit joy false).attachmentIff _ _ _).mpr
    ⟨(feels joy _ _).mp (by decide),(names joy _ _ _).mpr (Or.inl rfl)⟩⟩

/-- If a measure ignores the transferred portions it detects
no reduction, despite strict loss in the order of parts. -/
theorem insensitive :
    ∃ weight : Nat → Nat, weight 2 = 1 ∧
      amount weight ((single joy).attachment 2 joy) parts =
      amount weight ((splitCredit joy false).attachment 2 joy) parts ∧
      properPart ((splitCredit joy false).attachment 2 joy) ((single joy).attachment 2 joy) := by
  let weight (t : Nat) := if t = 2 then 1 else 0
  have moves (t) (_ : (single joy).feeling joy t) :
      (splitCredit joy false).cause 2 t ↔ (single joy).cause 2 t ∧ ¬ t ≠ 2 := by
    simp [splitCredit,single,names,eq_comm]
  obtain ⟨balance,strict⟩ := ((p48 (single joy) (splitCredit joy false) 2 joy
    (fun _ => Iff.rfl)).2.2.2 (· ≠ 2) moves).2.2.2 weight parts
  refine ⟨weight,rfl,?_,(transfer joy).1⟩
  have no : ¬ ∃ t ∈ parts, ((single joy).attachment 2 joy t ∧ t ≠ 2) ∧ 0 < weight t := by
    rintro ⟨t,_,⟨_,ne⟩,pos⟩
    simp [weight,ne] at pos
  have weak := mt strict.mp no
  omega

/-- For the very same adequate prediction in V.6, compare two
assignments of causes. One loses three shares, the other loses none. -/
theorem understood :
    Eases order.history true 2 3 ∧
    (∀ overlap, picture.Represents 2 (splitCredit joy overlap) joy) ∧
    ∀ a : Affect, seeks a ∨ avoids a →
      force a [2] < force a parts ∧
      ¬ force a (parts.filter (fun _ => true)) < force a parts := by
  obtain ⟨_,_,_,_,_,_,_,explain⟩ := V.p6 ground production order consistent.2.1
    presentation scope origin calendar RemedyTests.thing RemedyTests.indistinct (fun _ => ⟨false,rfl⟩)
  have rule : Eases order.history true 2 3 :=
    ((explain true (II.Tests.finiteAbove (by decide))).1 true).2
  refine ⟨rule,explained joy,?_⟩
  intro a felt
  have credit (t) (_ : t ∈ parts) :
      decide (t = 2) = true ↔ (splitCredit joy false).cause 2 t := by
    simp [splitCredit,names,eq_comm]
  have strict := (rule a felt (single joy) (splitCredit joy false) joy (fun _ => Iff.rfl)
    (initial joy) (explained joy false) parts (feels joy _) _ credit).2 (sole joy)
  have joint (t) (_ : t ∈ parts) : true = true ↔ (splitCredit joy true).cause 2 t := by
    simp [splitCredit,names]
  refine ⟨strict,?_⟩
  intro smaller
  obtain ⟨_,u,_,_,_,_,out⟩ := (rule a felt (single joy) (splitCredit joy true) joy
    (fun _ => Iff.rfl) (initial joy) (explained joy true) parts (feels joy _) (fun _ => true)
      joint).1.mp smaller
  exact out ((names joy _ _ _).mpr (Or.inr ⟨rfl,rfl⟩))

end Ethica.Proofs.III.CreditTests
