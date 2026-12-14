import Ethica.Proofs.Names

namespace Ethica.Proofs.III.NamesTests

open PartIII Affect ImageOf

inductive Who where
  | guest | member | outsider | observer
  deriving DecidableEq

open Who

def group : Who → Bool
  | guest | member => true
  | outsider | observer => false

/-- The observer can distinguish the visitor's group from their own,
but a third person's appearance is compatible with either. -/
def sight : Who → Option Bool
  | guest => some true
  | observer => some false
  | member | outsider => none

def reading (guess : Bool) : II.Judgment Who (Option Bool) Bool where
  signal := sight
  reality := group
  interpret o := o.getD guess
  supported x := by
    cases x with
    | guest => exact ⟨guest,rfl,rfl⟩
    | observer => exact ⟨observer,rfl,rfl⟩
    | member | outsider =>
      cases guess
      · exact ⟨outsider,rfl,rfl⟩
      · exact ⟨member,rfl,rfl⟩

def distinct : II.Judgment Who Bool Bool :=
  ⟨group,group,id,fun x => ⟨x,rfl,rfl⟩⟩

/-- On day zero the visitor was credited under their group name.
Day one may add a second encounter under another name. -/
def visits (again : Bool) (a : Affect) : Names Who Bool where
  met t x g := (t = 0 ∧ x = guest ∧ g = true) ∨
    (t = 1 ∧ x = outsider ∧ g = false ∧ again = true)
  felt t b := (t = 0 ∨ t = 1 ∧ again = true) ∧ b = a
  cause t x g b := b = a ∧ ((t = 0 ∧ x = guest ∧ g = true) ∨
    (t = 1 ∧ x = outsider ∧ g = false ∧ again = true))

def quiet (_ : Bool) := False

theorem experience (again g : Bool) (a b : Affect) :
    (visits again a).paired 2 g b ↔ (g = true ∨ again = true) ∧ b = a := by
  constructor
  · rintro ⟨_,_,_,⟨_,_,eq⟩|⟨_,_,_,yes⟩,_,same⟩
    · exact ⟨Or.inl eq,same⟩
    · exact ⟨Or.inr yes,same⟩
  · rintro ⟨inGroup,rfl⟩
    by_cases yes : g = true
    · exact ⟨guest,0,by decide,Or.inl ⟨rfl,rfl,yes⟩,Or.inl rfl,rfl⟩
    · have extra := inGroup.resolve_left yes
      exact ⟨outsider,1,by decide,Or.inr ⟨rfl,rfl,Bool.eq_false_iff.mpr yes,extra⟩,
        Or.inr ⟨rfl,extra⟩,rfl⟩

theorem clear (again : Bool) (a : Affect) : ¬ (visits again a).masked 2 quiet a := by
  rintro ⟨_,bad,_⟩
  exact bad

theorem doubt : II.CanDoubt (reading true) member :=
  ⟨false,⟨outsider,rfl,rfl⟩,Bool.false_ne_true⟩

/-- The initial hatred and the response to the class image are
present. An actual member is missed under one supported reading. -/
theorem missed :
    let r := visits false (negative 1)
    let j := reading false
    j.reality member = j.reality guest ∧ ¬ II.Accurate j member ∧
    (r.images j).hate 0 (visitor guest true) ∧
    (r.test j quiet).hate 2 (label true) ∧
    (r.test j quiet).hate 2 (person guest) ∧
    ¬ (r.test j quiet).hate 2 (person member) ∧ ¬ r.reaches j 2 quiet true (negative 1) := by
  intro r j
  have run := classifiedSigns r j (me := observer) (stranger := guest) (a := negative 1)
    (by decide : true ≠ false) (by decide : 0 < 2)
    (Or.inl ⟨rfl,rfl,rfl⟩) ⟨Or.inl rfl,rfl⟩ ⟨rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    (Or.inr Nat.zero_lt_one) quiet
  have general := run.2.2.1 (clear _ _)
  have no : ¬ (r.test j quiet).hate 2 (person member) := by
    intro blame
    obtain ⟨b,pair,_⟩ := (r.attitudes _ _ _ _).2.mp blame
    have hit := ((experience false false _ b).mp pair).1
    exact hit.elim Bool.false_ne_true Bool.false_ne_true
  exact ⟨rfl,Bool.false_ne_true,run.1.2 Nat.zero_lt_one,general.1.2 Nat.zero_lt_one,
    (general.2 guest rfl).2 Nat.zero_lt_one,no,
    fun all => no ((run.2.2.2.2.1 all member rfl).2 Nat.zero_lt_one)⟩

/-- The opposite guess covers all actual members but also an
outsider. There is no change to the encounter or the signals. -/
theorem spillover :
    let r := visits false (negative 1)
    let j := reading true
    j.reality outsider ≠ j.reality guest ∧ II.Accurate j member ∧ II.CanDoubt j member ∧
    r.reaches j 2 quiet true (negative 1) ∧ ¬ r.robust j 2 quiet true (negative 1) ∧
    (r.test j quiet).hate 2 (person outsider) := by
  intro r j
  have run := classifiedSigns r j (me := observer) (stranger := guest) (a := negative 1)
    (by decide : true ≠ false) (by decide : 0 < 2)
    (Or.inl ⟨rfl,rfl,rfl⟩) ⟨Or.inl rfl,rfl⟩ ⟨rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    (Or.inr Nat.zero_lt_one) quiet
  have one (c : Bool) (hit : r.paired 2 c (negative 1)) : c = true :=
    ((experience _ _ _ _).mp hit).1.resolve_right Bool.false_ne_true
  have rule := run.2.2.2.2.2 one
  have accurate (x : Who) (inside : j.reality x = true) : II.Accurate j x := by
    cases x <;> first | rfl | exact (Bool.false_ne_true inside).elim
  have all := rule.1.mpr ⟨clear _ _,accurate⟩
  have blame := (run.2.2.2.2.1 all member rfl).2 Nat.zero_lt_one
  exact ⟨Bool.false_ne_true,rfl,doubt,all,fun ok => (rule.2.1.mp ok).2 member rfl doubt,
    (r.mixedSignal j 2 quiet (x := member) (y := outsider) rfl).2.mp blame⟩

/-- The second encounter lets an initially unrecognized member
evoke the same pain under a different name. The single-name
qualification in the classification criterion matters. -/
theorem anotherName :
    let r := visits true (negative 1)
    let j := reading false
    ¬ II.Accurate j member ∧ r.robust j 2 quiet true (negative 1) ∧
    (r.test j quiet).hate 2 (person member) := by
  intro r j
  have pair (g) : r.paired 2 g (negative 1) :=
    (experience _ _ _ _).mpr ⟨Or.inr rfl,rfl⟩
  have all := (r.robustIff j 2 quiet true (negative 1) (x := guest) rfl).mpr
    ⟨clear _ _,fun _ _ z _ => pair (j.reality z)⟩
  exact ⟨Bool.false_ne_true,all,(r.attitudes _ _ _ _).2.mpr
    ⟨negative 1,pair _,clear _ _,Nat.zero_lt_one⟩⟩

/-- The other name already recalls the pain. Accurate recognition
and recollection then coexist with a failure to assign blame. -/
theorem background :
    let r := visits true (negative 1)
    let bg := fun c => c = false
    II.Accurate distinct member ∧
    (r.images distinct).evokes 2 (person member) (negative 1) ∧
    stirred (r.images distinct).history 2 bg (negative 1) ∧
    ¬ (r.test distinct bg).hate 2 (person member) := by
  intro r bg
  have mask : r.masked 2 bg (negative 1) :=
    ⟨false,rfl,(experience _ _ _ _).mpr ⟨Or.inr rfl,rfl⟩⟩
  refine ⟨rfl,(r.evokes _ _ _ _).mpr ((experience _ _ _ _).mpr ⟨Or.inr rfl,rfl⟩),
    (r.background _ _ _ _).mpr mask,?_⟩
  intro blame
  obtain ⟨b,hit,no,_⟩ := (r.attitudes _ _ _ _).2.mp blame
  have eq : b = negative 1 := ((experience _ _ _ _).mp hit).2
  exact no (eq.symm ▸ mask)

theorem joy :
    let r := visits false (positive 1)
    r.robust distinct 2 quiet true (positive 1) ∧
    (∀ x, (r.test distinct quiet).love 2 (person x) ↔ group x = true) := by
  intro r
  have hit (x : Who) (inside : group x = true) : r.paired 2 (group x) (positive 1) :=
    (experience _ _ _ _).mpr ⟨Or.inl inside,rfl⟩
  refine ⟨(r.robustIff _ _ _ _ _ (x := guest) rfl).mpr
    ⟨clear _ _,fun _ yes z same => hit z (same.symm.trans yes)⟩,?_⟩
  intro x
  rw [(r.attitudes _ _ _ _).1]
  exact ⟨fun ⟨_,stored,_⟩ => ((experience _ _ _ _).mp stored).1.resolve_right Bool.false_ne_true,
    fun yes => ⟨positive 1,hit _ yes,clear _ _,Nat.zero_lt_one⟩⟩

end Ethica.Proofs.III.NamesTests
