import Ethica.Proofs.PassionKinds
import Ethica.Proofs.ConsequenceTests

namespace Ethica.Proofs.III.PassionKindsTests

open PartII PartIII PassionKinds ConsequenceTests

abbrev Trial := II.Encounter Pair Unit

def mix (u v : Pair) := (u.1 != v.1,u.2 != v.2)

def channel : II.Channel Pair Unit Pair where
  mix := mix
  left := (false,false)
  right := (true,true)
  different := by decide
  symmetric := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  seed := ()

def scene (b v : Pair) : Trial := ⟨b,v,(),1,1⟩

theorem zero (x : Pair) : mix (false,false) x = x := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> rfl

def reading : II.Judgment Trial Pair Pair where
  signal := II.observe channel
  reality := II.Encounter.other
  interpret := id
  supported s := ⟨scene (false,false) (II.observe channel s),
    (zero _).symm,rfl⟩

def feature (y : Nat) (v : Pair) := if y = 12 then v.1 else v.2

/-- Source 9 gives the external profile. Source 18 gives the
recipient's profile. In isolation read the external trait, in a
joint trial read the mismatch of the two traits. -/
def response : Response model Trial Pair Bool where
  input z s := if z = 9 then s.other else s.body
  answer u y k := emits y ∧ ∃ v, u 9 v ∧
    ((¬ ∃ b, u 18 b) ∧ feature y v = k ∨
      ∃ b, u 18 b ∧ feature y (mix b v) = k)
  localInputs := by
    intro u v y same
    by_cases hit : emits y
    · have ne : y ≠ 0 := by unfold emits at hit; omega
      rw [same 9 (Or.inr ⟨ne,Or.inl rfl,hit⟩),same 18 (Or.inr ⟨ne,Or.inr rfl,hit⟩)]
    · simp [hit]

theorem singleOutput (y : Nat) (v : Pair) (k : Bool) :
    PassionKinds.contribution response 9 y v k ↔ emits y ∧ feature y v = k := by
  constructor
  · rintro ⟨hit,w,⟨_,eq⟩,⟨_,yes⟩|⟨_,⟨bad,_⟩,_⟩⟩
    · exact ⟨hit,eq.symm ▸ yes⟩
    · cases bad
  · rintro ⟨hit,eq⟩
    exact ⟨hit,v,⟨rfl,rfl⟩,Or.inl ⟨fun ⟨_,⟨bad,_⟩⟩ => (by cases bad),eq⟩⟩

theorem jointOutput (y : Nat) (s : Trial) (k : Bool) :
    response.jointResult y s k ↔ emits y ∧ feature y (II.observe channel s) = k := by
  constructor
  · rintro ⟨hit,w,eq,⟨no,_⟩|⟨b,own,yes⟩⟩
    · exact (no ⟨_,rfl⟩).elim
    · change s.other = w at eq
      change s.body = b at own
      subst w b
      exact ⟨hit,yes⟩
  · rintro ⟨hit,eq⟩
    exact ⟨hit,_,rfl,Or.inr ⟨_,rfl,eq⟩⟩

theorem power : I.ReadsPower product viewer.sees response.probe := by
  intro _ _ u v left right agree _ _
  let s := scene (false,false) (false,false)
  have test (w : Nat → Prop) (only : ∀ z, w z → viewer.sees z) :
      response.probe w 12 (s,false) ↔ w 9 := by
    constructor
    · exact fun ⟨_,_,⟨yes,_⟩,_⟩ => yes
    · intro yes
      refine ⟨Or.inl rfl,_,⟨yes,rfl⟩,Or.inl ⟨?_,rfl⟩⟩
      exact fun ⟨_,⟨bad,_⟩⟩ => (by decide : 18 ≠ 9) (only _ bad)
  have same := (test u left).symm.trans ((agree _ _).trans (test v right))
  have eq : u = v := by
    funext z
    by_cases heldHere : z = 9
    · subst z; exact propext same
    · exact propext (iff_of_false (fun h => heldHere (left _ h)) (fun h => heldHere (right _ h)))
  rw [eq]

theorem produced (y : Nat) : response.produces 9 y ↔ emits y := by
  constructor
  · rintro ⟨⟨s,k⟩,diff⟩
    exact Classical.byContradiction fun no => diff (by simp [Response.probe,response,no])
  · intro hit
    let s := scene (false,false) (false,false)
    refine ⟨(s,feature y s.other),fun same => ?_⟩
    have one := (response.singleton 9 y s (feature y s.other)).mpr ((singleOutput y s.other _).mpr ⟨hit,rfl⟩)
    obtain ⟨_,_,⟨bad,_⟩,_⟩ := same.mp one
    exact bad

theorem distinguishes {y : Nat} (hit : emits y) (u v : Pair) :
    PassionKinds.contribution response 9 y u = PassionKinds.contribution response 9 y v ↔
    feature y u = feature y v := by
  refine ⟨fun eq => ?_,fun same => ?_⟩
  · have h := (singleOutput y v _).mpr ⟨hit,rfl⟩
    rw [← eq] at h
    exact ((singleOutput _ _ _).mp h).2
  · funext k
    exact propext (by rw [singleOutput,singleOutput,same])

theorem recover : Determines (response.family 9) (response.input 9) := by
  intro s t same
  have all := (response.together 9 s t).mp same
  exact Prod.ext ((distinguishes (y := 12) (Or.inl rfl) s.other t.other).mp
    (all 12 ((produced 12).mpr (Or.inl rfl))))
    ((distinguishes (y := 15) (Or.inr rfl) s.other t.other).mp
    (all 15 ((produced 15).mpr (Or.inr rfl))))

theorem together :
    ¬ II.Adequate reading ∧ (∃ y, response.suffers reading.signal 9 y) ∧
    (response.readsNeeds 9 → ¬ ∃ y, response.acts reading.signal 9 y) ∧
    ∀ b, Matching (id : Pair → Pair) (profile channel response 9 b) :=
  joint channel response 9 (DeterminationTests.laws edge) product viewer reading
    rfl rfl rfl power held recover

theorem separate {y : Nat} (hit : emits y) :
    response.suffers reading.signal 9 y ∧
    Matching (feature y) (PassionKinds.contribution response 9 y) ∧
    ¬ Matching (id : Pair → Pair) (PassionKinds.contribution response 9 y) := by
  have passive := (passionIff channel response 9 y rfl ((produced _).mpr hit)).mpr
    ⟨(false,false),(true,true),fun eq => Bool.false_ne_true (by
      have one := (distinguishes hit _ _).mp eq
      rcases hit with rfl|rfl <;> exact one)⟩
  have stable : Determines (feature y) (PassionKinds.contribution response 9 y) :=
    fun u v => (distinguishes hit u v).mpr
  have two : ∃ u v, ∀ w, feature y w = feature y u ∨ feature y w = feature y v := by
    refine ⟨(false,false),(true,true),?_⟩
    rintro ⟨a,b⟩
    rcases hit with rfl|rfl <;> cases a <;> cases b <;> decide
  refine ⟨passive,binary channel response 9 y (feature y) rfl stable two passive,?_⟩
  intro all
  rcases hit with rfl|rfl
  · exact (by decide : (false,false) ≠ (false,true))
      ((all _ _).mp (stable (false,false) (false,true) rfl))
  · exact (by decide : (false,false) ≠ (true,false))
      ((all _ _).mp (stable (false,false) (true,false) rfl))

/-- A fixed recipient may reverse a trait, but never merges
its two values. The actual output is therefore no more and no
less discriminating than the external source on its own. -/
theorem fixedRecipient {y : Nat} (hit : emits y) (b : Pair) :
    Matching (PassionKinds.contribution response 9 y)
      (fun v => response.jointResult y (scene b v)) := by
  have test (v : Pair) : feature y (II.observe channel (scene b v)) =
      (feature y b != feature y v) := by
    rcases hit with rfl|rfl <;> rfl
  intro u v
  dsimp only
  rw [distinguishes hit]
  constructor
  · intro eq
    have ok := (jointOutput y (scene b v) _).mpr ⟨hit,rfl⟩
    rw [← eq] at ok
    have same := ((jointOutput _ _ _).mp ok).2
    rw [test,test] at same
    cases h : feature y b <;> cases a : feature y u <;> cases d : feature y v <;>
      simp [h,a,d] at same ⊢
  · intro same
    funext k
    exact propext (by rw [jointOutput,jointOutput,test,test,same])

open Classical in
/-- Assign one unit for agreement, two for mismatch. Both values
are nonzero even for pure sadness or pure joy. -/
noncomputable def felt (f : Form) (y : Nat) (b v : Pair) :=
  f.realize (if response.jointResult y (scene b v) true then 2 else 1)

theorem feltKinds (f : Form) {y : Nat} (hit : emits y) (b : Pair) :
    Matching (feature y) (felt f y b) ∧
    Matching (feature y) (fun v => (felt f y b v).desire) ∧
    ¬ Matching (id : Pair → Pair) (felt f y b) := by
  have differs := Nat.ne_of_lt (f.increases (show 1 < 2 by decide))
  have read (v : Pair) :
      response.jointResult y (scene b v) true ↔ (feature y b != feature y v) = true := by
    rw [jointOutput,and_iff_right hit]
    rcases hit with rfl|rfl <;> exact Iff.rfl
  have respects : Determines (feature y) (felt f y b) := by
    intro u v same
    have h := (fixedRecipient hit b u v).mpr ((distinguishes hit u v).mpr same)
    dsimp only at h
    rw [felt,felt,h]
  have want : Matching (feature y) (fun v => (felt f y b v).desire) := by
    intro u v
    refine ⟨fun eq => ?_,fun yes => congrArg Affect.desire (respects u v yes)⟩
    dsimp only at eq
    by_cases a : response.jointResult y (scene b u) true <;>
      by_cases d : response.jointResult y (scene b v) true
    · rw [read] at a d
      cases h : feature y b <;> simp [h] at a d <;> exact a.trans d.symm
    · rw [felt,felt,ite_eq_left a,ite_eq_right d] at eq
      exact (differs eq.symm).elim
    · rw [felt,felt,ite_eq_right a,ite_eq_left d] at eq
      exact (differs eq).elim
    · rw [read] at a d
      cases h : feature y b <;> simp [h] at a d <;> exact a.trans d.symm
  have same : Matching (feature y) (felt f y b) :=
    fun u v => ⟨fun eq => (want _ _).mp (congrArg Affect.desire eq),respects u v⟩
  refine ⟨same,want,fun all => (separate hit).2.2 ?_⟩
  exact fun u v => (distinguishes hit u v).trans ((same u v).symm.trans (all u v))

/-- Every form and its desire recover the four object profiles
when both effects are read together, even though neither suffices. -/
theorem profileKinds (f : Form) (b : Pair) :
    Matching (id : Pair → Pair) (fun v => (felt f 12 b v,felt f 15 b v)) ∧
    Matching (id : Pair → Pair)
      (fun v => ((felt f 12 b v).desire,(felt f 15 b v).desire)) := by
  obtain ⟨left,first,_⟩ := feltKinds f (y := 12) (Or.inl rfl) b
  obtain ⟨right,last,_⟩ := feltKinds f (y := 15) (Or.inr rfl) b
  constructor
  · intro u v
    exact ⟨fun eq => Prod.ext ((left u v).mp (congrArg Prod.fst eq))
      ((right u v).mp (congrArg Prod.snd eq)),fun eq =>
        congrArg (fun z => (felt f 12 b z,felt f 15 b z)) eq⟩
  · intro u v
    exact ⟨fun eq => Prod.ext ((first u v).mp (congrArg Prod.fst eq))
      ((last u v).mp (congrArg Prod.snd eq)),fun eq =>
        congrArg (fun z => ((felt f 12 b z).desire,(felt f 15 b z).desire)) eq⟩

end Ethica.Proofs.III.PassionKindsTests
