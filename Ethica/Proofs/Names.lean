import Ethica.Proofs.Contrast
import Ethica.Proofs.Knowledge

namespace Ethica.Proofs.III

open PartIII Affect

variable {X O G : Type}

/-- The visitor as previously encountered under a universal name,
the name itself, and someone now imagined under a possibly mistaken
name. Changing the present interpretation leaves past images intact. -/
inductive ImageOf (X G : Type) where
  | visitor (x : X) (g : G)
  | label (g : G)
  | person (y : X)

/-- The subject saw particular people under particular names. Credit
at that time belongs to a person *under that description*. Several
names can be associated with one feeling. -/
structure Names (X G : Type) where
  met : Nat → X → G → Prop
  felt : Nat → Affect → Prop
  cause : Nat → X → G → Affect → Prop

namespace Names

open ImageOf

variable (r : Names X G) (j : II.Judgment X O G) (n : Nat) (bg : G → Prop)
  (g : G) (a : Affect)

def name (j : II.Judgment X O G) : ImageOf X G → G
  | visitor _ c => c
  | label c => c
  | person y => j.interpret (j.signal y)

/-- Project onto the universal name. In this experiment the
individual features that distinguish bearers have dropped out. -/
def images : Encounter (ImageOf X G) G where
  seen t
    | visitor x c => r.met t x c
    | _ => False
  feature y f := name j y = f
  felt := r.felt
  credits t y b := match y with
    | visitor x c => r.cause t x c b
    | _ => False

def paired := ∃ x t, t < n ∧ r.met t x g ∧ r.felt t a

def masked := ∃ c, bg c ∧ r.paired n c a

def test := (r.images j).contrast bg

theorem evokes (z : ImageOf X G) :
    (r.images j).evokes n z a ↔ r.paired n (name j z) a := by
  rw [Encounter.evokesIff]
  constructor
  · rintro ⟨(_|_|_),f,t,past,seen,felt,was,now⟩
    · rename_i x c
      change name j z = f at now
      change c = f at was
      change r.met t x c at seen
      exact ⟨x,t,past,(was.trans now.symm) ▸ seen,felt⟩
    · exact False.elim seen
    · exact False.elim seen
  · rintro ⟨x,t,past,seen,felt⟩
    exact ⟨visitor x (name j z),_,t,past,seen,felt,rfl,rfl⟩

theorem background :
    stirred (r.images j).history n bg a ↔ r.masked n bg a := by
  rw [(featureHistory _ _ _ _).1]
  constructor
  · rintro ⟨c,t,here,past,⟨(_|_|_),seen,eq⟩,felt⟩
    · rename_i x f
      change f = c at eq
      change r.met t x f at seen
      exact ⟨c,here,x,t,past,eq ▸ seen,felt⟩
    · exact False.elim seen
    · exact False.elim seen
  · rintro ⟨c,here,x,t,past,seen,felt⟩
    exact ⟨c,t,here,past,⟨visitor x c,seen,rfl⟩,felt⟩

theorem credit (z : ImageOf X G) :
    (r.test j bg).credits n z a ↔ r.paired n (name j z) a ∧ ¬ r.masked n bg a := by
  rw [test,(r.images j).difference,r.evokes,r.background]

/-- A precise test for the actual attitudes. Another joy or pain
could reach the same image even if this particular route fails. -/
theorem attitudes (z : ImageOf X G) :
    ((r.test j bg).love n z ↔
      ∃ b, r.paired n (name j z) b ∧ ¬ r.masked n bg b ∧ 0 < b.joy) ∧
    ((r.test j bg).hate n z ↔
      ∃ b, r.paired n (name j z) b ∧ ¬ r.masked n bg b ∧ 0 < b.pain) := by
  have back (b) (seen : r.paired n (name j z) b) :
      (r.test j bg).response n z b := Or.inr ((r.evokes j n b z).mpr seen)
  simp only [Encounter.love,Encounter.hate,r.credit]
  constructor <;> apply exists_congr <;> intro b <;>
    exact ⟨fun ⟨_,⟨yes,no⟩,h⟩ => ⟨yes,no,h⟩,
      fun ⟨yes,no,h⟩ => ⟨back b yes,⟨yes,no⟩,h⟩⟩

/-- Two people indistinguishable on the available information receive
the same attribution of every associated joy and pain. -/
theorem mixedSignal {x y : X} (same : j.signal x = j.signal y) :
    ((r.test j bg).love n (person x) ↔ (r.test j bg).love n (person y)) ∧
    ((r.test j bg).hate n (person x) ↔ (r.test j bg).hate n (person y)) := by
  have equal : name j (person x) = name j (person y) := congrArg j.interpret same
  rw [(r.attitudes j n bg _).1,(r.attitudes j n bg _).1,
    (r.attitudes j n bg _).2,(r.attitudes j n bg _).2,equal]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- III.16 requires attribution. Here it follows by comparing the
presented name against the concurrently available background. -/
theorem recalled (past : r.paired n g a) (clear : ¬ r.masked n bg a)
    (z : ImageOf X G) (same : name j z = g) :
    (r.test j bg).credits n z a ∧ (r.test j bg).attachment n z a := by
  have credited := (r.credit j n bg a z).mpr ⟨same.symm ▸ past,clear⟩
  obtain ⟨x,t,before,seen,felt⟩ := past
  exact ⟨credited,(featureAttachment (r.test j bg) (x := visitor x g) (f := g) before seen felt
    ⟨rfl,same⟩ (fun _ => credited)).2⟩

/-- Transmission of this very feeling to every actual member. -/
def reaches := ∀ y, j.reality y = g → (r.test j bg).credits n (person y) a

theorem reachesIff {x : X} (member : j.reality x = g) :
    r.reaches j n bg g a ↔ ¬ r.masked n bg a ∧
      ∀ y, j.reality y = g → r.paired n (j.interpret (j.signal y)) a := by
  exact ⟨fun all => ⟨((r.credit j n bg a _).mp (all _ member)).2,
    fun y inGroup => ((r.credit j n bg a _).mp (all y inGroup)).1⟩,
    fun ⟨clear,all⟩ y inGroup => (r.credit j n bg a _).mpr ⟨all y inGroup,clear⟩⟩

/-- Reconsider every name compatible with the observer's remaining
distinctions. Keep reality and the history of earlier encounters fixed. -/
def robust := ∀ k : II.Judgment X O G, k.signal = j.signal → k.reality = j.reality →
  r.reaches k n bg g a

open Classical in
noncomputable def asIf (j : II.Judgment X O G) (x : X) : II.Judgment X O G where
  signal := j.signal
  reality := j.reality
  interpret o := if o = j.signal x then j.reality x else j.interpret o
  supported y := by
    split
    · next same => exact ⟨x,same,rfl⟩
    · exact j.supported y

theorem robustIff {x : X} (member : j.reality x = g) :
    r.robust j n bg g a ↔ ¬ r.masked n bg a ∧
      ∀ y, j.reality y = g → ∀ z, j.signal y = j.signal z → r.paired n (j.reality z) a := by
  constructor
  · intro all
    refine ⟨((r.reachesIff j n bg g a member).mp (all j rfl rfl)).1,?_⟩
    intro y inside z same
    have h := ((r.reachesIff (asIf j z) n bg g a member).mp
      (all _ rfl rfl)).2 y inside
    simpa only [asIf,same,ite_true] using h
  · rintro ⟨clear,all⟩ k signal reality y inside
    obtain ⟨z,same,yes⟩ := k.supported y
    rw [signal] at same
    rw [reality] at inside
    apply (r.credit k n bg a _).mpr
    exact ⟨show r.paired n (k.interpret (k.signal y)) a from
      yes.symm ▸ (show r.paired n (k.reality z) a by rw [reality]; exact all y inside z same),clear⟩

/-- Only the original universal name was paired with this feeling.
Mixed evidence can permit a lucky classification but precludes the
inference for all supported interpretations. -/
theorem singleName {x : X} (member : j.reality x = g) (past : r.paired n g a)
    (only : ∀ c, r.paired n c a → c = g) :
    (r.reaches j n bg g a ↔ ¬ r.masked n bg a ∧ ∀ y, j.reality y = g → II.Accurate j y) ∧
    (r.robust j n bg g a ↔ ¬ r.masked n bg a ∧
      ∀ y, j.reality y = g → ¬ II.CanDoubt j y) := by
  rw [r.reachesIff j n bg g a member,r.robustIff j n bg g a member]
  constructor <;> apply and_congr_right <;> intro _ <;> apply forall_congr' <;>
    intro y <;> apply forall_congr' <;> intro inside
  · rw [II.Accurate,inside]
    exact ⟨only _,fun eq => eq.symm ▸ past⟩
  · constructor
    · intro all
      exact ((II.certaintyReport j y).mp (fun z same => inside.trans (only _ (all z same)).symm)).2.1
    · intro certain z same
      have eq (u : X) (id : j.signal u = j.signal y) : j.reality u = j.interpret (j.signal y) :=
        Classical.byContradiction fun no => certain ⟨_,⟨u,id,rfl⟩,no⟩
      rw [eq z same.symm,← eq y rfl,inside]
      exact past

end Names

open ImageOf

/-- III.46. The stranger comes from a different class and is
credited under its universal name. Distinguish the name itself,
people imagined under it and those who actually belong to it. -/
theorem classifiedSigns (r : Names X G) (j : II.Judgment X O G) {me stranger : X} {t n : Nat} {a : Affect}
    (different : j.reality stranger ≠ j.reality me) (earlier : t < n)
    (met : r.met t stranger (j.reality stranger)) (felt : r.felt t a)
    (cause : r.cause t stranger (j.reality stranger) a) (sign : 0 < a.joy ∨ 0 < a.pain)
    (bg : G → Prop) :
    let g := j.reality stranger
    let probe := r.test j bg
    (r.images j).attachment t (visitor stranger g) a ∧
    ((r.images j).love t (visitor stranger g) ∨ (r.images j).hate t (visitor stranger g)) ∧
    (¬ r.masked n bg a →
      probe.attachment n (label g) a ∧
      ∀ y, j.interpret (j.signal y) = g → probe.attachment n (person y) a) ∧
    (r.reaches j n bg g a ↔ ¬ r.masked n bg a ∧
      ∀ y, j.reality y = g → r.paired n (j.interpret (j.signal y)) a) ∧
    (r.reaches j n bg g a → ∀ y, j.reality y = g → probe.attachment n (person y) a) ∧
    ((∀ c, r.paired n c a → c = g) →
      (r.reaches j n bg g a ↔ ¬ r.masked n bg a ∧
        ∀ y, j.reality y = g → II.Accurate j y) ∧
      (r.robust j n bg g a ↔ ¬ r.masked n bg a ∧
        ∀ y, j.reality y = g → ¬ II.CanDoubt j y) ∧
      (II.Accurate j me → ¬ probe.credits n (person me) a)) := by
  intro g current
  have past : r.paired n g a := ⟨_,_,earlier,met,felt⟩
  have hit : (r.images j).response t (visitor stranger g) a := Or.inl ⟨met,felt⟩
  have first : (r.images j).attachment t (visitor stranger g) a :=
    ⟨fun joy => ⟨a,hit,cause,joy⟩,fun pain => ⟨a,hit,cause,pain⟩⟩
  refine ⟨first,sign.imp first.1 first.2,?_,r.reachesIff j n bg g a (x := stranger) rfl,?_,?_⟩
  · intro clear
    exact ⟨(r.recalled j n bg g a past clear (label g) rfl).2,
      fun y named => (r.recalled j n bg g a past clear (person y) named).2⟩
  · intro all y belongs
    have credit := all y belongs
    have pair := (r.credit j n bg a _).mp credit
    exact (r.recalled j n bg _ a pair.1 pair.2 (person y) rfl).2
  · intro only
    obtain ⟨one,every⟩ := r.singleName j n bg g a (x := stranger) rfl past only
    refine ⟨one,every,?_⟩
    intro own h
    have same : j.interpret (j.signal me) = g :=
      only _ ((r.credit j n bg a _).mp h).1
    exact different (same.symm.trans own)

end Ethica.Proofs.III
