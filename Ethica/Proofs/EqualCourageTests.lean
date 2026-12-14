import Ethica.Proofs.EqualCourage

namespace Ethica.Proofs.IV.EqualCourageTests

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit III.PowerVariation
open III.HinderingImage III.HelpfulImageTests III.StrengthOfDesireTests
open PassionStrength CounteringAffect Resistance ComparativeGood EqualCourage

/-- The room holds five units. Each working rule needs a
costly contributor. The arriving exercise takes four or five. -/
def toll (dear : Bool) := if dear then 3 else 2
def load (face : Bool) (z : Nat) := if z = 7 then (if face then 5 else 4) else 0

def budget (face dear : Bool) (e : Nat) (check : panel e) : Resource account 1 e where
  limit _ := 5
  cost z := if e = 5 ∨ z = 3 ∨ z = 4 then toll dear else 0
  load := load face
  joint := by
    intro w z y arrived active
    by_cases hit : z = 7
    · subst z
      have tired : w.2 = Scene.fatigue := arrived.2
      rcases check with rfl|rfl
      · simp [account,acts,tired] at active
      have ok : ¬ (y = 3 ∨ y = 4) := by
        rintro (rfl|rfl) <;> simp [account,acts,tired,live] at active
      cases face <;> simp [load,ok]
    simp [load,hit,toll]
    cases dear <;> split <;> decide

def moveTo (face k : Bool) := if k = face then 7 else 8

def strategy (face : Bool) : circuit.Means where
  move := moveTo face
  plan := { operations := fun u => u = 7 ∨ u = 8
            key := id
            background := fun _ _ => False
            rule := fun e req => req = (· = moveTo face (decide (e = 6))) }

theorem works (face e) : circuit.useful (strategy face) e := by
  refine ⟨?_,⟨_,rfl,fun _ key diff => (diff key).elim⟩,?_⟩
  · change moveTo face (decide (e = 6)) = 7 ∨ moveTo face (decide (e = 6)) = 8
    unfold moveTo
    split <;> simp
  rintro _ rfl _
  rfl

def situation (face dear : Bool) : Choice circuit where
  means := strategy face
  operation := moveTo face
  distinct := by cases face <;> decide
  cue := 4
  forecast b := if b = face then (if face then 2 else 3) else (if face then 3 else 4)
  contest := ⟨budget face dear,load face,fun _ _ => rfl⟩
  base := if face then 4 else 3
  high := if face then 3 else 2
  last := 4

theorem five (e) : new (body d account panel 4) (body d account panel 3) e ↔ e = 5 :=
  ⟨fun yes => (at3 e).mp yes.1,fun eq => ⟨(at3 e).mpr eq,at4 e⟩⟩

theorem six (e) : new (body d account panel 3) (body d account panel 2) e ↔ e = 6 :=
  ⟨fun yes => ((at2 e).mp yes.1).resolve_left (fun eq => yes.2 ((at3 e).mpr eq)),
    fun eq => ⟨(at2 e).mpr (.inr eq),fun hit => (by omega : e ≠ 5) ((at3 e).mp hit)⟩⟩

def rival (face : Bool) := if face then 5 else 6

theorem drive (face dear : Bool) (e : Nat) :
    force circuit (situation face dear).base (situation face dear).high true e ↔
      e = rival face := by
  cases face <;> simp only [situation,Bool.false_eq_true,ite_false,ite_true]
  · rw [readings circuit (good 3 (by decide)) (good 2 (by decide))]
    exact six e
  rw [readings circuit (good 4 (by decide)) (good 3 (by decide))]
  exact five e

theorem test (face dear : Bool) : (situation face dear).Test face where
  first := good _ (by cases face <;> simp [situation])
  peakTrial := good _ (by cases face <;> simp [situation])
  lastTrial := good 4 (by decide)
  felt := ⟨_,(drive _ _ _).mpr rfl⟩
  opposed := by
    intro e hit
    rw [(drive _ _ _).mp hit]
    exact ⟨works _ _,by cases face <;> rfl⟩
  bound := ⟨5,fun _ _ => Nat.le_refl _⟩
  fixed := fun _ _ => rfl
  keep := by
    intro e hit y before enough
    have over := enough 7 ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩
    have eq := (drive _ _ _).mp hit
    subst e
    cases face
    · rcases (show y = 1 ∨ y = 3 ∨ y = 4 ∧ Scene.recall = Scene.recall from before.2)
        with rfl|rfl|⟨rfl,_⟩
      · exact ⟨rfl,.inl rfl⟩
      all_goals cases dear <;> contradiction
    cases dear <;> contradiction
  supply := by
    intro e hit y now
    have eq := (drive _ _ _).mp hit
    subst e
    cases face
    · rcases (show y = 1 ∨ y = 3 ∨ y = 4 ∧ Scene.fatigue = Scene.recall from now.2)
        with rfl|rfl|⟨_,bad⟩
      · exact ⟨rfl,.inl rfl⟩
      · have bad : Scene.fatigue = Scene.encounter := now.1
        cases bad
      cases bad
    exact (now.2.2 rfl).elim
  arrives := by
    cases face <;> exact ⟨rfl,.inr (.inr (.inl rfl)),rfl⟩
  major := by
    intro z _ _
    cases face <;> simp [Choice.load,situation,moveTo,load] <;> split <;> decide
  warning := by
    cases face
    · exact ⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
    exact ⟨rfl,.inr (.inl rfl),.inl rfl⟩
  shared := ⟨rfl,.inr (.inl rfl),.inr (.inr rfl)⟩
  risk := by
    cases face
    · exact ⟨1,cap3.1,fun fit => (by decide : ¬ 1 ≤ 0) (cap4.2 _ fit)⟩
    exact ⟨2,cap2.1,fun fit => (by decide : ¬ 2 ≤ 0) (cap4.2 _ fit)⟩
  other := good _ (by cases face <;> simp [situation])
  preferred := good _ (by cases face <;> simp [situation])
  finite := by
    cases face
    · exact ⟨_,cap4⟩
    exact ⟨_,cap3⟩
  better := by
    rw [relative]
    cases face
    · exact ⟨grow43,5,(five 5).mpr rfl⟩
    exact ⟨grow32,6,(six 6).mpr rfl⟩
  resolve := fun _ eq => eq
  way := by
    intro e gain
    refine ⟨works _ _,?_⟩
    cases face
    · rw [(five e).mp gain]
      rfl
    rw [(six e).mp gain]
    rfl

theorem paid (face dear : Bool) {e}
    (hit : force circuit (situation face dear).base (situation face dear).high true e)
    (req) (law : account.rule e req) :
    ∃ y, req y ∧ ((situation face dear).contest.plan e hit.1).cost y = toll dear := by
  have eq := (drive _ _ _).mp hit
  subst e
  cases face
  · change Rule 6 req at law
    cases law with
    | general _ _ _ bad => exact (bad rfl).elim
    | old => exact ⟨3,.inr rfl,rfl⟩
    | fresh => exact ⟨4,.inr rfl,rfl⟩
  exact ⟨1,need 5 (.inl rfl) req law,rfl⟩

theorem route (face dear : Bool) :
    let p := situation face dear
    ∃ e, ∃ hit : force circuit p.base p.high true e, ∃ req, account.rule e req ∧
      ∀ y, req y → account.exerts (d.date p.high) y e ∧
        (p.contest.plan e hit.1).cost y ≤ toll dear := by
  intro p
  obtain ⟨e,hit⟩ := (test face dear).felt
  obtain ⟨_,_,req,law,_,on⟩ :=
    ((congrFun (readings circuit (test face dear).first (test face dear).peakTrial true) e).mp hit).1
  refine ⟨e,hit,req,law,fun y mem => ⟨on y mem,?_⟩⟩
  change (if e = 5 ∨ y = 3 ∨ y = 4 then toll dear else 0) ≤ toll dear
  split
  · exact Nat.le_refl _
  exact Nat.zero_le _

/-- Different drives have different rules. The expensive member
of any working rule on one side can cover the cost of each
input to a working rule on the other side. -/
theorem matching (a b dear : Bool) : (situation a dear).fitsIn (situation b dear) := by
  intro e hit req law _
  obtain ⟨y,member,price⟩ := paid a dear hit req law
  obtain ⟨f,other,next,rule,works⟩ := route b dear
  refine ⟨f,other,next,rule,fun z key => ⟨(works _ key).1,y,member,?_⟩⟩
  intro n fits
  rw [price] at fits
  exact Nat.le_trans (Nat.add_le_add_left (works _ key).2 n) fits

theorem level (face dear : Bool) :
    (situation face dear).minimum (if dear then 3 else 4) := by
  constructor
  · rintro ⟨e,hit,req,law,works⟩
    obtain ⟨y,member,price⟩ := paid face dear hit req law
    have over := (works y member).2
    rw [price] at over
    cases dear <;> contradiction
  intro n lt
  obtain ⟨e,hit,req,law,works⟩ := route face dear
  refine ⟨e,hit,req,law,fun z key => ⟨(works _ key).1,?_⟩⟩
  apply Nat.le_trans (Nat.add_le_add_left (works _ key).2 n)
  change n + toll dear ≤ 5
  unfold toll
  cases dear <;> simp at lt ⊢ <;> omega

/-- Both restrain the rival, but the second actually expends
five units where four would have sufficed. -/
theorem overpay :
    (situation false false).selected false ∧ (situation true false).selected true ∧
    (situation false false).minimum 4 ∧ (situation true false).minimum 4 ∧
    checked circuit 3 2 4 true ∧ checked circuit 4 3 4 true ∧
    (situation false false).load false < (situation true false).load true := by
  obtain ⟨leave,stay,n,one,two,left,right⟩ := equalCourage _ _ (test false false) (test true false)
    (matching _ _ _) (matching _ _ _)
  have known := level false false
  have eq : n = 3 := by
    have le : n+1 ≤ 4 := Nat.le_of_not_gt fun h => known.1 (one.2 _ h)
    have ge : 4 ≤ n+1 := Nat.le_of_not_gt fun h => one.1 (known.2 _ h)
    omega
  subst n
  exact ⟨leave.1,stay.1,one,two,left.mpr (by decide),right.mpr (by decide),by decide⟩

/-- Keep the entire rival response fixed, changing only the
resource cost of a member needed by every working rule. -/
theorem different :
    (situation true true).selected true ∧
    force circuit (situation true false).base (situation true false).high true =
      force circuit (situation true true).base (situation true true).high true ∧
    (situation true false).minimum 4 ∧ (situation true true).minimum 3 ∧
    ¬ (situation true false).fitsIn (situation true true) := by
  have four := level true false
  have three := level true true
  exact ⟨((situation true true).motive true (test true true)).1,rfl,four,three,
    fun map => three.1 ((situation true false).compare map 3 (four.2 3 (by decide)))⟩

end Ethica.Proofs.IV.EqualCourageTests
