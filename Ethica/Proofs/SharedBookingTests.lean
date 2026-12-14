import Ethica.Proofs.OpposedRivals
import Ethica.Proofs.ReturnedJoyTests

namespace Ethica.Proofs.IV.SharedBookingTests

open I II III PartII PartIII Affect BodilyDispositions Imagery ImaginedAffection
open III.ApprovalEffort III.ApprovalEffort.Audience III.FellowFeeling

/- Two people, one performance (2) and one shared control (4). Each
person has a separate impression, ordinary movement, exercise and
received impact. Ideas are displaced by 20. At date 1 the performance
affects both people. During recall at 2 and 3 the control remains
available, but it contributes to either exercise only at 2.
Event 8 is Peter's observation of Paul's exercise 6. Every rule
for 8 requires both that exercise and Peter's participation.
World 4 removes both people while preserving that input. Worlds 5
and 6 distinguish the presence of the two people independently.
At 6 Peter encounters the performance without Paul or the booking control. -/

/-- The contact phase recurs. The return report belongs to
the next occurrence, after the first person's loss. -/
def turn (b : Bool) := if b then 1 else 5

def person (b : Bool) := if b then 1 else 11
def mind (b : Bool) := person b + 20
def feeling (b : Bool) := person b + 2
def deed (b : Bool) := person b + 4
def task (b : Bool) := person b + 5
def impact (b : Bool) := person b + 6
def live (w x : Nat) :=
  match x % 20 with
  | 1 | 5 => w < 4 ∨ w = 5
  | 11 | 15 => w < 4 ∨ w = 6
  | 2 | 13 => w = 1 ∨ w = 6
  | 3 | 7 | 17 => w = 1
  | 4 => 2 ≤ w ∧ w ≠ 6
  | 6 | 8 | 16 => w = 2
  | _ => True

def pair (x y z : Nat) := z = x ∨ z = y
def triple (x y u z : Nat) := pair x y z ∨ z = u

/-- The control can be realized independently of the two
operators as well as by them. No default rule for a feeling,
an impact, a tested exercise or the idea of that exercise. -/
inductive Rule : Nat → (Nat → Prop) → Prop where
  | root : Rule 0 (fun _ => False)
  | ordinary (e) : e ≠ 0 → e ≠ 3 → e ≠ 13 → e ≠ 7 → e ≠ 17 →
      e ≠ 6 → e ≠ 16 → e ≠ 26 → e ≠ 36 → e ≠ 8 → Rule e (· = 0)
  | touch (b) : Rule (feeling b) (pair (person b) 2)
  | report (b) : Rule (impact b) (triple 1 11 (feeling (!b)))
  | movement (b) : Rule (deed b) (· = person b)
  | observe : Rule 8 (pair 11 6)
  | control : Rule 4 (pair 1 11)
  | work (b) : Rule (task b) (pair (person b) 4)
  | thought (b) : Rule (task b + 20) (pair (mind b) 24)

def edge (z e : Nat) :=
  z = 0 ∨
  (e = 3 ∧ pair 1 2 z) ∨ (e = 13 ∧ pair 11 2 z) ∨
  (e = 7 ∧ triple 1 11 13 z) ∨ (e = 17 ∧ triple 1 11 3 z) ∨
  (e = 5 ∧ z = 1) ∨ (e = 15 ∧ z = 11) ∨
  (e = 8 ∧ pair 11 6 z) ∨
  (e = 4 ∧ triple 1 11 2 z) ∨
  (e = 6 ∧ pair 1 4 z) ∨ (e = 16 ∧ pair 11 4 z) ∨
  (e = 26 ∧ pair 21 24 z) ∨ (e = 36 ∧ pair 31 24 z) ∨
  (e = 24 ∧ pair 21 31 z) ∨ (pair 21 31 e ∧ z = 24)

def frame : Frame Nat Nat Nat where
  inside := Witness.frame.inside
  needs e z := edge z e
  cause := edge
  common _ _ := True
  holds := live
  has := Witness.frame.has
  limitedBy _ _ := False

def ideas : Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea x := x+20
  object y := y-20
  faithful := by intro x; omega
  aspect y := if 20 ≤ y then 0 else 1
  thinking := by intro x; simp

theorem dated (e) : IdeaEvents.agrees ideas e := by
  intro w
  simp [frame,ideas,live]

def acts (w z e : Nat) :=
  if e = 6 ∨ e = 16 ∨ e = 26 ∨ e = 36 then
    (z = e - 5 ∧ live w z) ∨
    (z = (if e < 20 then 4 else 24) ∧ (w = 2 ∨ w = 4))
  else if e = 8 ∨ e = 3 ∨ e = 13 ∨ e = 7 ∨ e = 17 then live w z
  else live w z ∧ live w e

private theorem workAt (b : Bool) (w) (yes : w = 2) :
    (∀ z, pair (person b) 4 z → acts w z (task b)) ∧
    (∀ z, pair (mind b) 24 z → acts w z (task b + 20)) := by
  subst w
  cases b <;> constructor <;> rintro _ (rfl|rfl) <;> simp [acts,live,person,mind,task]

def account : CausalAccount frame where
  rule := Rule
  exerts := acts
  produces := by
    intro e req law z key
    change edge z e
    cases law with
    | root => contradiction
    | ordinary => exact .inl key
    | observe => simp [edge,key]
    | control => simp [edge,triple,key]
    | _ => rename_i b; cases b <;> simp [edge,person,feeling,deed,impact,task] <;> exact .inr (.inl key)
  external := by
    intro e req law z key
    cases law with
    | root => contradiction
    | ordinary => subst z; exact Ne.symm (by assumption)
    | control | observe => unfold pair at key; omega
    | _ => rename_i b; cases b <;> simp [person,feeling,deed,impact,task,mind,pair,triple] at key ⊢ <;> omega
  present := by
    intro w z e yes
    change live w z
    unfold acts at yes
    split at yes
    · rcases yes with h|⟨rfl,h⟩
      · exact h.2
      split <;> change 2 ≤ w ∧ w ≠ 6 <;> omega
    split at yes
    · exact yes
    exact yes.1
  covers := by
    intro w e yes
    change live w e at yes
    by_cases a : e = 0
    · subst e; exact ⟨_,.root,fun _ no => no.elim⟩
    by_cases c : e = 3
    · subst e; change w = 1 at yes; subst w
      exact ⟨_,.touch true,by rintro _ (rfl|rfl) <;> simp [acts,live,person]⟩
    by_cases d : e = 13
    · subst e; change w = 1 ∨ w = 6 at yes
      exact ⟨_,.touch false,by rcases yes with rfl|rfl <;> rintro _ (rfl|rfl) <;> simp [acts,live,person]⟩
    by_cases i : e = 7
    · subst e; change w = 1 at yes; subst w
      exact ⟨_,.report true,by rintro _ ((rfl|rfl)|rfl) <;> simp [acts,live,person,feeling]⟩
    by_cases j : e = 17
    · subst e; change w = 1 at yes; subst w
      exact ⟨_,.report false,by rintro _ ((rfl|rfl)|rfl) <;> simp [acts,live,person,feeling]⟩
    by_cases p : e = 6
    · subst e; exact ⟨_,.work true,(workAt true w yes).1⟩
    by_cases q : e = 16
    · subst e; exact ⟨_,.work false,(workAt false w yes).1⟩
    by_cases r : e = 26
    · subst e; exact ⟨_,.thought true,(workAt true w yes).2⟩
    by_cases s : e = 36
    · subst e; exact ⟨_,.thought false,(workAt false w yes).2⟩
    by_cases obs : e = 8
    · subst e; change w = 2 at yes; subst w
      exact ⟨_,.observe,by rintro _ (rfl|rfl) <;> simp [acts,live]⟩
    refine ⟨_,.ordinary _ a c d i j p q r s obs,?_⟩
    rintro _ rfl
    simp [acts,c,d,i,j,p,q,r,s,obs,yes,show live w 0 from trivial]
  sufficient := by
    intro e req law w all
    change live w e
    cases law with
    | root => trivial
    | ordinary e _ c d i j p q r s obs =>
      have h := all 0 rfl
      simp [acts,c,d,i,j,p,q,r,s,obs] at h
      exact h.2
    | touch b =>
      have body := all _ (.inl rfl)
      have showAt := all _ (.inr rfl)
      cases b <;> simp [acts,person,feeling,live] at body showAt ⊢ <;> omega
    | report b =>
      have body := all _ (.inl (.inl rfl))
      have mood := all _ (.inr rfl)
      cases b <;> simp [acts,impact,person,feeling,live] at body mood ⊢ <;> omega
    | movement b => cases b <;> exact (all _ rfl).1
    | observe => exact all 6 (.inr rfl)
    | control => exact (all 1 (.inl rfl)).2
    | work b =>
      have x := all _ (.inl rfl)
      have y := all _ (.inr rfl)
      cases b <;> simp [acts,task,person,live] at x y ⊢ <;> omega
    | thought b =>
      have x := all _ (.inl rfl)
      have y := all _ (.inr rfl)
      cases b <;> simp [acts,task,mind,person,live] at x y ⊢ <;> omega

theorem only {x : Nat} (s : Substance frame x) : x = 0 :=
  (s.2 0 (Or.inl rfl)).symm

theorem ground : Ground frame := by
  have zero : Substance frame 0 := by
    refine ⟨Or.inl rfl,?_⟩
    intro y h
    simp [frame,edge,pair] at h
    exact h
  refine ⟨?_,fun _ _ h => h,⟨0,0,trivial,fun _ mode => (mode.2.1
    (only mode.1).symm).elim⟩,⟨account.reasons.substances⟩,?_,?_,?_,Witness.ground.abundant,
    fun _ _ => ⟨0,zero,Or.inl rfl,Or.inl rfl⟩,fun _ sub => ⟨0,Or.inl (only sub)⟩⟩
  · intro x
    by_cases eq : x = 0
    · exact Or.inl (eq.symm ▸ zero)
    exact Or.inr ⟨0,zero,eq,Or.inr rfl,Or.inl rfl⟩
  · exact Discernible.substances (Witness.labelTests rfl)
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl
  · intro x y sx sy _
    rw [only sx,only sy]
    exact fun _ => Iff.rfl


def observer (b : Bool) : Observer ideas Nat where
  act y := y = mind b
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  now := 0
  actual := by rintro _ rfl; cases b <;> exact .inl (by decide)
  fidelity x := (dated x _).mp
  subject := person b
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; change z+20 = person b+20 at eq; omega
  absent := ⟨4,by cases b <;> simp [person,frame,live]⟩
  object x := x = person b
  includes := rfl
  view _ w := w

/-- Both read the very same event table. -/
def event (n x e : Nat) :=
  ∃ b, x = person b ∧
    (e = deed b ∨ (n % 4 = 1 ∧ (e = feeling b ∨ e = impact b)) ∨
      (2 ≤ n % 4 ∧ e = 4) ∨ (n % 4 = 2 ∧ (e = task b ∨ (b = false ∧ e = 8))))

def d (b : Bool) : Trials (observer b) Nat where
  date n := n % 4
  event := event
  actual := by rintro n _ rfl; cases b <;> exact .inl (Nat.mod_lt _ (by decide))
  fidelity _ x := (dated x _).mp

variable (b : Bool)

theorem ownEvent {n e} (hit : event n (person b) e) :
    e = deed b ∨ (n % 4 = 1 ∧ (e = feeling b ∨ e = impact b)) ∨
      (2 ≤ n % 4 ∧ e = 4) ∨ (n % 4 = 2 ∧ (e = task b ∨ (b = false ∧ e = 8))) := by
  obtain ⟨c,eq,h⟩ := hit
  have same : b = c := by cases b <;> cases c <;> simp_all [person]
  exact same.symm ▸ h

theorem touch : contact event account (d b).date 1 (person b) 2 (feeling b) :=
  ⟨⟨b,rfl,.inr (.inl ⟨rfl,.inl rfl⟩)⟩,by cases b <;> decide,_,Rule.touch b,.inl rfl,.inr rfl,
    by cases b <;> rintro _ (rfl|rfl) <;> exact (by first | rfl | exact .inl (by decide))⟩

theorem report : contact event account (d b).date 1 (person b) (feeling (!b)) (impact b) :=
  ⟨⟨b,rfl,.inr (.inl ⟨rfl,.inr rfl⟩)⟩,by cases b <;> decide,_,Rule.report b,
    by cases b <;> first | exact .inl (.inl rfl) | exact .inl (.inr rfl),.inr rfl,
    by cases b <;> rintro _ ((rfl|rfl)|rfl) <;> first | rfl | exact .inl (by decide)⟩

theorem laws (n) : Registration ((d b).during n) account (event n) := by
  constructor
  · exact fun _ e _ _ => dated e
  · rintro x e (rfl : x = person b) ev
    change IdeaEvents.input account (n % 4) (person b) e
    rcases ownEvent b ev with rfl|⟨now,rfl|rfl⟩|⟨late,rfl⟩|⟨now,rfl|⟨rfl,rfl⟩⟩
    · refine ⟨_,Rule.movement b,rfl,?_⟩
      rintro _ rfl
      cases b <;> exact ⟨.inl (Nat.mod_lt _ (by decide)),.inl (Nat.mod_lt _ (by decide))⟩
    · rw [now]
      obtain ⟨_,_,req,law,own,_,used⟩ := touch b
      exact ⟨req,law,own,used⟩
    · rw [now]
      obtain ⟨_,_,req,law,own,_,used⟩ := report b
      exact ⟨req,law,own,used⟩
    · refine ⟨_,Rule.control,by cases b <;> first | exact .inl rfl | exact .inr rfl,?_⟩
      rintro _ (rfl|rfl) <;> exact ⟨.inl (Nat.mod_lt _ (by decide)),late,by omega⟩
    · exact ⟨_,Rule.work b,.inl rfl,(workAt b _ now).1⟩
    · rw [now]
      exact ⟨_,Rule.observe,.inl rfl,by rintro _ (rfl|rfl); exact .inl (by decide); rfl⟩
  · intro x e _ _ z act v same
    have eq : (d b).date n = v := same
    exact eq ▸ act

theorem reg : (d b).Registered account (person b) := by
  have ev : event 0 (person b) (deed b) := ⟨b,rfl,.inl rfl⟩
  exact ⟨laws b,⟨0,_,ev,II.p12 _ ground (laws b 0) _ rfl _ ev⟩,fun no => (no rfl).elim⟩


noncomputable section

open III.ReturnedJoyTests (constitution movements matchRules)
def lowCount (b : Bool) := (!b).toNat
def highCount (b : Bool) := b.toNat
def scaleOf (b : Bool) := constitution false (lowCount b) (highCount b)

private theorem safe : separate (d b) 1 (scaleOf b) (fun _ => feeling (!b)) (feeling (!b)) := by
  intro k _ z ev _
  have choice : z = deed b ∨ z = feeling b ∨ z = impact b := by
    simpa using ownEvent b ev
  refine ⟨by cases b <;> simp [deed,person,feeling,impact] at choice ⊢ <;> omega,?_⟩
  intro v req away path
  have base : v = 0 ∨ v = 1 ∨ v = 11 ∨ v = 2 := by
    rcases choice with rfl|rfl|rfl <;> cases b <;>
      simp [frame,edge,person,deed,impact,feeling,pair,triple] at req away <;> omega
  cases path with
  | self => cases b <;> simp [person,feeling] at base
  | @via _ y _ first rest =>
    have zero : y = 0 := by
      rcases base with rfl|rfl|rfl|rfl <;> simpa [frame,edge,pair] using first
    subst y
    have root : Substance frame 0 :=
      ⟨.inl rfl,fun z hit => by simpa [frame,edge,pair] using hit⟩
    have := involvesSelf _ root rest
    cases b <;> simp [person,feeling] at this

private theorem jointly {e req} (law : Rule e req) (eq : e = impact b) :
    req (person (!b)) := by
  cases law with
  | ordinary => cases b <;> simp [impact,person] at eq <;> contradiction
  | report => cases b <;> first | exact .inl (.inl rfl) | exact .inl (.inr rfl)
  | root | control | observe => cases b <;> contradiction
  | _ => rename_i c; cases b <;> cases c <;>
      simp [impact,person,task,deed,feeling] at eq

/-- The feeling is the one consulted mark. Direction is determined
by the viewer's disposition to that mark. The label is the identity
on the shared vocabulary. -/
def audience : Audience Bool (2 : Nat) where
  Y := Nat
  Attribute := Nat
  State := Nat
  Report := Nat
  frame := frame
  ideas := ideas
  observer := observer b
  trials := d b
  account := account
  ground := ground
  registered := reg b
  spectator := person (!b)
  performance := 2
  names := some
  refers := rfl
  distinct := by cases b <;> decide
  feeling := feeling (!b)
  impact := impact b
  start := turn b
  date := turn b
  excludes _ _ := False
  other := by cases b; exact touch true; exact touch false
  hit := by cases b; exact report false; exact report true
  partner := fun _ law _ _ _ => jointly b law rfl
  later := Nat.le_refl _
  clear := by rintro ⟨_,_,no⟩; exact no
  unopposed := by rintro ⟨_,_,no⟩; exact no
  cover := fun lt => (Nat.lt_irrefl _ lt).elim
  detect := fun lt => (Nat.lt_irrefl _ lt).elim
  bodies x := scaleOf (x == 1)
  pictured := scaleOf b
  mark _ := feeling (!b)
  inhibit _ := False
  like := by cases b <;> exact ⟨matchRules false false _ _,matchRules false false _ _⟩
  safe := by cases b; exact safe false; exact safe true
  neutral _ _ _ := id

theorem people : Participants account (observer true) (observer false)
    (audience true) (audience false) := ⟨rfl,rfl⟩

theorem levels :
    (audience b).pictured.body.number (fun _ => False) = lowCount b ∧
    (audience b).pictured.body.number
      (shown (audience b).frame (audience b).mark (audience b).feeling) = highCount b := by
  have seen : shown (audience b).frame (audience b).mark (audience b).feeling false := .self _
  constructor
  · change (movements false (lowCount b) (highCount b)).state (fun _ => False) = _
    simp [movements]
  change (movements false (lowCount b) (highCount b)).state _ = _
  simp [movements,seen]

theorem sign : reacts b (audience b).depicted := by
  obtain ⟨before,after⟩ := levels b
  cases b
  · apply ((audience false).pictured.body.direction _).2.1.mpr
    rw [before,after]
    decide
  apply ((audience true).pictured.body.direction _).1.mpr
  rw [before,after]
  decide

theorem reciprocal :
    encounter account 1 11 ∧ encounter account 11 1 ∧
    seeks (audience true).response ∧ avoids (audience false).response ∧
    (frame.holds 5 1 ∧ ¬ frame.holds 5 11) ∧ (frame.holds 6 11 ∧ ¬ frame.holds 6 1) :=
  ⟨people.mutual.1,people.mutual.2,(audience true).copy (sign true),
    (audience false).copy (sign false),by simp [frame,live],by simp [frame,live]⟩


end
end Ethica.Proofs.IV.SharedBookingTests
