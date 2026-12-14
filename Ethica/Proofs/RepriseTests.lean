import Ethica.Proofs.Plans
import Ethica.Proofs.EndeavourTests

namespace Ethica.Proofs.III.RepriseTests

open PartIII Affect EndeavourTests

/-- The first scene contains the piece (0) and the room (1).
A later encounter with the piece supplies a reminder (2). At
time two only the reminder recurs. -/
def room (x : Nat) := x ≤ 1
def later (x : Nat) := x = 0 ∨ x = 2
def allNotes (_ : Nat) := True

open Classical in
noncomputable def concert (s t : Nat → Prop) (happy stop : Bool) : Reprise good Nat where
  seen day x := if day = 0 then s x else if day = 1 then t x else x = 2
  excluded _ _ := True
  item := 0
  credited _ x := x = 0
  state day := (if day = 0 then true else happy,false)
  now := 2
  picture g := (if ∃ x, g x ∧ s x then !stop else false,true)
  different _ eq := Bool.false_ne_true (congrArg Prod.snd eq.symm)
  blocked _ _ := stop = true

variable {s t : Nat → Prop} {happy stop : Bool}

theorem first (start : s 0) : (concert s t happy stop).first 0 :=
  ⟨(by decide : 0 < 2),⟨start,rfl,Nat.zero_lt_one⟩,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem memory (piece : t 0) (reminder : t 2) : (concert s t happy stop).remembers := by
  let e := concert s t happy stop
  apply II.memoryReport (stimulus := e.seen) (t := 1) (cue := 2)
  · exact Nat.lt_succ_self 1
  · exact ⟨reminder,piece⟩
  · exact .contact rfl

theorem activity (b k : Bool) (z : Nat) :
    good.activity (b,k) z ↔ b = true ∧ z = 2 := by
  cases b
  · change (1 ≠ 1 ∧ z = 1) ↔ false = true ∧ z = 2
    simp
  · change z = 2 ↔ true = true ∧ z = 2
    simp

open Classical in
theorem oneChange (e : Reprise good Nat) (past : e.first 0) (mem : e.remembers)
    (old : e.state 0 = (true,false)) (block : Bool)
    (mask : ∀ g u, e.blocked g u ↔ block = true)
    (image : ∀ g, e.picture g = (if ∃ x, g x ∧ e.seen 0 x then !block else false,true))
    (g : Nat → Prop) (sub : ∀ x, g x → e.seen 0 x) : e.replay g := by
  intro z
  rw [image]
  split
  · rename_i selected
    obtain ⟨x,yes,_⟩ := selected
    have hit := e.recalled past mem g ⟨⟨x,yes⟩,sub⟩
    rw [old] at hit
    change good.activity (!block,true) z ↔ good.activity (false,false) z ∨
      e.stirredMovement g z ∧ ¬ e.blocked g z
    rw [activity (!block) true z,activity false false z,mask]
    constructor
    · rintro ⟨ok,rfl⟩
      exact Or.inr ⟨⟨_,hit,rfl⟩,by simpa using ok⟩
    · rintro (⟨eq,_⟩|⟨⟨⟨⟨b,k⟩,a⟩,_,moves⟩,clear⟩)
      · cases eq
      · exact ⟨by simp [clear],((activity b k _).mp moves).2⟩
  · rename_i absent
    constructor
    · exact fun h => (h.1 rfl).elim
    · rintro (bad|⟨⟨pair,hit,_⟩,_⟩)
      · exact (bad.1 rfl).elim
      obtain ⟨x,_,yes,_⟩ := (e.association g pair).mp hit
      exact (absent ⟨x,yes,sub x yes⟩).elim

theorem replayAll (start : s 0) (piece : t 0) (reminder : t 2)
    (g : Nat → Prop) (sub : ∀ x, g x → s x) :
    (concert s t happy stop).replay g :=
  oneChange _ (first start) (memory piece reminder) rfl stop (fun _ _ => Iff.rfl)
    (fun _ => rfl) g sub

theorem sameDate {e : Reprise good Nat} {j : Nat} (h : e.first j) (zero : e.first 0) :
    j = 0 := Nat.eq_zero_of_not_pos fun lt => h.2.2 0 lt zero.2.1

theorem practice (start : s 0) (piece : t 0) (reminder : t 2)
    {W : Type} (p : Plans good Nat W) (analysis : p.choices.analyzed) :
    let e := concert s t happy false
    (e.scene s).affirms ∧
    (∀ g, e.part 0 g → (p.intends e g ↔ p.covers g)) ∧
    (p.directed → p.finite s → (p.intends e s ↔ ∀ x, s x → p.intends e (· = x))) := by
  intro e
  have zero : e.first 0 := first start
  obtain ⟨j,past,_,_,effort,_,_,_,_,_,ways⟩ := recalledScene e ⟨0,zero.1,zero.2.1⟩ (memory piece reminder)
    (fun _ h => sameDate h zero ▸ replayAll start piece reminder (happy := happy) (stop := false))
    (fun _ _ _ _ _ _ _ => Bool.false_ne_true)
  have eq := sameDate past zero
  subst j
  exact ⟨effort,ways p analysis⟩

noncomputable abbrev evening := concert room later false false

/-- No trace of the piece and no direct recall of the room.
The second probe is a substantive step. -/
theorem secondCue :
    evening.remembers ∧ ¬ II.Trace evening.seen evening.excluded 2 evening.item ∧
    ¬ II.Recalled evening.seen evening.excluded 2 1 ∧ evening.details 1 := by
  have mem : evening.remembers := memory (Or.inl rfl) (Or.inr rfl)
  refine ⟨mem,fun h => (by decide : 0 ≠ 2) (fresh (stimulus := evening.seen) h),?_,
    (evening.detailsIff 1).mpr ⟨mem,0,by decide,Nat.zero_le _,Nat.le_refl _⟩⟩
  rintro ⟨cue,trace,stored⟩
  have present : cue = 2 := fresh (stimulus := evening.seen) trace
  subst cue
  obtain ⟨j,lt,together⟩ := storedBefore stored
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact (by decide : ¬ 2 ≤ 1) together.1
  · exact (by decide : ¬ (1 = 0 ∨ 1 = 2)) together.2

theorem exactReturn :
    (evening.scene room).affirms ∧ evening.again.intends evening room ∧
      evening.again.exactly evening room := by
  have zero : evening.first 0 := first (Nat.zero_le _)
  obtain ⟨j,past,_,_,effort,one,_⟩ := recalledScene evening ⟨0,zero.1,zero.2.1⟩ secondCue.1
    (by
      intro j h
      have eq := sameDate h zero
      subst j
      exact replayAll (Nat.zero_le _) (Or.inl rfl) (Or.inr rfl))
    (fun _ _ _ _ _ _ _ => Bool.false_ne_true)
  have eq := sameDate past zero
  subst j
  refine ⟨effort,one ?_⟩
  intro j positive before h
  change j < 2 at before
  have : j = 1 := by omega
  subst j
  exact Nat.lt_irrefl 0 h.2.2

theorem interference :
    let e := concert room later false true
    e.remembers ∧ e.replay room ∧ e.revives room (e.state 0,e.feeling 0) ∧
    ¬ (e.scene room).affirms ∧ ¬ e.again.intends e room := by
  intro e
  have zero : e.first 0 := first (Nat.zero_le _)
  have mem : e.remembers := memory (Or.inl rfl) (Or.inr rfl)
  have part : e.part 0 room := ⟨⟨0,Nat.zero_le _⟩,fun _ => id⟩
  have selected : e.picture room = (false,true) := by
    have some : ∃ x, room x ∧ room x := ⟨0,Nat.zero_le _,Nat.zero_le _⟩
    simp only [e,concert,some,ite_true]
    rfl
  have idle : ¬ (e.scene room).a.effort ((e.scene room).option true) :=
    by
      change ¬ good.a.effort (e.picture room)
      rw [selected]
      exact (by decide : ¬ ((false,true) = (false,false) ∨ 4 < 4))
  exact ⟨mem,replayAll (s := room) (t := later) (Nat.zero_le _) (Or.inl rfl) (Or.inr rfl) _ part.2,
    e.recalled zero mem _ part,fun h => idle h.1,fun h => idle h.1⟩

noncomputable def silent : Reprise good Nat := { evening with
  seen day x := day < 2 ∧ evening.seen day x
  picture _ := (false,true)
  different _ eq := Bool.false_ne_true (congrArg Prod.snd eq.symm) }

theorem forgotten :
    silent.first 0 ∧ ¬ silent.remembers ∧ silent.replay room ∧ silent.openAt 0 room ∧
      ¬ (silent.scene room).gain ∧ ¬ (silent.scene room).affirms := by
  have past : silent.first 0 := ⟨(by decide : 0 < 2),
    ⟨⟨by decide,Nat.zero_le _⟩,rfl,Nat.zero_lt_one⟩,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have lost : ¬ silent.remembers := by
    rintro ⟨_,trace,_⟩
    exact Nat.lt_irrefl 2 (fresh (stimulus := silent.seen) trace).1
  have law : silent.replay room := by
    intro z
    constructor
    · exact fun h => (h.1 rfl).elim
    · rintro (bad|⟨⟨pair,hit,_⟩,_⟩)
      · exact (bad.1 rfl).elim
      obtain ⟨x,_,_,present,_⟩ := (silent.association room pair).mp hit
      exact (lost (((silent.detailsIff x).mp present).1)).elim
  have free : silent.openAt 0 room := fun _ _ _ => Bool.false_ne_true
  exact ⟨past,lost,law,free,
    fun h => lost ((silent.dependence past room
      (fun _ yes => ⟨by decide,yes⟩) law free).mp h).1,
    fun h => (by decide : ¬ ((false,true) = (false,false) ∨ 4 < 4)) h.1⟩

theorem anotherRoom :
    let e := concert room later true false
    (e.scene room).affirms ∧ e.details 1 ∧ e.details 2 ∧ ¬ e.again.intends e room := by
  intro e
  have zero : e.first 0 := first (Nat.zero_le _)
  have mem : e.remembers := memory (Or.inl rfl) (Or.inr rfl)
  have yes : (e.scene room).affirms :=
    (practice (happy := true) (s := room) (t := later) (Nat.zero_le _) (Or.inl rfl) (Or.inr rfl)
      e.again (back.onTargets _)).1
  have next : e.delighted 1 := ⟨Or.inl rfl,rfl,Nat.zero_lt_one⟩
  exact ⟨yes,(e.detailsIff 1).mpr ⟨mem,0,zero.1,Nat.zero_le _,Nat.le_refl _⟩,
    (e.detailsIff 2).mpr ⟨mem,1,by decide,Or.inl rfl,Or.inr rfl⟩,
    fun aim => (by decide : ¬ (1 = 0 ∨ 1 = 2))
      (((e.returnIff zero yes).1.mp aim) 1 (by decide) next 1 (Nat.le_refl _))⟩

theorem additionalGuest :
    let e := concert room allNotes true false
    e.again.intends e room ∧ ¬ e.again.exactly e room := by
  intro e
  have zero : e.first 0 := first (Nat.zero_le _)
  have yes : (e.scene room).affirms :=
    (practice (happy := true) (s := room) (t := allNotes) (Nat.zero_le _) trivial trivial
      e.again (back.onTargets _)).1
  have next : e.delighted 1 := ⟨trivial,rfl,Nat.zero_lt_one⟩
  obtain ⟨atLeast,all⟩ := e.returnIff zero yes
  constructor
  · apply atLeast.mpr
    intro j lt _ x h
    change j < 2 at lt
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact h
    · exact trivial
  · intro exactMatch
    have eq := all.mp exactMatch 1 (by decide) next
    have more : e.seen 1 2 := trivial
    rw [eq] at more
    exact (by decide : ¬ 2 ≤ 1) more

end Ethica.Proofs.III.RepriseTests
