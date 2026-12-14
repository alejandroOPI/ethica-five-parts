import Ethica.Proofs.Reciprocity

namespace Ethica.Proofs.III

open PartIII Affect

variable {X : Type} {v : Outlook X}

/-- III.47 scholium. A remembered report reduces the enemy's
repertoire from 'before' to 'after'. Zero models destruction of
the pictured powers. The object may reappear on later occasions. -/
structure Recollection (v : Outlook X) where
  record : Nat → v.c.a.Entity → Prop
  exclude : Nat → v.c.a.Entity → Prop
  report : Nat → Prop
  before : Nat
  after : Nat
  damage : after < before

namespace Recollection

variable (r : Recollection v)

def image (n : Nat) := II.Appears v.c.viewer r.record r.exclude n v.c.object

def history (t : Nat) : Unit ⊕ Unit → Prop :=
  Sum.elim (fun _ => r.image t) (fun _ => r.report t)

def linked (n : Nat) := ∃ t, t < n ∧ r.image t ∧ r.report t

def remembers (n : Nat) := stirred r.history n (fun _ => r.image n) ()

/-- The new image is first considered on its own. Only then is
the excluding report recalled. No new report is supplied by the probe. -/
theorem recallIff (n : Nat) : r.remembers n ↔ r.image n ∧ r.linked n := by
  rw [remembers,(featureHistory _ _ _ _).1]
  exact ⟨fun ⟨_,t,yes,past,a,b⟩ => ⟨yes,t,past,a,b⟩,
    fun ⟨yes,t,past,a,b⟩ => ⟨(),t,yes,past,a,b⟩⟩

open Classical in
noncomputable def initial (n : Nat) := if r.image n then r.before else 0

open Classical in
noncomputable def final (n : Nat) := if r.remembers n then r.after else r.initial n

/-- Use one scale for the viewer's successive transitions. The
deficit is measured against the state with no pictured powers. -/
noncomputable def onset (n : Nat) := v.power 0 - v.power (r.initial n)
noncomputable def joy (n : Nat) := v.power (r.final n) - v.power (r.initial n)
noncomputable def remaining (n : Nat) := v.power 0 - v.power (r.final n)

theorem onsetIff (down : v.present < v.absent) (n : Nat) :
    0 < r.onset n ↔ r.image n ∧ crosses v.tests 0 r.before := by
  have test := v.decreasing down 0 r.before
  by_cases present : r.image n
  · simp only [onset,initial,present,ite_true,true_and,← test]
    omega
  · simp [onset,initial,present]

theorem joyIff (down : v.present < v.absent) (n : Nat) :
    0 < r.joy n ↔ r.image n ∧ r.linked n ∧ crosses v.tests r.after r.before := by
  by_cases memory : r.remembers n
  · obtain ⟨here,past⟩ := (r.recallIff n).mp memory
    have test := v.decreasing down r.after r.before
    simp only [joy,final,initial,memory,here,past,ite_true,true_and,← test]
    omega
  · rw [joy,final,ite_eq_right memory,Nat.sub_self]
    rw [r.recallIff] at memory
    exact ⟨fun h => (Nat.lt_irrefl _ h).elim,fun h => (memory ⟨h.1,h.2.1⟩).elim⟩

theorem accounting (down : v.present < v.absent) (n : Nat) :
    r.joy n + r.remaining n = r.onset n := by
  have order (a b : Nat) (le : a ≤ b) : v.power b ≤ v.power a :=
    Nat.le_of_not_gt fun h => Nat.not_lt_of_ge le (crossed _ _ _ ((v.decreasing down b a).mp h))
  have le : r.final n ≤ r.initial n := by
    unfold final
    split
    · rename_i mem
      rw [initial,ite_eq_left ((r.recallIff _).mp mem).1]
      exact Nat.le_of_lt r.damage
    · exact Nat.le_refl _
  have mid := order _ _ le
  have hi := order _ (r.final n) (Nat.zero_le _)
  unfold joy remaining onset
  omega

theorem residual (down : v.present < v.absent) (n : Nat) (gain : 0 < r.joy n) :
    0 < r.remaining n ↔ crosses v.tests 0 r.after := by
  obtain ⟨yes,was,_⟩ := (r.joyIff down n).mp gain
  rw [remaining,final,ite_eq_left ((r.recallIff _).mpr ⟨yes,was⟩),← v.decreasing down]
  omega

theorem repeated (down : v.present < v.absent) {n m : Nat} (gain : 0 < r.joy n)
    (later : n ≤ m) (image : r.image m) :
    r.remembers m ∧ r.onset m = r.onset n ∧ r.joy m = r.joy n := by
  obtain ⟨yes,was,_⟩ := (r.joyIff down n).mp gain
  have prev := (r.recallIff _).mpr ⟨yes,was⟩
  obtain ⟨t,lt,pair⟩ := was
  have rep := (r.recallIff _).mpr ⟨image,t,Nat.lt_of_lt_of_le lt later,pair⟩
  exact ⟨rep,by simp [onset,initial,image,yes],by simp [joy,final,initial,image,yes,rep,prev]⟩

/-- Once image and report have been linked, every fresh presentation
under the same tests renews exactly the same joy, even if the image
was interrupted in between. -/
theorem again (down : v.present < v.absent) {n m : Nat} (gain : 0 < r.joy n)
    (later : n ≤ m) (event : r.record m v.c.event) (openNow : ¬ r.exclude m v.c.object) :
    r.image m ∧ r.remembers m ∧ r.onset m = r.onset n ∧ r.joy m = r.joy n := by
  have image : r.image m := (II.appearanceReport v.c.viewer v.c.a.ground (excluded := r.exclude)
    event v.c.occurs v.c.causes 0
    (by intro j le; have eq := Nat.eq_zero_of_le_zero le; subst j; exact openNow)).1 0
      (Nat.le_refl _)
  exact ⟨image,r.repeated down gain later image⟩

/-- A new contact at each time is unnecessary. A single trace
suffices until an exclusion, which cuts off both changes. -/
theorem retained (down : v.present < v.absent) {n m : Nat} (gain : 0 < r.joy n)
    (later : n ≤ m) (event : r.record m v.c.event) (length : Nat)
    (clear : ∀ j, j ≤ length → ¬ r.exclude (m+j) v.c.object) :
    (∀ j, j ≤ length → r.remembers (m+j) ∧ r.onset (m+j) = r.onset n ∧ r.joy (m+j) = r.joy n) ∧
    (r.exclude (m+length+1) v.c.object → r.onset (m+length+1) = 0 ∧ r.joy (m+length+1) = 0) := by
  obtain ⟨images,stop⟩ := II.appearanceReport v.c.viewer v.c.a.ground event v.c.occurs v.c.causes length clear
  refine ⟨fun j le => r.repeated down gain (by omega) (images j le),fun last => ?_⟩
  have no : ¬ r.image (m+length+1) := stop last
  have gone : ¬ r.remembers (m+length+1) := fun mem => no ((r.recallIff _).mp mem).1
  simp [onset,joy,initial,final,gone,no]

end Recollection

/-- The viewer and the target of hatred must be the two bodies
in the display. We keep the two changes of power separate. -/
def Outlook.watches (v : Outlook X) (d : Display) :=
  HEq v.c.viewer.body d.viewer.body ∧ HEq v.c.object d.other

/-- III.47. The demonstration needs a response to the remaining
signs. The scholium instead identifies a renewed onset of pain in
the episode of joy and tests whether any deficit persists. -/
theorem residualJoy (v : Outlook X) (hate : v.prior false) (restored : v.c.restores) :
    (∀ d : Display, v.watches d → d.own.similar d.depicted → d.specific →
      let delight := v.reaction d.depicted d.shown
      (0 < delight.joy ↔ ∃ k ∈ v.tests,
        ¬ Fits (d.depicted.available d.shown) k ∧ Fits (d.depicted.available (fun _ => False)) k) ∧
      (0 < delight.joy → avoids d.observed ∧
        (0 < d.response.pain ↔ ∃ k, Fits (d.own.available (fun _ => False)) k ∧
          ¬ Fits (d.own.available d.received) k) ∧
        ((∀ c, d.shown c → ¬ d.inhibited c) → 0 < d.response.pain) ∧
        ((∀ c, d.shown c → d.inhibited c) → d.response.pain = 0))) ∧
    ∀ (r : Recollection v) (n : Nat),
      (0 < r.joy n ↔ r.image n ∧ r.linked n ∧ crosses v.tests r.after r.before) ∧
      r.joy n + r.remaining n = r.onset n ∧
      (0 < r.joy n → 0 < r.onset n ∧
        (0 < r.remaining n ↔ crosses v.tests 0 r.after) ∧
        (r.after = 0 → r.remaining n = 0) ∧
        ∀ m, n ≤ m → r.record m v.c.event → ¬ r.exclude m v.c.object →
          r.image m ∧ r.remembers m ∧ r.onset m = r.onset n ∧ r.joy m = r.joy n) := by
  constructor
  · intro d _ alike accurate delight
    have order := (outlookHate v hate restored d.depicted).2.1
    have see : 0 < delight.joy ↔ crosses v.tests (d.depicted.number d.shown)
        (d.depicted.number (fun _ => False)) := by
      rw [← order]
      change 0 < _ - _ ↔ _
      omega
    refine ⟨see.trans (d.depicted.newTest _ _ _),fun glad => ?_⟩
    have loss := (d.depicted.direction _).2.1.mpr (crossed _ _ _ (see.mp glad))
    have pain := (d.depicted.direction _).2.2.2.mpr loss
    have own := d.own.direction d.received
    refine ⟨loss,own.2.2.2.trans (own.2.1.trans ?_),fun free =>
      (imitationDisplay d alike accurate free).2.2.2.mpr pain,fun shut => ?_⟩
    · simp only [d.own.test,Nat.not_le]
      exact ⟨fun lt => ⟨_,Nat.le_refl _,lt⟩,by rintro ⟨_,le,lt⟩; exact Nat.lt_of_lt_of_le lt le⟩
    · have blank : d.received = fun _ => False := by
        funext c
        exact propext ⟨fun h => h.2.2 (shut c (accurate c h.2.1)),False.elim⟩
      apply Nat.eq_zero_of_not_pos
      intro positive
      have lt := own.2.1.mp (own.2.2.2.mp positive)
      rw [blank] at lt
      exact Nat.lt_irrefl _ lt
  · intro r n
    have down := (v.hates hate restored).2
    have law := r.accounting down n
    refine ⟨r.joyIff down n,law,fun glad =>
      ⟨by omega,r.residual down n glad,fun gone => ?_,fun _ => r.again down glad⟩⟩
    apply Nat.eq_zero_of_not_pos
    intro positive
    have lt := crossed _ _ _ ((r.residual down n glad).mp positive)
    omega

/-- Match the pictured powers in the recollection to the very
same loss that evokes contrary joy. Even if no imitative response
survives, the recollection still brings a renewed onset of pain. -/
theorem mixedRecall (v : Outlook X) (hate : v.prior false) (restored : v.c.restores)
    (d : Display) (same : v.watches d) (alike : d.own.similar d.depicted)
    (accurate : d.specific) (glad : 0 < (v.reaction d.depicted d.shown).joy)
    (r : Recollection v) (n : Nat) (image : r.image n) (paired : r.linked n)
    (start : r.before = d.depicted.number (fun _ => False))
    (finish : r.after = d.depicted.number d.shown) :
    r.joy n = (v.reaction d.depicted d.shown).joy ∧ 0 < r.onset n ∧
    ((∀ c, d.shown c → d.inhibited c) → d.response.pain = 0) ∧
    ((∀ c, d.shown c → ¬ d.inhibited c) → 0 < d.response.pain) := by
  obtain ⟨display,episodes⟩ := residualJoy v hate restored
  have linked := (r.recallIff n).mpr ⟨image,paired⟩
  have equal : r.joy n = (v.reaction d.depicted d.shown).joy := by
    simp only [Recollection.joy,Recollection.initial,Recollection.final,image,linked,
      ite_true,start,finish,Outlook.reaction]
  have shown := (display d same alike accurate).2 glad
  exact ⟨equal,((episodes r n).2.2 (equal.symm ▸ glad)).1,shown.2.2.2,shown.2.2.1⟩

end Ethica.Proofs.III
