import Ethica.Proofs.Remedies

namespace Ethica.Proofs.V

variable {X K S O : Type}

def visits (cue : X → Bool) (days : List X) := (days.filter cue).length

theorem countUnion (old extra : X → Bool) (days : List X) :
    visits (fun d => old d || extra d) days = visits old days +
      visits (fun d => !old d && extra d) days := by
  unfold visits
  induction days with
  | nil => rfl
  | cons d ds ih =>
    cases h : old d <;> cases g : extra d <;>
      simp only [List.filter_cons,h,g] <;> simp <;> omega

/-- Several concurrent cues can occupy more attention on the same
day. Frequency, by contrast, counts that day only once. -/
def impact (cue : X → Bool) (amount : Nat) (d : X) := if cue d then [amount] else []

theorem p11 (old extra : X → Bool) (days : List X) :
    let both := fun d => old d || extra d
    visits old days ≤ visits both days ∧
    (visits old days < visits both days ↔ ∃ d ∈ days, old d = false ∧ extra d = true) ∧
    ∀ d, extra d = true → ∀ n m, 0 < m →
      (impact old n d).sum < (impact extra m d ++ impact old n d).sum := by
  intro both
  have partition : visits both days = _ := countUnion old extra days
  rw [partition]
  refine ⟨Nat.le_add_right _ _,?_,fun d onCue n m pos =>
    p8 _ _ ⟨m,by simp [impact,onCue],pos⟩⟩
  rw [Nat.lt_add_right_iff_pos]
  simp only [visits,List.length_pos_iff]
  constructor
  · intro nonempty
    obtain ⟨d,inList⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨d,by simpa using List.mem_filter.mp inList⟩
  · rintro ⟨d,inList,off,onCue⟩ empty
    have found : d ∈ days.filter (fun v => !old v && extra v) :=
      List.mem_filter.mpr ⟨inList,by simp [off,onCue]⟩
    simp [empty] at found

theorem coverage (weak strong : X → Bool) (days : List X)
    (included : ∀ d, weak d = true → strong d = true) :
    visits weak days ≤ visits strong days ∧
    (visits weak days < visits strong days ↔ ∃ d ∈ days, weak d = false ∧ strong d = true) := by
  have eq : (fun d => weak d || strong d) = strong := by
    funext d
    cases h : weak d
    · rfl
    · exact (included d h).symm
  have result := p11 weak strong days
  have first := result.1
  have second := result.2.1
  rw [eq] at first second
  exact ⟨first,second⟩

/-- The target is none. Some k is a cue. The test starts a new
episode with no surviving trace of direct contact with the target. -/
def episode (target : Prop) (paired returns : K → Prop) : Nat → Option K → Prop
  | 0, none => target
  | 0, some k => paired k
  | 1, some k => returns k
  | _, _ => False

noncomputable def revived (target : Prop) (paired returns : K → Prop) : Bool := by
  classical
  exact decide (II.Recalled (episode target paired returns) (fun _ _ => True) 1 none)

theorem recallIff (target : Prop) (paired returns : K → Prop) :
    revived target paired returns = true ↔ target ∧ ∃ k, paired k ∧ returns k := by
  classical
  rw [revived,decide_eq_true_eq]
  constructor
  · rintro ⟨cue,trace,stored⟩
    have contact : episode target paired returns 1 cue := by
      cases trace with
      | contact yes => exact yes
      | retained _ no => exact (no trivial).elim
    rcases stored with before | together
    · exact before.elim
    cases cue
    · exact contact.elim
    · exact ⟨together.2,_,together.1,contact⟩
  · rintro ⟨met,k,together,again⟩
    exact II.memoryReport (cue := some k) (t := 0) Nat.zero_lt_one ⟨together,met⟩ (.contact again)

/-- In each trial a question is rehearsed when attended to and
answerable. A separate image may accompany it and later return. -/
noncomputable def joined (view : X → S → O) (attend paired : X → Prop)
    (q : S → Prop) (d : X) :=
  revived (attend d ∧ IV.exercises (view d) q) (fun _ : Unit => paired d) (fun _ => True)

theorem joinedIff (view : X → S → O) (attend paired : X → Prop)
    (q : S → Prop) (d : X) :
    joined view attend paired q d = true ↔ attend d ∧ paired d ∧ IV.Run (view d) q := by
  rw [joined,recallIff,IV.exerciseIff]
  exact ⟨fun ⟨⟨focus,run⟩,_,pair,_⟩ => ⟨focus,pair,run⟩,
    fun ⟨focus,pair,run⟩ => ⟨⟨focus,run⟩,(),pair,trivial⟩⟩

theorem p12 (base : S → O) (view : X → S → O) (shared : ∀ d, IV.Refines (view d) base)
    (attend paired : X → Prop) (clear cloudy : S → Prop)
    (common : IV.Run base clear) (particular : ¬ IV.Run base cloudy) (days : List X) :
    let easier := visits (joined view attend paired clear) days
    let harder := visits (joined view attend paired cloudy) days
    harder ≤ easier ∧
    (harder < easier ↔ ∃ d ∈ days, attend d ∧ paired d ∧ ¬ IV.Run (view d) cloudy) ∧
    (∀ d, d ∈ days → attend d → paired d → IV.Refines base (view d) → harder < easier) := by
  intro easier harder
  have runs (d : X) : IV.Run (view d) clear :=
    ((IV.rationalQuestions base (view d)).1 _).mpr fun s t same =>
      (IV.executable _ _).mp common s t (shared d s t same)
  have included (d : X) (h : joined view attend paired cloudy d = true) :
      joined view attend paired clear d = true := by
    obtain ⟨focus,met,_⟩ := (joinedIff _ _ _ _ _).mp h
    exact (joinedIff _ _ _ _ _).mpr ⟨focus,met,runs d⟩
  obtain ⟨weak,strict⟩ := coverage _ _ days included
  have criterion : harder < easier ↔
      ∃ d ∈ days, attend d ∧ paired d ∧ ¬ IV.Run (view d) cloudy := by
    refine strict.trans ⟨?_,?_⟩
    · rintro ⟨d,mem,no,yes⟩
      obtain ⟨focus,met,_⟩ := (joinedIff _ _ _ _ _).mp yes
      exact ⟨d,mem,focus,met,fun run => Bool.false_ne_true
        (no.symm.trans ((joinedIff _ _ _ _ _).mpr ⟨focus,met,run⟩))⟩
    · rintro ⟨d,mem,focus,met,cannot⟩
      refine ⟨d,mem,?_,(joinedIff _ _ _ _ _).mpr ⟨focus,met,runs d⟩⟩
      cases h : joined view attend paired cloudy d
      · rfl
      · exact (cannot ((joinedIff _ _ _ _ _).mp h).2.2).elim
  refine ⟨weak,criterion,fun d mem focus met back => criterion.mpr ⟨d,mem,focus,met,?_⟩⟩
  exact fun run => particular ((IV.executable _ _).mpr fun s t same =>
    (IV.executable _ _).mp run s t (back s t same))

/-- The target was registered in both trials. Only the set of
images accompanying it changes. -/
theorem p13 (old extra : K → Prop) (returns : X → K → Prop) (days : List X) :
    let before := fun d => revived True old (returns d)
    let after := fun d => revived True (fun k => old k ∨ extra k) (returns d)
    visits before days ≤ visits after days ∧
    (visits before days < visits after days ↔
      ∃ d ∈ days, (¬ ∃ k, old k ∧ returns d k) ∧ ∃ k, extra k ∧ returns d k) := by
  intro before after
  have included (d) (hit : before d = true) : after d = true := by
    obtain ⟨_,k,was,again⟩ := (recallIff _ _ _).mp hit
    exact (recallIff _ _ _).mpr ⟨trivial,k,Or.inl was,again⟩
  obtain ⟨weak,strict⟩ := coverage before after days included
  refine ⟨weak,strict.trans ⟨?_,?_⟩⟩
  · rintro ⟨d,mem,off,onCue⟩
    have absent : ¬ ∃ k, old k ∧ returns d k := fun hit =>
      Bool.false_ne_true (off.symm.trans ((recallIff _ _ _).mpr ⟨trivial,hit⟩))
    obtain ⟨_,k,was,again⟩ := (recallIff _ _ _).mp onCue
    exact ⟨d,mem,absent,k,was.resolve_left (fun h => absent ⟨k,h,again⟩),again⟩
  · rintro ⟨d,mem,absent,k,added,again⟩
    refine ⟨d,mem,?_,(recallIff _ _ _).mpr ⟨trivial,k,Or.inr added,again⟩⟩
    cases h : before d
    · rfl
    · exact (absent ((recallIff _ _ _).mp h).2).elim

end Ethica.Proofs.V
