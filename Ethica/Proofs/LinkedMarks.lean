import Ethica.Proofs.SharedPreference

namespace Ethica.Proofs.III.LinkedMarks

open SharedPreference ApprovalEffort

variable {T K U X F : Type} {x : X} {b : Bool}
  (m : SharedPreference.Memory T K) (uses : K → U → Prop)

/-- A mark requires all its supports. Damage is applied to supports,
so marks can disappear together. -/
def erased (gone : U → Prop) (k : K) := ∃ u, uses k u ∧ gone u

def supports (s : Nat) (u : U) := ∃ k, m.needs s k ∧ uses k u

def firmer (old next : Nat → Prop) :=
  (∀ gone, m.holds old (erased uses gone) → m.holds next (erased uses gone)) ∧
    ∃ gone, m.holds next (erased uses gone) ∧ ¬ m.holds old (erased uses gone)

def independent (t : Nat) (old : Nat → Prop) :=
  ¬ ∃ s, old s ∧ m.intact s ∧ ∀ u, supports m uses s u → supports m uses t u

theorem available (s : Nat) (gone : U → Prop) :
    (m.damaged (erased uses gone)).responds m.now (m.cue s) s ↔
      m.intact s ∧ ∀ u, supports m uses s u → ¬ gone u := by
  rw [m.available]
  constructor
  · exact fun ⟨all,kept⟩ => ⟨all,fun u ⟨k,mem,need⟩ gone => kept k mem ⟨u,need,gone⟩⟩
  · exact fun ⟨all,kept⟩ => ⟨all,fun k mem ⟨u,need,gone⟩ => kept u ⟨k,mem,need⟩ gone⟩

/-- The most severe damage compatible with retaining the report
removes just the supports outside its requirements. -/
theorem exactTest (t : Nat) (old : Nat → Prop) (reason : Prop) :
    firmer m uses old (Memory.add old t reason) ↔
      reason ∧ m.intact t ∧ independent m uses t old := by
  constructor
  · rintro ⟨_,gone,⟨s,prior|⟨rfl,why⟩,hit⟩,miss⟩
    · exact (miss ⟨s,prior,hit⟩).elim
    obtain ⟨all,kept⟩ := (available m uses _ _).mp hit
    refine ⟨why,all,?_⟩
    rintro ⟨j,former,live,sub⟩
    exact miss ⟨j,former,(available m uses _ _).mpr ⟨live,fun u mem => kept u (sub u mem)⟩⟩
  rintro ⟨why,all,fresh⟩
  let damage := fun u => ¬ supports m uses t u
  refine ⟨fun gone ok => (m.survives _ _ _ _).mpr (.inl ok),damage,
    ⟨t,.inr ⟨rfl,why⟩,(available m uses _ _).mpr ⟨all,fun _ mem bad => bad mem⟩⟩,?_⟩
  rintro ⟨j,prior,hit⟩
  obtain ⟨live,kept⟩ := (available m uses j damage).mp hit
  exact fresh ⟨j,prior,live,fun u mem => Classical.byContradiction (kept u mem)⟩

theorem report (u : Audience F x) (regard : Audience.reacts b u.depicted)
    (label : u.Y → Option X) (old : Nat → Prop) (t : Nat) :
    firmer m uses old (Memory.add old t ((episode u label).attachment x b ())) ↔
      identifies u label x ∧ m.intact t ∧ independent m uses t old := by
  rw [exactTest, attached u label regard]

/-- A support private to each mark suffices to realize every
pattern of losses, even when other supports are shared. -/
theorem realize (privateTo : ∀ k, ∃ u, uses k u ∧ ∀ j, uses j u → j = k)
    (lost : K → Prop) : ∃ gone, erased uses gone = lost := by
  refine ⟨fun u => ∀ k, uses k u → lost k,funext fun k => propext ⟨?_,?_⟩⟩
  · exact fun ⟨u,need,hit⟩ => hit k need
  intro hit
  obtain ⟨u,need,only⟩ := privateTo k
  exact ⟨u,need,fun j mem => (only j mem).symm ▸ hit⟩

theorem privateIff :
    (∀ lost, ∃ gone, erased uses gone = lost) ↔
      ∀ k, ∃ u, uses k u ∧ ∀ j, uses j u → j = k := by
  refine ⟨?_,realize uses⟩
  intro all k
  obtain ⟨gone,eq⟩ := all (· = k)
  obtain ⟨u,need,hit⟩ : erased uses gone k := by rw [eq]
  exact ⟨u,need,fun j mem => show (fun z => z = k) j from
    eq ▸ (show erased uses gone j from ⟨u,mem,hit⟩)⟩

end Ethica.Proofs.III.LinkedMarks
