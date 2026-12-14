import Ethica.Proofs.Sight

namespace Ethica.Proofs.III

variable {X Y F Z H M W O : Type} {g : Gift X Y F}
  {cases : W → Requital g Z H}

/-- The acting subject, their recruitment of distinct responses,
and which initiated services could get through to the giver.
Nothing here guarantees that the gratitude would be observed. -/
structure Channel (r : Requital g Z H) (M : Type) where
  openTo : r.q.c.a.Entity → Prop
  relief : r.q.c.restores
  damage : r.q.danger.loss
  restore : r.q.danger.restores
  acts : Recruitment r.q.c M
  production : I.Production r.q.c.a.frame
  laws : Embodiment acts.life acts.order production
  up : acts.separate true (r.q.c.option true)
  down : acts.separate false (r.q.danger.option true)

namespace Notice

variable (r : Notice cases O) (line : ∀ w, Channel (cases w) M)

def records := ∀ w v, r.signal w = r.signal v →
  ((cases w).arrives (line w).openTo ↔ (cases v).arrives (line v).openTo)

/-- Exact cost of inferring an ungrateful reception from silence
in every case. No converse about the motives for a delivered
service is needed, and a tie still permits a delivery. -/
theorem silenceIff (seen : r.records line) :
    (∀ w, ¬ (cases w).arrives (line w).openTo → r.sees w) ↔
    ∀ w, (cases w).grateful →
      ((cases w).q.deter → (cases w).q.cost ≤ (cases w).q.motiveSize true) ∧
      ∃ u, (cases w).q.act.begins true u ∧ (line w).openTo u := by
  have exactTest (w) (thanks : (cases w).grateful) :
      (cases w).arrives (line w).openTo ↔
      ((cases w).q.deter → (cases w).q.cost ≤ (cases w).q.motiveSize true) ∧
      ∃ u, (cases w).q.act.begins true u ∧ (line w).openTo u := by
    let l := line w
    have defeat := ((cases w).conflict thanks l.relief l.damage l.restore l.acts
      l.laws l.up l.down).2.2.1
    apply and_congr_left
    intro _
    exact ⟨fun wins deters => Nat.le_of_not_gt fun bigger =>
      defeat.mpr ⟨deters,bigger⟩ wins,fun safe => Classical.byContradiction fun no =>
        Nat.not_lt_of_ge (safe (defeat.mp no).1) (defeat.mp no).2⟩
  constructor
  · intro rule w thanks
    exact (exactTest w thanks).mp (Classical.byContradiction fun absent =>
      (r.certainty w (rule w absent)).1 thanks)
  · intro safe w absent
    exact (r.seesIff w).mpr fun v eq thanks =>
      absent ((seen w v eq).mpr ((exactTest v thanks).mpr (safe v thanks)))

end Notice
end Ethica.Proofs.III
