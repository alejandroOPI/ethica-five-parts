import Ethica.Proofs.AssociatedImages

namespace Ethica.Proofs.III.ImageCessation

open I II Imagery BodilyDispositions Coactivation

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {body x e : X}
  {marks : X → K → Prop} {excludes : X → X → Prop} {t n : Nat}

/-- The loss of a particular image can have either explanation.
A perceived affection now excludes its object, or the carriers of
at least one of its marks have run out. Both can happen at once. -/
theorem lossIff (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e)
    (b : Balance d body marks)
    (here : presents d body marks excludes t e n x) :
    ¬ presents d body marks excludes t e (n+1) x ↔
      (∃ z, d.event (n+1) body z ∧ (d.during (n+1)).sees (i.idea z) ∧ excludes z x) ∨
      ∃ k, marks e k ∧ b.outgoing n k = b.count n k + b.incoming n k := by
  have marked := here.2.2.2.2.2.2.1
  have step := Nat.le.step here.1
  constructor
  · intro gone
    by_cases stop : veto d body excludes (n+1) x
    · obtain ⟨z,ev,against⟩ := stop
      exact .inl ⟨z,ev,d.represented h reg _ _ ev,against⟩
    right
    apply Classical.byContradiction
    intro remain
    apply gone
    apply (II.p17 d h reg hit (.inr rfl) marked step stop).mpr
    intro k key
    apply (b.visible _ _).mpr
    have balance := b.book n k
    have ne : b.outgoing n k ≠ b.count n k + b.incoming n k :=
      fun eq => remain ⟨k,key,eq⟩
    exact Nat.pos_of_ne_zero (fun zero => ne (by simpa [zero] using balance))
  · rintro (⟨z,ev,seen,against⟩|⟨k,mark,lost⟩) image
    · exact image.2.2.2.2.2.2.2.2 ⟨z,ev,seen,against⟩
    · obtain ⟨z,ev,_,matchKey⟩ := image.2.2.2.2.2.2.2.1 k mark
      have active := (b.visible _ _).mp ⟨z,ev,matchKey⟩
      have balance := b.book n k
      omega

/-- A surplus of past carriers can be drawn down. One-for-one
replacement of each departing carrier is unnecessary. -/
theorem firstBreak (h : Ground f) (reg : d.Registered r body)
    (hit : contact d.event r d.date t body x e) (b : Balance d body marks)
    (here : presents d body marks excludes t e n x)
    (keep : ∀ k, marks e k → b.outgoing n k < b.count n k + b.incoming n k) :
    ¬ presents d body marks excludes t e (n+1) x ↔ veto d body excludes (n+1) x := by
  constructor
  · intro no
    rcases (lossIff d h reg hit b here).mp no with ⟨z,ev,_,stop⟩|⟨k,key,eq⟩
    · exact ⟨z,ev,stop⟩
    exact (Nat.ne_of_lt (keep k key) eq).elim
  · exact defeated d h reg

/-- Recalling a companion of a cue can supply an excluding
affection. The cue is tested before the exclusion takes effect. One diagnostic
mark on a current carrier of the companion suffices. -/
theorem byMemory {cue y start : X} {past : Nat}
    {code : X → X → K → Prop} (h : Ground f) (reg : d.Registered r body)
    (a : Archive X K) (before : past < n+1) (met : a.met past cue)
    (input : recorded d r body a code past)
    (original : ∀ k, code cue start k ↔ a.code cue k)
    (cut : ∀ k, a.pattern past k → a.depth k ≤ a.impacts past k)
    (keep : ∀ k, a.pattern past k → ∀ u, past < u → u ≤ n+1 → ¬ a.erased past u k)
    (link : coupled d body a code (n+1) cue)
    (trigger : presents d body (code cue) (fun _ _ => False) past start (n+1) cue)
    (other : a.met past y) (clear : ¬ veto d body excludes (n+1) y)
    (sign : ∃ j, a.code y j ∧ ∀ z, d.event (n+1) body z → code y z j → excludes z x)
    (here : presents d body marks excludes t e n x) :
    (∃ z, contact d.event r d.date past body y z ∧
      presents d body (code y) excludes past z (n+1) y) ∧
    veto d body excludes (n+1) x ∧ ¬ presents d body marks excludes t e (n+1) x ∧
    y ≠ x ∧ ¬ veto d body excludes n x := by
  obtain ⟨u,meeting,image⟩ := II.p18 d h reg a before met input original cut keep link
    trigger y other (by rintro ⟨_,_,no⟩; exact no)
  have final : presents d body (code y) excludes past u (n+1) y := by
    obtain ⟨le,ev,seen,on,inc,needs,marked,all,_⟩ := image
    exact ⟨le,ev,seen,on,inc,needs,marked,all,fun ⟨z,hit,_,veto⟩ => clear ⟨z,hit,veto⟩⟩
  obtain ⟨k,key,excludesNow⟩ := sign
  have probe (k) (key : a.code cue k) : carries d body (code cue) (n+1) k := by
    obtain ⟨z,ev,_,matchKey⟩ := trigger.2.2.2.2.2.2.2.1 k ((original k).mpr key)
    exact ⟨z,ev,matchKey⟩
  obtain ⟨z,ev,mark⟩ := link probe y k key (replay a before met cut keep y other k key)
  have stop : veto d body excludes (n+1) x := ⟨z,ev,excludesNow z ev mark⟩
  exact ⟨⟨u,meeting,final⟩,stop,defeated d h reg stop,fun eq => clear (eq.symm ▸ stop),
    fun early => defeated d h reg early here⟩

end Ethica.Proofs.III.ImageCessation
