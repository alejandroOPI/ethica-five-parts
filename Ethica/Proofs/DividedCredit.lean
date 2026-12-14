import Ethica.Proofs.Attribution

namespace Ethica.Proofs.III

open V

variable {T P Q X : Type} {c : Context T P X} {d : Context T Q X} {b : Bool}

/-- Each occurrence in the list is one unit of credit on that
part of the feeling. A cause may receive several units. -/
structure Division (c : Context T P X) (b : Bool) where
  units : T → List X
  support : ∀ t, c.feeling b t → ∀ x, x ∈ units t ↔ c.cause x t

namespace Division

variable [DecidableEq X] (u : Division c b) (v : Division d b) (x : X)

def share (t : T) := (u.units t).count x

def elsewhere (t : T) := (u.units t).countP (fun y => decide (y ≠ x))

noncomputable def strength (ts : List T) := amount (u.share x) (c.attachment x b) ts

theorem positive (t : T) (felt : c.feeling b t) :
    0 < u.share x t ↔ c.cause x t :=
  List.count_pos_iff.trans (u.support t felt x)

theorem other (t : T) (felt : c.feeling b t) :
    0 < u.elsewhere x t ↔ ∃ y, y ≠ x ∧ c.cause y t := by
  rw [elsewhere,List.countP_pos_iff]
  simp only [decide_eq_true_eq,u.support t felt]
  exact exists_congr fun _ => and_comm

theorem budget (t : T) : u.share x t + u.elsewhere x t = (u.units t).length := by
  unfold share elsewhere
  induction u.units t with
  | nil => rfl
  | cons y ys ih =>
    simp only [ne_eq,decide_not] at ih
    by_cases eq : y = x
    · subst y; simp; omega
    · simp [eq]; omega

theorem whole {r : ActImage X} (first : r.Represents x c b) (free : r.free x)
    (t : T) (felt : c.feeling b t) : u.share x t = (u.units t).length := by
  apply List.count_eq_length.mpr
  intro y mem
  have named := (u.support t felt y).mp mem
  exact (((first.names y).mp ⟨t,felt,named⟩).elim id (free.2 y)).symm

/-- With the agent credited on an entire part, adding a determinant
can still lower the agent's share there. The number of credits on
that part is held fixed, independently of their assignment. -/
theorem localLoss {r : ActImage X} (first : r.Represents x c b) (free : r.free x)
    (t : T) (felt : c.feeling b t) (now : d.feeling b t)
    (same : (v.units t).length = (u.units t).length) :
    u.share x t = v.share x t + v.elsewhere x t ∧
    (v.share x t < u.share x t ↔ ∃ y, y ≠ x ∧ d.cause y t) := by
  have sum := (u.whole x first free t felt).trans (same.symm.trans (v.budget x t).symm)
  exact ⟨sum,by rw [← v.other x t now]; omega⟩

theorem addAmount (f g : T → Nat) (part : T → Prop) (ts : List T) :
    amount (fun t => f t + g t) part ts = amount f part ts + amount g part ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [amount,ih]; split <;> omega

theorem sameAmount (f g : T → Nat) (part : T → Prop) (ts : List T)
    (eq : ∀ t, part t → f t = g t) : amount f part ts = amount g part ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [amount,ih]
    split
    · rw [eq _ (by assumption)]
    · rfl

noncomputable def total (ts : List T) :=
  amount (fun t => (u.units t).length) (c.feeling b) ts

/-- Count every unit once, including credit for others on parts
where the agent does not figure at all. -/
theorem account (ts : List T) :
    u.total ts = u.strength x ts + amount (u.elsewhere x) (c.feeling b) ts := by
  have zero (t) (felt : c.feeling b t) (no : ¬ c.cause x t) : u.share x t = 0 :=
    Nat.eq_zero_of_not_pos (mt (u.positive x t felt).mp no)
  unfold total strength
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [amount,ih]
    by_cases felt : c.feeling b t
    · have sum := u.budget x t
      by_cases yes : c.cause x t
      · simp [Context.attachmentIff,felt,yes]; omega
      · have := zero t felt yes
        simp [Context.attachmentIff,felt,yes]; omega
    · simp [Context.attachmentIff,felt]

/-- "Ex pari causa" can be weakened for the comparison of totals.
Even if the available credit grows, the agent loses exactly when
others receive more than the increase. -/
theorem threshold (same : ∀ t, d.feeling b t ↔ c.feeling b t)
    {r s : ActImage X} (first : r.Represents x c b) (second : s.Represents x d b)
    (free : r.free x) (forced : s.compelled x) (ts : List T) :
    let others := amount (v.elsewhere x) (d.feeling b) ts
    (v.strength x ts < u.strength x ts ↔ v.total ts < u.total ts + others) ∧
    (u.strength x ts < v.strength x ts ↔ u.total ts + others < v.total ts) := by
  intro others
  have all := (dividedAgency c d x b same r s first second free forced).1
  have start : u.strength x ts = u.total ts := by
    unfold strength total
    rw [show c.attachment x b = c.feeling b from funext fun t => propext (all t)]
    exact sameAmount _ _ _ _ (u.whole x first free)
  have finish : v.total ts = v.strength x ts + others := v.account x ts
  rw [start,finish]
  omega

/-- Conservation of the aggregate is sufficient even if some parts
grow at the expense of others. -/
theorem strictTotal (same : ∀ t, d.feeling b t ↔ c.feeling b t)
    {r s : ActImage X} (first : r.Represents x c b) (second : s.Represents x d b)
    (free : r.free x) (forced : s.compelled x)
    (ts : List T) (complete : ∀ t, c.feeling b t → t ∈ ts)
    (fixed : v.total ts = u.total ts) :
    v.strength x ts < u.strength x ts := by
  apply (u.threshold v x same first second free forced ts).1.mpr
  rw [fixed,Nat.lt_add_right_iff_pos,amountPositive]
  obtain ⟨y,ne,drives⟩ := forced
  obtain ⟨t,felt,named⟩ := (second.names y).mpr (Or.inr drives)
  exact ⟨t,complete t ((same t).mp felt),felt,(v.other x t felt).mpr ⟨y,ne,named⟩⟩

/-- III.48 accounts for every part that loses the agent outright.
Parts where the agent stays can also lose units to another cause.
The two losses are disjoint, even if the same cause gets both. -/
theorem balance (same : ∀ t, d.feeling b t ↔ c.feeling b t)
    {r s : ActImage X} (first : r.Represents x c b) (second : s.Represents x d b)
    (free : r.free x) (forced : s.compelled x)
    (fixed : ∀ t, c.feeling b t → (v.units t).length = (u.units t).length)
    (ts : List T) :
    let dropped := fun t => c.attachment x b t ∧ ¬ d.cause x t
    let retained := d.attachment x b
    u.strength x ts = v.strength x ts + amount (v.elsewhere x) retained ts +
      amount (u.share x) dropped ts ∧
    (v.strength x ts < u.strength x ts ↔
      ∃ t ∈ ts, d.feeling b t ∧ ∃ y, y ≠ x ∧ s.action y ∧ d.cause y t) := by
  intro dropped retained
  obtain ⟨all,_,_,_⟩ := dividedAgency c d x b same r s first second free forced
  have transfer (t) (felt : c.feeling b t) :
      d.cause x t ↔ c.cause x t ∧ ¬ ¬ d.cause x t := by
    have old := ((c.attachmentIff x b t).mp ((all t).mpr felt)).2
    exact ⟨fun yes => ⟨old,not_not_intro yes⟩,fun h => Classical.byContradiction h.2⟩
  have debit := ((p48 c d x b same).2.2.2 (fun t => ¬ d.cause x t)
    transfer).2.2.2 (u.share x) ts
  have rest (t) (h : retained t) : u.share x t = v.share x t + v.elsewhere x t := by
    have now := ((d.attachmentIff _ _ _).mp h).1
    have felt := (same t).mp now
    exact (u.localLoss v x first free t felt now (fixed t felt)).1
  have split := sameAmount (u.share x) (fun t => v.share x t + v.elsewhere x t) retained ts rest
  rw [addAmount] at split
  have total := debit.1
  rw [split] at total
  refine ⟨total,?_⟩
  unfold strength
  rw [total]
  have strict : ∀ a b c : Nat, a < a + b + c ↔ 0 < b ∨ 0 < c := by intros; omega
  rw [strict,amountPositive,amountPositive]
  constructor
  · rintro (⟨t,mem,kept,positive⟩|⟨t,mem,⟨was,no⟩,_⟩)
    · have felt := ((d.attachmentIff _ _ _).mp kept).1
      obtain ⟨y,ne,yes⟩ := (v.other x t felt).mp positive
      exact ⟨t,mem,felt,y,ne,((second.names y).mp ⟨t,felt,yes⟩).resolve_left ne,yes⟩
    · have felt := (same t).mpr ((all t).mp was)
      obtain ⟨y,yes⟩ := second.covered t felt
      have ne : y ≠ x := fun eq => no (eq ▸ yes)
      exact ⟨t,mem,felt,y,ne,((second.names y).mp ⟨t,felt,yes⟩).resolve_left ne,yes⟩
  · rintro ⟨t,mem,felt,y,ne,_,yes⟩
    by_cases kept : d.cause x t
    · exact Or.inl ⟨t,mem,(d.attachmentIff _ _ _).mpr ⟨felt,kept⟩,
        (v.other x t felt).mpr ⟨y,ne,yes⟩⟩
    · have old := (same t).mp felt
      exact Or.inr ⟨t,mem,⟨(all t).mpr old,kept⟩,
        (u.positive x t old).mpr (r.allParts x c b first free t old)⟩

/-- All parts occur in the comparison. The agent can retain every
part. Exclusive assignment at the level of parts is unnecessary. -/
theorem strict (same : ∀ t, d.feeling b t ↔ c.feeling b t)
    {r s : ActImage X} (first : r.Represents x c b) (second : s.Represents x d b)
    (free : r.free x) (forced : s.compelled x)
    (fixed : ∀ t, c.feeling b t → (v.units t).length = (u.units t).length)
    (ts : List T) (complete : ∀ t, c.feeling b t → t ∈ ts) :
    v.strength x ts < u.strength x ts := by
  obtain ⟨y,ne,drives⟩ := id forced
  obtain ⟨t,felt,named⟩ := (second.names y).mpr (Or.inr drives)
  exact (u.balance v x same first second free forced fixed ts).2.mpr
    ⟨t,complete t ((same t).mp felt),felt,y,ne,drives,named⟩

end Division
end Ethica.Proofs.III
