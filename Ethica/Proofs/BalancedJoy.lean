import Ethica.Proofs.PreservingForm
import Ethica.Proofs.DirectValue
import Ethica.Proofs.Reprise

namespace Ethica.Proofs.IV

open I II III III.PowerVariation II.BodilyDispositions PreservingForm WiderCapacity

variable {P X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {r : CausalAccount f} {panel : X → Prop} {d d' : Trials o Unit}
  {a b c : Rhythm P}

namespace BalancedJoy

/-- All parts rise by one proportion, allowing a fractional
multiplier. No upper bound on its numerator enters the test. -/
def rise (a b : Rhythm P) :=
  ∃ n m : Nat, 0 < m ∧ m < n ∧ ∀ j, a.runs j * n = b.runs j * m

theorem scaled (up : rise a b) : Ratio a b ∧ ∀ j, a.runs j < b.runs j := by
  obtain ⟨n,m,pos,larger,same⟩ := up
  constructor
  · intro j k
    exact (synchronization j a b).mp ⟨n,m,Nat.lt_trans pos larger,pos,same⟩ j k
  intro j
  have more := Nat.mul_lt_mul_of_pos_left larger (a.moving j)
  rw [same] at more
  exact Nat.lt_of_mul_lt_mul_right more

/-- Equal absolute increments have a different preservation law. -/
theorem added {n : Nat} (pos : 0 < n) (add : ∀ j, b.runs j = a.runs j + n) :
    Ratio a b ↔ ∀ j k, a.runs j = a.runs k := by
  constructor
  · intro ok j k
    have eq := ok j k
    rw [add j,add k,Nat.mul_add,Nat.add_mul,Nat.mul_comm n] at eq
    exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel eq)
  intro same j k
  rw [add j,add k,same j k,Nat.mul_comm]

/-- A fixed range of external opportunities. Some exercises
require a certain throughput in each part and coordination at
particular interfaces. The form a is the original calibration. -/
structure Offers (X P : Type) where
  offered : X → Prop
  load : X → P → Nat
  uses : X → P → P → Prop

variable (s : Offers X P)

def available (a b : Rhythm P) (e : X) :=
  s.offered e ∧ (∀ j, s.load e j ≤ b.runs j) ∧ works s.uses a b e

def matchesAt (a b : Rhythm P) (d : Trials o Unit) :=
  ∀ e, repertoire d.event o.subject e ↔ available s a b e

/-- Excess would disable an exercise already possible at a
lower level. Raising all rates in proportion never does so,
even after further changes in the same proportionate manner. -/
def excess (a b c : Rhythm P) :=
  ∃ e, available s a b e ∧ ¬ available s a c e

theorem noExcess (up : rise b c) : ¬ excess s a b c := by
  obtain ⟨ratio,more⟩ := scaled up
  rintro ⟨e,⟨offer,fit,works⟩,no⟩
  refine no ⟨offer,fun j => Nat.le_trans (fit _) (Nat.le_of_lt (more _)),?_⟩
  intro j k use
  have eq := works j k use
  unfold balanced at eq ⊢
  apply Nat.eq_of_mul_eq_mul_right (b.moving j)
  calc
    _ = a.runs j * (b.runs j * c.runs k) := by ac_rfl
    _ = a.runs j * (c.runs j * b.runs k) := by rw [ratio j k]
    _ = c.runs j * (a.runs j * b.runs k) := by ac_rfl
    _ = c.runs j * (b.runs j * a.runs k) := by rw [eq]
    _ = _ := by ac_rfl

/-- When no part slows, the original tests still possible are
exactly those passing IV.39's interface checks. -/
theorem oldTests (initial : matchesAt s a a d) (later : matchesAt s a b d')
    (room : ∀ j, a.runs j ≤ b.runs j) (e : X) :
    repertoire (DirectValue.common d d').event o.subject e ↔
      repertoire d.event o.subject e ∧ works s.uses a b e := by
  constructor
  · rintro ⟨t,hit,old⟩
    exact ⟨old,((later e).mp ⟨t,hit⟩).2.2⟩
  rintro ⟨old,work⟩
  obtain ⟨offer,fit,_⟩ := (initial e).mp old
  obtain ⟨t,hit⟩ := (later e).mpr ⟨offer,fun j => Nat.le_trans (fit j) (room j),work⟩
  exact ⟨t,hit,old⟩

/-- With interface coverage, equality on just the inherited
perceptions detects preservation without excluding fresh ones. -/
theorem formIff (h : Ground f) (before : TrialsOfPower d r panel)
    (after : TrialsOfPower d' r panel) (initial : matchesAt s a a d)
    (later : matchesAt s a b d') (room : ∀ j, a.runs j ≤ b.runs j)
    (links : covers (repertoire d.event o.subject) s.uses) :
    Ratio a b ↔ d.bodily o.subject = (DirectValue.common d d').bodily o.subject := by
  have laws (t) : Registration ((DirectValue.common d d').during t) r
      ((DirectValue.common d d').event t) := by
    have active := after.reg.laws t
    exact ⟨fun x e obj hit => active.dated x e obj hit.1,
      fun x e obj hit => active.active x e obj hit.1,
      fun x e obj hit => active.stable x e obj hit.1⟩
  exact PreservingForm.bodilyIff _ _ h before.reg laws a b s.uses
    (oldTests s initial later room) links

theorem inherited (initial : matchesAt s a a d) (later : matchesAt s a b d')
    (up : rise a b) :
    ∀ e, repertoire d.event o.subject e → repertoire d'.event o.subject e :=
  fun e on => (later _).mpr (Classical.byContradiction fun off =>
    noExcess s up ⟨e,(initial _).mp on,off⟩)

/-- Raising all rates need not enlarge the repertoire. With a
finite initial panel, joy requires exactly a new feasible exercise. -/
theorem onset (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (initial : matchesAt s a a d) (later : matchesAt s a b d')
    (up : rise a b) {n : Nat} (limited : Capacity (bodily d r panel) n) :
    moreWays (thinking d r panel) (thinking d' r panel) ↔
      ∃ e, panel e ∧ available s a b e ∧ ¬ available s a a e := by
  have test (t : Trials o Unit) (power : TrialsOfPower t r panel)
      (e) (key : panel e) : bodily t r panel e ↔ repertoire t.event o.subject e :=
    ⟨power.observed _,fun hit => ⟨key,(),member need key (DirectValue.actual power hit)⟩⟩
  constructor
  · intro joy
    obtain ⟨e,extra,off⟩ := SupportForImages.witness (DirectValue.restored h need before after joy)
    exact ⟨e,extra.1,(later e).mp (after.observed _ extra),fun was =>
      off ((test d before _ extra.1).mpr ((initial e).mpr was))⟩
  rintro ⟨e,key,on,off⟩
  have keep (u) (good : bodily d r panel u) : bodily d' r panel u :=
    (test d' after u good.1).mpr (inherited s initial later up u (before.observed _ good))
  have more := adjoinMovement limited.1 keep ((test d' after e key).mpr ((later _).mpr on))
    (fun was => off ((initial e).mp (before.observed _ was)))
  exact ⟨n+1,(thresholds h need after _).mp more,
    fun same => Nat.not_succ_le_self n (limited.2 _ ((thresholds h need before _).mpr same))⟩

/-- Melancholy. Even without exact proportion in the decline,
no part's threshold can be newly met. All the original interfaces
were already balanced. The smaller range loses an answer. -/
theorem melancholy (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (initial : matchesAt s a a d) (later : matchesAt s a b d')
    (lower : ∀ j, b.runs j ≤ a.runs j)
    (sad : moreWays (thinking d' r panel) (thinking d r panel)) :
    increase d' d o.subject (fun y w => f.holds w y) ∧
    ¬ increase d d' o.subject (fun y w => f.holds w y) := by
  apply DirectValue.gain h need after before sad
  intro e on
  obtain ⟨offer,fit,_⟩ := (later e).mp on
  exact (initial _).mpr ⟨offer,fun j => Nat.le_trans (fit j) (lower j),fun _ _ _ => rfl⟩

end BalancedJoy
open BalancedJoy

/-- IV.42. The all-part condition is applied to the rates of
transmission. The joy is an actual transition as in III.11.
Nothing is assumed about how much further amplification costs
outside the family of offers held fixed in the comparison. -/
theorem p42 (s : Offers X P) (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (initial : matchesAt s a a d) (later : matchesAt s a b d')
    (up : rise a b) (joy : moreWays (thinking d r panel) (thinking d' r panel)) :
    Ratio a b ∧ (∀ j, a.runs j < b.runs j) ∧
    ¬ excess s a a b ∧ (∀ c, rise b c → ¬ excess s a b c) ∧
    increase d d' o.subject (fun y w => f.holds w y) ∧
    ¬ increase d' d o.subject (fun y w => f.holds w y) := by
  obtain ⟨ratio,more⟩ := scaled up
  exact ⟨ratio,more,noExcess s up,fun _ further => noExcess s further,
    DirectValue.gain h need before after joy (inherited s initial later up)⟩

end Ethica.Proofs.IV
