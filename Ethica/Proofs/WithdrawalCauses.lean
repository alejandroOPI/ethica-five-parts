import Ethica.Proofs.Withdrawal
import Ethica.Proofs.EssentialInputs

namespace Ethica.Proofs.III.Withdrawal

open I II PartII PartIII PowerVariation HelpfulImage StrengthOfDesire StrengthOfDesire.Circuit
open KindsOfAffect ActiveLimit ActiveJoy OriginOfAction EssentialInputs

section Laws
variable {X A W Act K : Type} {f : Frame X A W} {p : Production f}
  {t : History f W Act} {m : Mechanism f Act K Prop} {w v : W} {a b : X × K}

/-- An intervention on a rule. Each row is taken intact from one
of the two trials. The assignments need not be complete histories.
Only the selected row changes, from its earlier to its later value.
The output then takes its earlier and later values in that order. -/
def switches (t : History f W Act) (m : Mechanism f Act K Prop)
    (w v : W) (a b : X × K) :=
  value t m b.1 b.2 w ≠ value t m b.1 b.2 v ∧
  ∃ u z : X → K → Prop → Prop,
    (∀ x k, (x,k) ≠ a → u x k = z x k ∧
      (u x k = Readout t m w x k ∨ u x k = Readout t m v x k)) ∧
    u a.1 a.2 = Readout t m w a.1 a.2 ∧ z a.1 a.2 = Readout t m v a.1 a.2 ∧
    m.answer (t.source w) b.1 b.2 u = value t m b.1 b.2 w ∧
    m.answer (t.source w) b.1 b.2 z = value t m b.1 b.2 v

theorem switches.effective (h : Ground f) (step : switches t m w v a b) :
    sensitive m a b ∧ Varies t m w v a := by
  obtain ⟨diff,u,z,rest,old,new,left,right⟩ := step
  have ne := fun eq => diff (left.symm.trans (Eq.trans eq right))
  obtain ⟨g,rooted⟩ := I.root h
  have rt : Root f (t.source w) := rooted.1.2 _ (t.divine w).1 ▸ rooted
  refine ⟨⟨_,rt,u,z,fun x k off => (rest x k off).1,ne⟩,?_⟩
  intro same
  apply ne
  apply congrArg
  funext x k
  by_cases hit : (x,k) = a
  · subst a
    exact old.trans ((funext fun d => propext (same d)).trans new.symm)
  exact (rest x k hit).1

private theorem otherAnswer {P Q R : Prop} (pq : P ≠ Q) (pr : P ≠ R) : R = Q := by
  apply propext
  exact ⟨fun r => Classical.byContradiction fun nq =>
    Classical.byCases (fun p : P => pr (propext (iff_of_true p r)))
      (fun np => pq (propext (iff_of_false np nq))),
    fun q => Classical.byContradiction fun nr =>
    Classical.byCases (fun p : P => pq (propext (iff_of_true p q)))
      (fun np => pr (propext (iff_of_false np nr)))⟩

/-- Move from the earlier assignment to a finite certificate for the
later answer. At the first change of answer the newly exchanged row
has to matter. No bound on the number of declared inputs is needed. -/
theorem findSwitch (h : Ground f) (finite : witnessed m)
    (diff : value t m b.1 b.2 w ≠ value t m b.1 b.2 v) :
    ∃ a, switches t m w v a b := by
  classical
  obtain ⟨_,rooted⟩ := I.root h
  have rt : Root f (t.source w) := rooted.1.2 _ (t.divine w).1 ▸ rooted
  have src := (rt.1.2 _ (t.divine v).1).symm
  let mix (l : List (X × K)) := fun x k =>
    if (x,k) ∈ l then Readout t m v x k else Readout t m w x k
  let eval (l) := m.answer (t.source w) b.1 b.2 (mix l)
  obtain ⟨keys,fixes⟩ := finite _ rt b.1 b.2 (Readout t m v)
  have done : value t m b.1 b.2 v = eval keys := by
    unfold value
    rw [← src]
    exact fixes _ fun x k mem => by simp [mix,mem]
  have changed : value t m b.1 b.2 w ≠ eval keys := fun eq => diff (eq.trans done.symm)
  clear done fixes
  induction keys with
  | nil => exact (changed (by simp [eval,mix,value])).elim
  | cons a l ih =>
    by_cases same : value t m b.1 b.2 w = eval l
    · have fresh : a ∉ l := by
        intro mem
        apply changed
        refine same.trans (congrArg (m.answer (t.source w) b.1 b.2) ?_)
        funext x k
        by_cases eq : (x,k) = a
        · simp [mix,eq,mem]
        simp [mix,eq]
      refine ⟨a,diff,mix l,mix (a::l),?_,by simp [mix,fresh],by simp [mix],
        same.symm,otherAnswer diff changed⟩
      intro x k off
      by_cases mem : (x,k) ∈ l <;> simp [mix,off,mem]
    exact ih same

/-- At the first term of each step we have an actual difference.
The stronger assertion at the edge tests a single intervention. -/
def trace (t : History f W Act) (m : Mechanism f Act K Prop) (w v : W)
    (b : X × K) (path : Nat → X × K) :=
  path 0 = b ∧ ∀ n, switches t m w v (path (n+1)) (path n) ∧
    (∀ links, supports m links → links (path (n+1)) (path n)) ∧
    Varies t m w v (path n)

/-- Trace the very question that changed through effective interventions.
Every edge occurs in every sufficient list of inputs for the rule. -/
theorem regress (h : Ground f) (op : Operation p t m) (finite : witnessed m)
    (diff : value t m b.1 b.2 w ≠ value t m b.1 b.2 v) :
    ∃ path, trace t m w v b path := by
  let D := {z : X × K // value t m z.1 z.2 w ≠ value t m z.1 z.2 v}
  have step (z : D) : ∃ u : D, switches t m w v u.val z.val := by
    obtain ⟨u,hit⟩ := findSwitch h finite z.property
    have ne : value t m u.1 u.2 w ≠ value t m u.1 u.2 v := by
      intro same
      apply (hit.effective h).2
      intro d
      rw [readIff h op,readIff h op,same]
    exact ⟨⟨u,ne⟩,hit⟩
  let path : Nat → D := Nat.rec (motive := fun _ => D) ⟨b,diff⟩
    (fun _ z => Classical.choose (step z))
  refine ⟨fun n => (path n).val,rfl,fun n => ?_⟩
  have hit := Classical.choose_spec (step (path n))
  refine ⟨hit,indispensable.mp (hit.effective h).1,?_⟩
  intro same
  exact (path n).property ((readIff h op _ _ _ _).mp
    ((same _).mp ((readIff h op _ _ _ _).mpr rfl))).symm

/-- Apply the crossing argument of III.4 to these same two trials.
Membership is explicit. Even an infinite chain may revisit a test. -/
theorem trace.boundary (h : Ground f) {inside : X → Prop} (own : inside b.1)
    {path : Nat → X × K} (tr : trace t m w v b path) :
    (∀ n, inside (path n).1) ∨
    ∃ y j, Enters (f := f) inside b.1 y ∧ Varies t m w v (y,j) ∧ Path f.cause y b.1 :=
  crossing (t := t) (m := m) h.cognition own path tr.1
    (fun n => ⟨(tr.2 n).2.1 _ (declared m),(tr.2 n).2.2⟩)

/-- The local restriction from III.4 suffices when the nature is
the same at the two trials. No change of the subject's lifetime is
inferred from the disappearance of one exercise. -/
theorem trace.outside {N : Type} {nature : X → W → N}
    (h : Ground f) {inside : X → Prop} (own : inside b.1)
    {path : Nat → X × K} (tr : trace t m w v b path)
    (same : nature b.1 w = nature b.1 v)
    (order : ¬ LocalDescent nature t m inside b.1 b.2) :
    ∃ y j, Enters (f := f) inside b.1 y ∧ Varies t m w v (y,j) ∧ Path f.cause y b.1 := by
  apply (tr.boundary h own).resolve_left
  intro all
  exact order ⟨w,v,same,path,tr.1,fun n =>
    ⟨all n,(tr.2 n).2.1 _ (declared m),(tr.2 n).2.2⟩⟩

end Laws

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {s t : Nat} {e : X}

/-- At a loss, the change of answer is a change of exercised input.
When replaying only the subject's contribution reproduces the loss,
that very input belongs to the mind. -/
theorem withdrawal (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e) :
    c.calls s t false e ∧
    (¬ mentalReplay d r s t e ↔ c.source e = o.subject) ∧
    r.exerts (d.date s) (i.idea (c.source e)) (i.idea e) ∧
    ¬ r.exerts (d.date t) (i.idea (c.source e)) (i.idea e) := by
  have gone := (congrFun (parallelChange c.ground c.need first.power last.power false) e).mp loss
  have check : panel e := gone.1.1
  have test := sufficesIff (first.standBy e check) (last.standBy e check) loss
  have call : c.calls s t false e := (c.callsIff first last check).mpr gone
  obtain ⟨early,_,rfl,_,_,a,ha,on⟩ := call.1 _ rfl
  obtain ⟨late,_,rfl,_,_,b,hb,off⟩ := call.2 _ rfl
  refine ⟨call,⟨fun no => test.mp (iff_of_false no loss.2),fun eq => mt (test.mpr eq).mp loss.2⟩,
    (c.reads e check _ a early.1.1 ha).mp (on.mpr rfl),?_⟩
  exact fun yes => Bool.false_ne_true (off.mp ((c.reads e check _ b late.1.1 hb).mpr yes))

theorem lostAnswer (call : c.calls s t false e) :
    value c.t c.m (i.idea o.subject) (c.wire e) (d.date s) ≠
      value c.t c.m (i.idea o.subject) (c.wire e) (d.date t) := by
  obtain ⟨_,_,rfl,_,_,on⟩ := call.1 _ rfl
  obtain ⟨_,_,rfl,_,_,off⟩ := call.2 _ rfl
  have yes := (readIff c.ground c.op _ _ _ _).mp on
  have no := (readIff c.ground c.op _ _ _ _).mp off
  exact fun eq => Bool.false_ne_true ((yes.symm.trans (eq.trans no)).mp rfl)

/-- Start at the exact input lost in thought, when the immediate
replay test identifies the subject as the withdrawing contributor. -/
theorem traceWithdrawal (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e) (off : ¬ mentalReplay d r s t e)
    (finite : witnessed c.m) :
    r.exerts (d.date s) (i.idea o.subject) (i.idea e) ∧
    ¬ r.exerts (d.date t) (i.idea o.subject) (i.idea e) ∧
    ∃ path, trace c.t c.m (d.date s) (d.date t) (i.idea o.subject,c.wire e) path := by
  obtain ⟨call,test,on,no⟩ := withdrawal c first last loss
  rw [test.mp off] at on no
  exact ⟨on,no,regress c.ground c.op finite (b := (i.idea o.subject,c.wire e))
    (lostAnswer c call)⟩

/-- Within a range of trials the occurrence of e is the only varying
observation. In one other failure every input that changed in the
actual passage retains its earlier value. No hidden input is specified. -/
def independentFailures (s t : Nat) (e : X) :=
  ∃ range : W → Prop,
    (∀ v, range v → (f.holds (d.date t) e ↔ f.holds v e) →
      view (d.during t) (d.date t) = view (d.during t) v) ∧
    ∃ v, range v ∧ ¬ f.holds v e ∧
      ∀ u j, c.m.uses (u,j) (i.idea o.subject,c.wire e) →
        value c.t c.m u j (d.date s) = value c.t c.m u j (d.date t) ∨
        value c.t c.m u j (d.date s) = value c.t c.m u j v

/-- The two failures have the same report. No row used to give the
answer differs from success on both failures. -/
theorem failedPair (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e) (fork : independentFailures c s t e) :
    c.calls s t false e ∧ ∃ v, view (d.during t) (d.date t) = view (d.during t) v ∧
      ∀ u j, c.m.uses (u,j) (i.idea o.subject,c.wire e) →
        value c.t c.m u j (d.date s) = value c.t c.m u j (d.date t) ∨
        value c.t c.m u j (d.date s) = value c.t c.m u j v := by
  obtain ⟨_,observe,v,within,off,split⟩ := fork
  have call := (withdrawal c first last loss).1
  rw [parallelChange c.ground c.need first.power last.power] at loss
  have absent : ¬ f.holds (d.date t) e :=
    fun yes => loss.2 ⟨loss.1.1,(),member c.need loss.1.1 yes⟩
  exact ⟨call,v,observe v within (iff_of_false absent off),split⟩

/-- The input missed in the alternative failure did not even change in
the actual transition. This argument works for infinitary laws too. -/
theorem retainedInput (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e) (fork : independentFailures c s t e)
    {links : X × c.K → X × c.K → Prop}
    (sub : ∀ a b, links a b → c.m.uses a b) (law : supports c.m links) :
    ∃ u j, links (u,j) (i.idea o.subject,c.wire e) ∧
      value c.t c.m u j (d.date s) = value c.t c.m u j (d.date t) ∧
      ¬ clear (d.during t) c.t c.m u j := by
  obtain ⟨call,v,same,split⟩ := failedPair c first last loss fork
  have other := ActiveLimit.settled c call v same
  apply Classical.byContradiction
  intro none
  obtain ⟨g,rt,_⟩ := I.totalOperation c.ground c.p c.op
  have eq : value c.t c.m (i.idea o.subject) (c.wire e) (d.date s) =
      value c.t c.m (i.idea o.subject) (c.wire e) v := by
    unfold value
    rw [rt.1.2 _ (c.t.divine (d.date s)).1,rt.1.2 _ (c.t.divine v).1]
    apply law g rt
    intro u j edge
    have agree : value c.t c.m u j (d.date s) = value c.t c.m u j v := by
      rcases split u j (sub _ _ edge) with held | kept
      · exact held.trans ((Classical.byContradiction (fun bad =>
          none ⟨u,j,edge,held,bad⟩) : clear (d.during t) c.t c.m u j) v same)
      exact kept
    funext z
    apply propext
    rw [readIff c.ground c.op,readIff c.ground c.op,agree]
  exact lostAnswer c call (eq.trans other.symm)

/-- III.59 on two failures of the same exercise from a common success.
No privileged producer, single-input probe or finiteness is assumed. -/
theorem familiesByFailures (first : c.Trial s) (last : c.Trial t)
    (family : Family) (felt : refers c s t e family)
    (fork : independentFailures c s t e) (acts : active c t e) :
    family = .joy ∨ family = .desire := by
  cases family with
  | joy => exact .inl rfl
  | desire => exact .inr rfl
  | pain =>
    obtain ⟨u,j,edge,_,hidden⟩ := retainedInput c first last felt fork
      (fun _ _ use => use) (declared c.m)
    exact (hidden ((activeIff c t e).mp acts u j edge)).elim

/-- With finite certificates, locate both failures on single rows.
Each row is indispensable to the same rule and each escapes the
observer. Only the first actually changed on this occasion. -/
theorem twoSwitches (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e) (fork : independentFailures c s t e)
    (finite : witnessed c.m) :
    ∃ v a b, view (d.during t) (d.date t) = view (d.during t) v ∧ a ≠ b ∧
      switches c.t c.m (d.date s) (d.date t) a (i.idea o.subject,c.wire e) ∧
      switches c.t c.m (d.date s) v b (i.idea o.subject,c.wire e) ∧
      ¬ clear (d.during t) c.t c.m a.1 a.2 ∧ ¬ clear (d.during t) c.t c.m b.1 b.2 ∧
      passion (d.during t) c.t c.m (i.idea o.subject) (c.wire e) ∧ ¬ active c t e := by
  obtain ⟨call,v,same,split⟩ := failedPair c first last loss fork
  have diff := lostAnswer c call
  have other := (ActiveLimit.settled c call) v same
  obtain ⟨a,left⟩ := findSwitch c.ground finite (b := (i.idea o.subject,c.wire e)) diff
  obtain ⟨b,right⟩ := findSwitch c.ground finite (b := (i.idea o.subject,c.wire e))
    (show value c.t c.m _ _ (d.date s) ≠ value c.t c.m _ _ v from
      fun eq => diff (eq.trans other.symm))
  have change {z : X × c.K} {u : W}
      (hit : switches c.t c.m (d.date s) u z (i.idea o.subject,c.wire e)) :
      value c.t c.m z.1 z.2 (d.date s) ≠ value c.t c.m z.1 z.2 u := by
    intro eq
    apply (hit.effective c.ground).2
    intro y
    rw [readIff c.ground c.op,readIff c.ground c.op,eq]
  have one := necessary (left.effective c.ground).1
  have two := necessary (right.effective c.ground).1
  have kept := (split _ _ one).resolve_left (change left)
  have fixed := (split _ _ two).resolve_right (change right)
  have ne : a ≠ b := by
    rintro rfl
    exact change left fixed
  have hidden : ¬ clear (d.during t) c.t c.m a.1 a.2 :=
    fun known => change left (kept.trans (known v same).symm)
  exact ⟨v,a,b,same,ne,left,right,hidden,fun known => change right (fixed.trans (known v same)),
    (origins c.ground c.op (d.during t) _ _).2.mpr ⟨_,_,one,hidden⟩,
    fun act => hidden ((activeIff c t e).mp act _ _ one)⟩

end Ethica.Proofs.III.Withdrawal
