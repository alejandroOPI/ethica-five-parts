import Ethica.Proofs.ActiveLimit

namespace Ethica.Proofs.III.Withdrawal

open I II PartII PartIII PowerVariation HelpfulImage StrengthOfDesire
open StrengthOfDesire.Circuit KindsOfAffect ActiveLimit

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) {s t : Nat} {e : X}

/-- Replay just the subject's later contributions against all the
earlier outside inputs. This tests rules, without asserting that
a date with this combination of inputs actually occurs. -/
def replay (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (s t : Nat) (e : X) :=
  panel e ∧ ∃ req, r.rule e req ∧ ∀ z, req z →
    (z = o.subject → r.exerts (d.date t) z e) ∧
    (z ≠ o.subject → r.exerts (d.date s) z e)

theorem replayIff (need : requiresBody r o.subject panel)
    (on : body d r panel s e) :
    replay d r panel s t e ↔ r.exerts (d.date t) o.subject e := by
  obtain ⟨test,_,req,rule,key,works⟩ := on
  exact ⟨fun ⟨_,_,law,all⟩ => (all _ (need e test _ law)).1 rfl,
    fun later => ⟨test,req,rule,fun z mem =>
      ⟨fun eq => eq.symm ▸ later,fun _ => works z mem⟩⟩⟩

/-- A direct interruption outside the subject can be located in
every earlier working rule, even if several inputs changed. -/
def broken (d : Trials o Nat) (r : CausalAccount f) (s t : Nat) (e : X) :=
  ∀ req, r.rule e req → (∀ z, req z → r.exerts (d.date s) z e) →
    ∃ z, req z ∧ z ≠ o.subject ∧ ¬ r.exerts (d.date t) z e

theorem interruption (first : c.Trial s) (last : c.Trial t)
    (loss : thoughts d r panel s t false e)
    (kept : replay d r panel s t e) : broken d r s t e := by
  rw [parallelChange c.ground c.need first.power last.power] at loss
  have own := (replayIff c.need loss.1).mp kept
  intro req law works
  apply Classical.byContradiction
  intro none
  refine loss.2 ⟨loss.1.1,(),req,law,c.need _ loss.1.1 _ law,fun z mem => ?_⟩
  by_cases eq : z = o.subject
  · exact eq.symm ▸ own
  exact Classical.byContradiction (fun no => none ⟨z,mem,eq,no⟩)

/-- At this one exercise every new loss for which the subject
alone suffices is exactly a withdrawal of its own contribution. -/
theorem ownIff (first : c.Trial s) (last : c.Trial t) :
    (thoughts d r panel s t false e ∧ ¬ replay d r panel s t e) ↔
      body d r panel s e ∧ ¬ r.exerts (d.date t) o.subject e := by
  rw [parallelChange c.ground c.need first.power last.power]
  constructor
  · rintro ⟨loss,off⟩
    exact ⟨loss.1,mt (replayIff c.need loss.1).mpr off⟩
  rintro ⟨was,off⟩
  refine ⟨⟨was,?_⟩,mt (replayIff c.need was).mp off⟩
  rintro ⟨_,_,_,_,key,all⟩
  exact off (all _ key)

/-- Test activity of the passage itself in addition to activity
of its conscious answer. For sadness it must be possible to lose
this exercise by varying only the subject's contributions. -/
theorem families (first : c.Trial s) (last : c.Trial t)
    (family : Family) (felt : refers c s t e family)
    (sufficesAlone : family = .pain → ¬ replay d r panel s t e)
    (continues : body d r panel s e → r.exerts (d.date t) o.subject e) :
    family = .joy ∨ family = .desire := by
  cases family with
  | joy => exact .inl rfl
  | desire => exact .inr rfl
  | pain =>
    obtain ⟨was,off⟩ := (ownIff c first last).mp ⟨felt,sufficesAlone rfl⟩
    exact (off (continues was)).elim

/-- Net loss requires an outside interruption if the subject
continues to supply its own earlier exercises. No assumption about
the resolution of the observer's report is used. -/
theorem netLoss (first : c.Trial s) (last : c.Trial t)
    (loss : moreWays (mind d r panel t) (mind d r panel s))
    (keeps : ∀ y, body d r panel s y → r.exerts (d.date t) o.subject y) :
    (¬ moreWays (replay d r panel s t) (body d r panel s)) ∧
    ∃ y, c.calls s t false y ∧ broken d r s t y := by
  constructor
  · rintro ⟨_,⟨a,all,inj⟩,few⟩
    exact few ⟨a,fun j => (replayIff c.need (all j)).mpr (keeps _ (all j)),inj⟩
  obtain ⟨y,gone⟩ := c.steps (b := false) first last loss
  have shift : thoughts d r panel s t false y := by
    rw [parallelChange c.ground c.need first.power last.power]
    exact gone
  exact ⟨y,(c.callsIff first last gone.1.1).mpr gone,
    interruption c first last shift ((replayIff c.need gone.1).mpr (keeps _ gone.1))⟩

/-- The control of III.11 implies the local continuation test
whenever the varying source is external. Only one direction of
the comparison is needed. -/
theorem controlled {x : X} (outside : o.subject ≠ x)
    (down : control (atTime d t) (atTime d s) r panel x) :
    ∀ y, body d r panel s y → r.exerts (d.date t) o.subject y := by
  rintro y ⟨test,_,hit⟩
  obtain ⟨_,other,_⟩ := down () y test (occurs hit)
  obtain ⟨_,_,own,all⟩ := hit
  exact other _ outside (all _ own)

variable {x : X}

/-- Hold the earlier external contributions to the thought fixed.
Replace only the mind's own contribution by its later one. As in
`thinking`, the mind must figure in the rule that works. -/
def mentalReplay (d : Trials o Nat) (r : CausalAccount f) (s t : Nat) (e : X) :=
  ∃ req, r.rule (i.idea e) req ∧ req (i.idea o.subject) ∧
    ∀ z, req z →
      (z = i.idea o.subject → r.exerts (d.date t) z (i.idea e)) ∧
      (z ≠ i.idea o.subject → r.exerts (d.date s) z (i.idea e))

/-- If the source is the subject, the earlier prepared partners
suffice for every later exercise. For a distinct source the subject
already supplies its contribution at both dates. -/
theorem mentalCases (first : ApprovalEffort.ready d r e (i.idea x) s)
    (last : ApprovalEffort.ready d r e (i.idea x) t) (check : panel e) :
    (x = o.subject →
      (mentalReplay d r s t e ↔ mind d r panel t (i.idea e))) ∧
    (x ≠ o.subject →
      (mentalReplay d r s t e ↔ mind d r panel s (i.idea e))) := by
  constructor
  · intro eq
    subst x
    constructor
    · rintro ⟨_,_,self,all⟩
      obtain ⟨req,law,key,_,rest⟩ := last
      refine ⟨⟨_,check,rfl⟩,(),req,law,key,fun z hit => ?_⟩
      by_cases same : z = i.idea o.subject
      · exact same.symm ▸ (all _ self).1 rfl
      exact rest _ hit same
    rintro ⟨_,_,_,_,self,all⟩
    obtain ⟨req,law,key,_,rest⟩ := first
    exact ⟨req,law,key,fun z hit => ⟨fun same => same.symm ▸ all _ self,rest _ hit⟩⟩
  intro ne
  have distinct : i.idea o.subject ≠ i.idea x := by
    intro eq
    exact ne (by simpa only [i.faithful] using congrArg i.object eq.symm)
  have on (n) (test : ApprovalEffort.ready d r e (i.idea x) n) :
      r.exerts (d.date n) (i.idea o.subject) (i.idea e) := by
    obtain ⟨_,_,self,_,rest⟩ := test
    exact rest _ self distinct
  constructor
  · rintro ⟨req,law,key,all⟩
    refine ⟨⟨_,check,rfl⟩,(),req,law,key,fun z hit => ?_⟩
    by_cases same : z = i.idea o.subject
    · exact same.symm ▸ on s first
    exact (all _ hit).2 same
  rintro ⟨_,_,req,law,key,all⟩
  exact ⟨req,law,key,fun z hit => ⟨fun same => same.symm ▸ on t last,fun _ => all _ hit⟩⟩

/-- For either sign of change the replay yields the later outcome
exactly when the designated source is the subject. -/
theorem sufficesIff (first : ApprovalEffort.ready d r e (i.idea x) s)
    (last : ApprovalEffort.ready d r e (i.idea x) t) {b : Bool}
    (change : thoughts d r panel s t b e) :
    (mentalReplay d r s t e ↔ mind d r panel t (i.idea e)) ↔ x = o.subject := by
  have check : panel e := by
    have named : ∃ z, panel z ∧ i.idea z = i.idea e := by
      cases b <;> exact change.1.1
    obtain ⟨z,mem,eq⟩ := named
    have same : z = e := by simpa only [i.faithful] using congrArg i.object eq
    exact same ▸ mem
  obtain ⟨own,other⟩ := mentalCases first last check
  refine ⟨fun test => Classical.byContradiction fun ne => ?_,own⟩
  have same := (other ne).symm.trans test
  cases b
  · exact change.2 (same.mp change.1)
  exact change.2 (same.mpr change.1)

/-- A criterion based on these immediate inputs gives the same
verdict for losing and regaining the very same thought. -/
theorem reversal (first : ApprovalEffort.ready d r e (i.idea x) s)
    (last : ApprovalEffort.ready d r e (i.idea x) t)
    (loss : thoughts d r panel s t false e) :
    (mentalReplay d r s t e ↔ mind d r panel t (i.idea e)) ↔
    (mentalReplay d r t s e ↔ mind d r panel s (i.idea e)) :=
  (sufficesIff first last loss).trans
    (sufficesIff last first (show thoughts d r panel t s true e from loss)).symm

end Ethica.Proofs.III.Withdrawal
