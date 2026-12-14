import Ethica.Proofs.ImaginedNecessity

namespace Ethica.Proofs.IV

open I II III PartII II.TemporalRecall II.Coactivation II.Imagery
open III.DatedAffect III.ChanceSigns III.RecalledAffect III.PowerVariation
open III.HelpfulImage III.KindsOfAffect ImaginedNecessity

variable {X A W O H E R K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {clock : Clock X O} {slot : Phase} {x e : X} {base t n m k : Nat} {a : Topic X}
  {marks : X → X → K → Prop} {excludes : X → X → Prop} {archive : Archive X K}
  (p : Prospects d clock slot H) (essence : H → E) (news : H → R) (s : H)

namespace PossibleReturn

/-- IV.D3–4. The two questions concern the same thing and the
same pictured phase. One asks what its description alone settles,
the other which of its causes will actually exercise their powers. -/
def contingent (x : X) := ¬ Profiles.Settled essence (p.occurs d x) s

def possible (r : CausalAccount f) (x : X) :=
  ¬ Profiles.Settled news (fun v => supplied r (d.date (p.trial v)) x) s

theorem alternatives :
    possible p news s r x ↔ p.undecided d news s x := by
  have law : (fun v => supplied r (d.date (p.trial v)) x) = p.occurs d x := by
    funext v
    exact propext ⟨fun ⟨_,rule,all⟩ => r.sufficient _ _ rule _ all,r.covers _ _⟩
  rw [possible,law,p.question]

/-- The causal question is open exactly when the circumstances
admitted by the news exhibit both outcomes, in the sense of IV.11. -/
theorem possibleOpen :
    possible p news s r x ↔
      openCase f (fun w => ∃ h, news s = news h ∧ d.date (p.trial h) = w) x :=
  (alternatives p news s).trans ((p.question d news s x).trans
    (ImaginedNecessity.prospects p news s).symm)

theorem coarser (refines : ∀ v, news s = news v → essence s = essence v)
    (openQ : possible p news s r x) : contingent p essence s x := by
  obtain ⟨⟨w,⟨a,u,wa⟩,on⟩,v,⟨b,t,vb⟩,off⟩ := (possibleOpen p news s).mp openQ
  exact (ImaginedNecessity.prospects p essence s).mp
    ⟨⟨w,⟨a,refines a u,wa⟩,on⟩,v,⟨b,refines b t,vb⟩,off⟩

/-- The current observer knows the source to be absent. This
uses the view of the current world, not the future news signal. -/
def gone (d : Trials o Nat) (n : Nat) (x : X) :=
  ∀ w, o.view (i.idea o.subject) (d.date n) = o.view (i.idea o.subject) w →
    ¬ f.holds w x

/-- Test a memory link from considering a complete causal route
to the cue for the pictured phase. It suffices that one route be
entertained. An unresolved future cannot supply this link alone. -/
def evokes (r : CausalAccount f) (archive : Archive X K)
    (marks : X → X → K → Prop) (n : Nat) (x : X) :=
  ∀ v, news s = news v → ∀ req, r.rule x req →
    (∀ z, req z → r.exerts (d.date (p.trial v)) z x) →
    lit d o.subject archive marks n (clock.sun slot)

theorem lights (openQ : possible p news s r x)
    (link : evokes p news s r archive marks n x) :
    lit d o.subject archive marks n (clock.sun slot) := by
  obtain ⟨v,eq,yes⟩ := ((alternatives p news s).mp openQ).1
  obtain ⟨_,rule,all⟩ := r.covers _ _ yes
  exact link v eq _ rule all

/-- Absence of a dated image is compatible with other reminders
of the thing and even with the exercise of the very same power. -/
def unprompted (d : Trials o Nat) (r : CausalAccount f) (marks : X → X → K → Prop)
    (excludes : X → X → Prop) (clock : Clock X O) (slot : Phase) (t m : Nat) :=
  ¬ Image d r marks excludes t m (clock.sun slot)

theorem route (need : requiresBody r o.subject panel) (test : panel e) :
    bodily (atTime d n) r panel e ↔ available d r n e := by
  exact ⟨fun ⟨_,_,req,law,_,work⟩ => ⟨req,law,work⟩,
    fun ⟨req,law,work⟩ => ⟨test,(),req,law,need _ test _ law,work⟩⟩

/-- Compare like changes of thinking from one reference trial.
Except for the affected exercise, complete routes agree. It is
irrelevant which particular inputs or rules have been used. -/
theorem extra (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower (atTime d base) r panel)
    (first : TrialsOfPower (atTime d m) r panel)
    (last : TrialsOfPower (atTime d n) r panel)
    (change : Felt d (atTime d base) r panel marks excludes t n a)
    (others : ∀ z, panel z → z ≠ a.effect → (available d r m z ↔ available d r n z))
    (cap : Capacity (thoughts d r panel base m a.helps) k) :
    moreWays (thoughts d r panel base m a.helps) (thoughts d r panel base n a.helps) ↔
      (available d r m a.effect ↔ available d r base a.effect) := by
  rw [parallelChange h need before first] at cap ⊢
  rw [parallelChange h need before last]
  have yes : movements d r panel base n a.helps a.effect := change.2.1
  have inside {b z} (hit : movements d r panel base b a.helps z) : panel z := by
    unfold movements at hit
    cases sign : a.helps <;> rw [sign] at hit <;> exact hit.1.1
  have apart (z) (test : panel z) (ne : z ≠ a.effect) :
      movements d r panel base m a.helps z ↔ movements d r panel base n a.helps z := by
    have eq := (route (d := d) (n := m) need test).trans
      ((others z test ne).trans (route (d := d) (n := n) need test).symm)
    cases sign : a.helps <;> simp [movements,RecalledAffect.shift,new,eq]
  have missing : ¬ movements d r panel base m a.helps a.effect ↔
      (available d r m a.effect ↔ available d r base a.effect) := by
    rw [← route need (inside yes),← route need (inside yes)]
    unfold movements at yes ⊢
    cases sign : a.helps <;> rw [sign] at yes <;> simp [RecalledAffect.shift,new,yes.1,yes.2]
  rw [← missing]
  constructor
  · intro more
    obtain ⟨z,on,off⟩ := SupportForImages.witness more
    by_cases eq : z = a.effect
    · exact eq ▸ off
    exact (off ((apart z (inside on) eq).mpr on)).elim
  intro no
  refine ⟨k+1,adjoinMovement cap.1 ?_ yes no,fun fit => Nat.not_succ_le_self _ (cap.2 _ fit)⟩
  intro z hit
  by_cases eq : z = a.effect
  · exact eq.symm ▸ yes
  exact (apart z (inside hit) eq).mp hit

end PossibleReturn

open PossibleReturn

/-- IV.12. Supply uncertainty about a future cause, current
knowledge of absence, and a link to a date cue. III.18 then
delivers a hopeful or fearful response. The comparison of forces
requires a separate check on what the other report can do. -/
theorem p12 (h : Ground f) (reg : d.Registered r o.subject)
    (refines : ∀ v, news s = news v → essence s = essence v)
    (openQ : possible p news s r a.source)
    (absent : gone d n a.source) (away : gone d m a.source)
    (future : date d clock n slot = .gt) (also : date d clock m slot = .gt)
    (bridge : evokes p news s r archive marks n a.source)
    (cue : lit d o.subject archive marks n (clock.sun slot) →
      DatedAffect.Occasion d r archive marks excludes clock t n slot a.source)
    (quiet : unprompted d r marks excludes clock slot t m)
    (need : requiresBody r o.subject panel)
    (before : TrialsOfPower (atTime d base) r panel)
    (thenTest : TrialsOfPower (atTime d t) r panel)
    (first : TrialsOfPower (atTime d m) r panel)
    (last : TrialsOfPower (atTime d n) r panel)
    (old : Felt d (atTime d base) r panel marks excludes t t a)
    (alone : isolated d r panel archive marks a.source t)
    (others : ∀ z, panel z → z ≠ a.effect → (available d r m z ↔ available d r n z))
    (cap : Capacity (thoughts d r panel base m a.helps) k) :
    contingent p essence s a.source ∧
    (¬ f.holds (d.date n) a.source ∧ ¬ f.holds (d.date m) a.source) ∧
    anticipation d r panel marks excludes p news s base t n a ∧
    ¬ Pictured d r marks excludes clock t m slot .gt a.source ∧
    (moreWays (thoughts d r panel base m a.helps) (thoughts d r panel base n a.helps) ↔
      (available d r m a.effect ↔ available d r base a.effect)) := by
  obtain ⟨picture,_,_,_,felt⟩ := III.p18 d h reg (cue (lights p news s openQ bridge))
    need thenTest last old alone
  refine ⟨coarser p essence news s refines openQ,⟨absent _ rfl,away _ rfl⟩,
    ⟨by rw [future]; decide,picture,felt,(alternatives p news s).mp openQ⟩,?_,
    extra h need before first last felt others cap⟩
  rw [← also]
  exact fun seen => quiet seen.2.1

end Ethica.Proofs.IV
