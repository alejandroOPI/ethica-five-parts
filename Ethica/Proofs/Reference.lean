import Ethica.Proofs.Joining

namespace Ethica.Proofs.V

variable {X A W T O V U D : Type} {f : I.Frame X A W} {i : II.Ideas f} {m : II.Mind i}

/-- Attend to the current reports and make available an idea of
each cause of a reported event. This is a possible exercise of
reflection, not an assertion about the observer's usual attention. -/
def study (m : II.Mind i) (y : X) :=
  IV.studyCauses m y

def refers (i : II.Ideas f) (attend : X → Prop) (a g : X) :=
  f.cause g a ∧ II.Basic f g ∧ attend (i.idea g) ∧ II.Inquiry i attend a g

variable (e : II.Experience m T)

include e in
theorem studied (h : I.Ground f) (p : I.Production f)
    (affected : ∃ a, m.event m.body a) (attend : X → Prop)
    (notice : ∀ y, m.sees y → attend y) (causes : II.ConsciousCauses m attend) :
    ∃ g, I.Root f g ∧ III.Active (II.essenceView i) ∧
      ∀ a, m.event m.body a → refers i attend a g ∧ f.inside (i.idea a) g := by
  obtain ⟨g,root,_,_,_,_,_,_,paths⟩ := II.conceptReport h p e affected attend notice causes
  obtain ⟨z,rz,all⟩ := I.p18 h p
  rw [root.1.2 z rz.1.1.1] at all
  obtain ⟨u,ru,_,_,basic,adequate,_⟩ := II.essenceReport h i
  rw [root.1.2 u ru.1.1.1] at basic
  refine ⟨g,root,(activeOfClear _ adequate).1,fun a event => ?_⟩
  have seen := (p4 e h a event).1
  exact ⟨⟨(all a).1,(basic _).mpr rfl,causes a seen g (all a).1,(paths a event).1⟩,
    (all _).2⟩

include e in
theorem p14 (h : I.Ground f) (p : I.Production f)
    (affected : ∃ a, m.event m.body a) :
    ∃ g, I.Root f g ∧ III.Active (II.essenceView i) ∧
      ∀ a, m.event m.body a → refers i (study m) a g ∧ f.inside (i.idea a) g := by
  exact studied e h p affected (study m) (fun _ seen => Or.inl seen)
    (fun a seen x cause => Or.inr ⟨a,x,seen,cause,rfl⟩)

variable (profile : T → D)

/-- A unit of joy credited to a source is a newly settled fact
about oneself accompanied by a conscious explanatory reference. -/
def credited (old : T → O) (view : T → V) (attend : X → Prop) (a g : X) (q : T → Prop) :=
  III.learned old view e.here q ∧ PartII.Determines profile q ∧
    (∀ t, q t → e.occurs t a) ∧ refers i attend a g

def love (old : T → O) (view : T → V) (attend : X → Prop) (a g : X) :=
  III.growth old view e.here ∧ ∃ q, credited e profile old view attend a g q

def stronger (old : T → O) (view : T → V) (fine : T → U) (attend : X → Prop) (a g : X) :=
  (∀ q, credited e profile old view attend a g q → credited e profile old fine attend a g q) ∧
    ∃ q, credited e profile old fine attend a g q ∧ ¬ credited e profile old view attend a g q

theorem deeper (old : T → O) (view : T → V) (fine : T → U)
    (attend : X → Prop) (a g : X) (aware : III.knows view e.here (fun t => e.occurs t a))
    (initial : love e profile old view attend a g) (refineView : PartII.Determines fine view)
    (relevant : PartII.Determines profile fine)
    (split : ∃ t, view e.here = view t ∧ fine e.here ≠ fine t)
    (increase : III.moreLearned old view fine e.here) :
    love e profile old fine attend a g ∧ stronger e profile old view fine attend a g := by
  obtain ⟨growth,q,learned,about,occurs,source⟩ := initial
  have more := increase.1 q learned
  refine ⟨⟨⟨fun z known => III.preserves refineView _ _ (growth.1 z known),q,more⟩,
      q,more,about,occurs,source⟩, fun z gain => ⟨increase.1 z gain.1,gain.2⟩, ?_⟩
  obtain ⟨t,same,diff⟩ := split
  let z := fun u => fine e.here = fine u
  have missing : ¬ III.knows view e.here z := fun earlier => diff (earlier t same)
  exact ⟨z, ⟨⟨fun _ eq => eq,fun earlier => missing (growth.1 z earlier)⟩,
    fun _ _ eq => congrArg (fun y => fine e.here = y) (relevant _ _ eq),
    fun _ eq => aware _ (refineView _ _ eq),source⟩, fun gain => missing gain.1.1⟩

theorem p15 (h : I.Ground f) (p : I.Production f) (c : II.Correspondence e)
    (locality : II.Supervenes e) (remove : II.Removable e m.body)
    (observes : PartII.Determines profile (II.Reflection e))
    (old : T → O) (keeps : PartII.Determines (II.Reflection e) old)
    (unsettled : ¬ III.knows old e.here (fun t => e.live t m.mind))
    (affected : ∃ a, m.event m.body a) :
    ∃ g, I.Root f g ∧ ∀ a, m.event m.body a →
      love e profile old (II.Reflection e) (study m) a g ∧
      ∀ fine : T → U, PartII.Determines fine (II.Reflection e) → PartII.Determines profile fine →
        (∃ t, II.Reflection e e.here = II.Reflection e t ∧ fine e.here ≠ fine t) →
        love e profile old fine (study m) a g ∧ stronger e profile old (II.Reflection e) fine (study m) a g := by
  obtain ⟨g,root,_,all⟩ := p14 e h p affected
  refine ⟨g,root,fun a event => ?_⟩
  have entails (t) (occurs : e.occurs t a) : e.live t m.mind :=
    ((II.unitedPresence e h c).1.2.2 t).mpr (e.source _ _ _ occurs (e.own a event))
  have knows : III.knows (II.Reflection e) e.here (fun t => e.occurs t a) :=
    fun t same => (III.reflectedEvent e a _ t same) ▸ (e.actual a).mpr event
  obtain ⟨_,gain,learned,increase⟩ :=
    III.firstReflection (U := U) e h c locality remove old keeps unsettled _ entails knows
  have initial : love e profile old (II.Reflection e) (study m) a g :=
    ⟨gain,_,learned,fun _ _ eq => III.reflectedEvent e a _ _ (observes _ _ eq),
      fun _ => id,(all _ event).1⟩
  exact ⟨initial,fun fine more relevant split => deeper e profile old _ fine _ _ _
    knows initial more relevant split (increase fine more split)⟩

end Ethica.Proofs.V
