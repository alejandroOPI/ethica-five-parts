import Ethica.Proofs.DatedAffect

namespace Ethica.Proofs.III

open I II PartII IdeaEvents Coactivation Imagery BodilyDispositions TemporalRecall
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect DatedAffect

variable {X A W V K H R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {panel : X → Prop}
  {marks : X → X → K → Prop} {excludes : X → X → Prop}
  {base bare solo t n : Nat} {archive : Archive X K} {a : Topic X} {x y e : X}
  {c : Clock X V} {slot : Phase}

namespace ChanceSigns

/-- Vary the history of the pictured date, holding the current
trial fixed. A later report can further distinguish histories.
The question concerns presence on the pictured occasion. -/
structure Prospects (c : Clock X V) (slot : Phase) (H : Type) where
  trial : H → Nat
  phase : ∀ s, c.read (o.view (i.idea o.subject) (d.date (trial s))) = slot

namespace Prospects

variable (p : Prospects d c slot H) (news : H → R) (s : H) (x : X)

def occurs (v : H) := f.holds (d.date (p.trial v)) x

/-- Both the occurrence and its failure must be compatible with
the evidence. Uncertainty about a different feature won't do. -/
def undecided :=
  (∃ v, news s = news v ∧ p.occurs d x v) ∧
  (∃ v, news s = news v ∧ ¬ p.occurs d x v)

theorem question :
    p.undecided d news s x ↔ ¬ Profiles.Settled news (p.occurs d x) s := by
  constructor
  · rintro ⟨⟨v,yes,on⟩,w,no,off⟩ fixed
    exact off ((fixed w no).mp ((fixed v yes).mpr on))
  intro openCase
  obtain ⟨v,same,ne⟩ := Profiles.unsettled.mp openCase
  by_cases now : p.occurs d x s
  · exact ⟨⟨s,rfl,now⟩,v,same,fun yes => ne (propext (iff_of_true now yes))⟩
  exact ⟨⟨v,same,Classical.byContradiction fun off =>
    ne (propext (iff_of_false now off))⟩,s,rfl,now⟩

/-- A rival history must differ on the phase in view.
The current physical trial need be neither candidate. -/
theorem alternatives (openCase : p.undecided d news s x) :
    ∃ l m, date d c (p.trial l) slot = .eq ∧ date d c (p.trial m) slot = .eq ∧
      news s = news l ∧ news s = news m ∧
      f.holds (d.date (p.trial l)) x ∧ ¬ f.holds (d.date (p.trial m)) x := by
  obtain ⟨⟨l,yes,on⟩,m,no,off⟩ := openCase
  have when (v) : date d c (p.trial v) slot = .eq := by
    rw [date,p.phase]
    cases slot <;> rfl
  exact ⟨l,m,when l,when m,yes,no,on,off⟩

/-- An unresolved question entails the possibility of the
opposite answer. A reversal of the affect requires more. -/
def reversal (r : CausalAccount f) (panel : X → Prop) (n : Nat) (a : Topic X) :=
  ∃ v, news s = news v ∧ ¬ p.occurs d a.source v ∧
    shift (!a.helps) (thinking (atTime d n) r panel)
      (thinking (atTime d (p.trial v)) r panel) (i.idea a.effect)

theorem reversalIff (current : Felt d (atTime d base) r panel marks excludes t n a) :
    p.reversal d news s r panel n a ↔
      ∃ v, news s = news v ∧ ¬ p.occurs d a.source v ∧
        (thinking (atTime d (p.trial v)) r panel (i.idea a.effect) ↔
          thinking (atTime d base) r panel (i.idea a.effect)) := by
  have hit := current.2.2
  unfold reversal
  cases sign : a.helps <;> rw [sign] at hit
  · simp only [shift,new,Bool.false_eq_true,ite_false] at hit
    simp [shift,new,hit.1,hit.2]
  simp only [shift,new,ite_true] at hit
  simp [shift,new,hit.1,hit.2]

theorem opposite (h : Ground f) (need : requiresBody r o.subject panel)
    (initial : TrialsOfPower (atTime d base) r panel)
    (current : Felt d (atTime d base) r panel marks excludes t n a)
    (uncertain : p.undecided d news s a.source)
    (reset : ∀ v, news s = news v → ¬ p.occurs d a.source v →
      TrialsOfPower (atTime d (p.trial v)) r panel ∧ fixed d r panel base (p.trial v)) :
    p.reversal d news s r panel n a := by
  obtain ⟨v,same,gone⟩ := uncertain.2
  obtain ⟨power,stable⟩ := reset v same gone
  refine (p.reversalIff d news s current).mpr ⟨v,same,gone,?_⟩
  rw [(unchanged d h need initial power stable).2]

end Prospects

/-- III.18S2. The sign of the acquired response distinguishes
hope from fear. The current evidence is held fixed in comparisons
with the cue absent and with the cue present before learning. -/
def anticipation (r : CausalAccount f) (panel : X → Prop)
    (marks : X → X → K → Prop) (excludes : X → X → Prop)
    (p : Prospects d c slot H) (news : H → R) (s : H) (base t n : Nat) (a : Topic X) :=
  date d c n slot ≠ .eq ∧
  Pictured d r marks excludes c t n slot (date d c n slot) a.source ∧
  Felt d (atTime d base) r panel marks excludes t n a ∧
  p.undecided d news s a.source

def decisiveSign (r : CausalAccount f) (panel : X → Prop)
    (marks : X → X → K → Prop) (excludes : X → X → Prop)
    (p : Prospects d c slot H) (news : H → R) (s : H)
    (base bare solo t n : Nat) (y e : X) (a : Topic X) :=
  contact d.event r d.date n o.subject y e ∧ ¬ input r (d.date n) y a.effect ∧
  (∃ z, d.event n o.subject z ∧ input r (d.date n) e z ∧ Path f.cause y z) ∧
  anticipation d r panel marks excludes p news s base t n a ∧
  ¬ anticipation d r panel marks excludes p news s base t bare a ∧
  (¬ anticipation d r panel marks excludes p news s base t solo a) ∧
  ¬ f.holds (d.date base) y ∧ ¬ f.holds (d.date bare) y ∧
  contact d.event r d.date solo o.subject y e

theorem permanent (p : Prospects d c slot H) (news : H → R) (s : H)
    (always : ∀ j, f.holds (d.date j) y) :
    ¬ decisiveSign d r panel marks excludes p news s base bare solo t n y e a :=
  fun yes => yes.2.2.2.2.2.2.1 (always base)

theorem criterion (p : Prospects d c slot H) (news : H → R) (s : H)
    (cause : Incidental d r panel marks excludes base bare solo t n y e a)
    (time : Pictured d r marks excludes c t n slot (date d c n slot) a.source) :
    decisiveSign d r panel marks excludes p news s base bare solo t n y e a ↔
    date d c n slot ≠ .eq ∧ ¬ Profiles.Settled news (p.occurs d a.source) s := by
  have same (l) (eq : thinking (atTime d base) r panel = thinking (atTime d l) r panel) :
      ¬ anticipation d r panel marks excludes p news s base t l a := by
    intro start
    have change := start.2.2.1.2.2
    rw [eq] at change
    cases sign : a.helps <;> rw [sign] at change <;> exact change.2 change.1
  exact ⟨fun yes => ⟨yes.2.2.2.1.1,(p.question d news s _).mp yes.2.2.2.1.2.2.2⟩,
    fun ⟨tense,doubt⟩ => ⟨cause.cause,cause.indirect,cause.path,
      ⟨tense,time,cause.change,(p.question d news s _).mpr doubt⟩,
      same _ cause.reference,same _ (cause.reference.trans cause.unaffected),
      cause.controls.off,cause.controls.absent,cause.controls.alone⟩⟩

end ChanceSigns

open ChanceSigns

/-- III.50. The cue can be any object meeting the encounter and
control tests of III.15. It need not be the clock cue of III.18.
Changing what the subject learns about the pictured occasion
does not by itself suppress the current change of power. -/
theorem p50 (h : Ground f) (reg : d.Registered r o.subject)
    (atDate : Occasion d r archive marks excludes c t n slot a.source)
    (left : archive.met t x) (link : coupled d o.subject archive marks n x)
    (react : Responsive d (atTime d base) r panel archive marks excludes t n a)
    (old : Felt d (atTime d base) r panel marks excludes t t a)
    (test : Controls d r panel base bare solo n y e)
    (copy : ∀ k, archive.code x k → marks x e k)
    (clear : ¬ veto d o.subject excludes n x)
    (via : relay d r archive marks n e a.source)
    (away : ¬ f.holds (d.date n) a.source)
    (thenTest : TrialsOfPower (atTime d t) r panel)
    (alone : isolated d r panel archive marks a.source t)
    (p : Prospects d c slot H) :
    Incidental d r panel marks excludes base bare solo t n y e a ∧
    thinking (atTime d t) r panel = thinking (atTime d n) r panel ∧
    ∀ {R : Type} (news : H → R) (s : H),
      decisiveSign d r panel marks excludes p news s base bare solo t n y e a ↔
      date d c n slot ≠ .eq ∧ ¬ Profiles.Settled news (p.occurs d a.source) s := by
  obtain ⟨_,_,cause⟩ := III.p15 d h reg atDate.memory left atDate.met link react old
    test copy clear via away
  obtain ⟨time,_,_,same,_⟩ :=
    III.p18 d h reg atDate react.need thenTest react.probe old alone
  exact ⟨cause,same,fun news s => criterion d p news s cause time⟩

end Ethica.Proofs.III
