import Ethica.Proofs.AccidentalAffect
import Ethica.Proofs.SupportForImages

namespace Ethica.Proofs.III.IncidentalDesire

open I II IdeaEvents PartII PartIII AwareEffort ActualEssence Sustaining PowerVariation
open HelpfulImage RecalledAffect AccidentalAffect SupportForImages

variable {X A W V M N Act K : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {j n base bare solo : Nat} {a : Topic X} {e y z : X} {k : K}
  {marks : X → X → M → Prop} {excludes : X → X → Prop}

/-- One determinate appetite. The agent knows that it exercises
the route and knows its affirmative response on that route. -/
def Desire (q : Scope f Nat) (nature : X → W → N) (t : History f W Act)
    (m : Mechanism f Act K Prop) (out : Output X K Prop) (x z : X) (k : K)
    (view : Form.Display o) (w : W) :=
  route q out x z k ∧ Knows (fun u v => view.atLevel 1 u = view.atLevel 1 v)
    (fun v => indefinite q nature t m out x z k v ∧ striving q t m out x v z k True) w

/-- A test reads one participant. On the trials, every exercised
rule for the thought uses it, and one rule has all the other
contributors ready. This does not say which answer occurs. -/
structure Probe (d : Trials o Nat) (r : CausalAccount f) (q : Scope f Nat)
    (t : History f W Act) (m : Mechanism f Act K Prop) (z b : X) (k : K) : Prop where
  read : ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
    (m.test act k ↔ r.exerts w z b)
  uses : ∀ req, r.rule b req → req (i.idea o.subject) → req z
  ready : ∀ l, ∃ req, r.rule b req ∧ req (i.idea o.subject) ∧
    ∀ u, req u → u ≠ z → r.exerts (d.date l) u b

theorem necessary (probe : Probe d r q t m z (i.idea e) k) (check : panel e)
    (view : Form.Display o) :
    Desire q nature t m out (i.idea o.subject) z k view (d.date n) →
      thinking (atTime d n) r panel (i.idea e) := by
  intro want
  obtain ⟨_,rfl,_,_,⟨b,act,yes⟩⟩ := (want.2 _ rfl).2
  have on := (want.2 _ rfl).1.1.1
  have active := (probe.read _ b on act).mp (of_eq_true yes)
  obtain ⟨req,rule,own,other⟩ := probe.ready n
  refine ⟨⟨e,check,rfl⟩,(),req,rule,own,fun u part => ?_⟩
  by_cases eq : u = z
  · exact eq.symm ▸ active
  · exact other u part eq

theorem criterion (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (via : route q out (i.idea o.subject) z k)
    (probe : Probe d r q t m z (i.idea e) k) (check : panel e)
    (view : Form.Display o)
    (aware : conscious q nature t m out (i.idea o.subject) (view.atLevel 1) (d.date n))
    (readable : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      r.exerts (d.date n) z (i.idea e) → r.exerts v z (i.idea e)) :
    Desire q nature t m out (i.idea o.subject) z k view (d.date n) ↔
      thinking (atTime d n) r panel (i.idea e) := by
  constructor
  · exact necessary probe check view
  · rintro ⟨_,_,req,rule,own,acts⟩
    obtain ⟨_,_,_,all⟩ := aware
    refine ⟨via,fun v same => ?_⟩
    have works := onRoute h op law.returning via (all _ same).1.1
    obtain ⟨on,_,b,act,_,_,response⟩ := works.1
    have yes := (probe.read v b on act).mpr (readable v same (acts _ (probe.uses _ rule own)))
    exact ⟨works,(eq_true yes) ▸ response⟩

/-- III.15, desire. An ordinary source of the cue can make a
difference to a conscious affirmative response. Remove the cue,
or keep it without its training, and that response disappears.
The test and the return path are held fixed in all these trials. -/
theorem transfer (h : Ground f) (op : Operation p t m)
    (inc : Incidental d r panel marks excludes base bare solo j n y e a)
    (helps : a.helps = true)
    (reg : d.Registered r o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (via : route q out (i.idea o.subject) z k)
    (probe : Probe d r q t m z (i.idea a.effect) k)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (readable : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      r.exerts (d.date n) z (i.idea a.effect) → r.exerts v z (i.idea a.effect)) :
    let wants := fun l => Desire q nature t m out (i.idea o.subject) z k view (d.date l)
    wants n ∧ ¬ wants base ∧ ¬ wants bare ∧ ¬ wants solo ∧
    ¬ input r (d.date n) y a.effect ∧
    ∃ u, d.event n o.subject u ∧ input r (d.date n) e u ∧ Path f.cause y u := by
  have body := inc.change.2.1
  have thought := inc.change.2.2
  simp only [shift,helps,ite_true] at body thought
  have aware := awareness h op reg inc.cause.1 view dates law within
  have yes := (criterion h op law via probe body.1.1 view aware readable).mpr thought.1
  have each (l) : Desire q nature t m out (i.idea o.subject) z k view (d.date l) →
      thinking (atTime d l) r panel (i.idea a.effect) := necessary probe body.1.1 view
  have off := thought.2
  have untrained : ¬ thinking (atTime d bare) r panel (i.idea a.effect) := by
    rw [← inc.reference]
    exact off
  exact ⟨yes,mt (each base) off,mt (each bare) untrained,
    mt (each solo) (inc.unaffected ▸ untrained),inc.indirect,inc.path⟩

end Ethica.Proofs.III.IncidentalDesire
