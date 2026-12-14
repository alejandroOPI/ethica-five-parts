import Ethica.Proofs.SupportForImages
import Ethica.Proofs.UntilExcluded

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HinderingImage SupportForImages Coactivation

variable {X A W O S N Act K J : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n j : Nat} {a e x y u : X}
  {excludes : X → X → Prop} {keys : K → Option X} {arch : Archive X J}

namespace RecallRelief

/-- A negative answer on an exercised route addresses the archive
only if that test has a key. This wiring does not mention exclusion. -/
def Request (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K Prop)
    (out : Output X K Prop) (keys : K → Option X) (agent : X) (w : W) (cue : X) :=
  ∃ z k v, route q out agent z k ∧ exercise q t m out agent z k w 0 ∧
    striving q t m out agent w z k v ∧ ¬ v ∧ keys k = some cue

/-- An attempt reaches the archive. The body may fail to produce
any of the activated marks. -/
def Attempt (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K Prop)
    (out : Output X K Prop) (keys : K → Option X) (agent : X) (w : W)
    (arch : Archive X J) (n : Nat) (x : X) :=
  ∃ cue y, Request q t m out keys agent w cue ∧ arch.imaged n cue y ∧
    ∀ v, f.holds v y → ¬ f.holds v x

theorem disconnected {w : W} :
    ¬ Attempt q t m out (fun _ => none) a w arch n x := by
  rintro ⟨_,_,⟨_,_,_,_,_,_,_,bad⟩,_⟩
  cases bad

/-- Activation becomes an excluding presentation only under a
further condition on the next bodily events. -/
theorem realized (h : Ground f) (reg : d.Registered r o.subject)
    {token : X} {code : X → J → Prop} {L : Type} {marks : X → L → Prop}
    (past : j < n) (hit : BodilyDispositions.contact d.event r d.date j o.subject y token)
    (original : ∀ k, code token k ↔ arch.code y k)
    (asked : Request q t m out keys (i.idea o.subject) (d.date n) u)
    (active : arch.imaged n u y)
    (couple : Request q t m out keys (i.idea o.subject) (d.date n) u →
      ∀ k, arch.code y k → arch.active n u k → carries d o.subject code (n+1) k)
    (clear : ¬ veto d o.subject excludes (n+1) y)
    (sign : ∃ k, arch.code y k ∧ ∀ z, d.event (n+1) o.subject z → code z k → excludes z x)
    {start : Nat} :
    presents d o.subject code excludes j token (n+1) y ∧ veto d o.subject excludes (n+1) x ∧
    ¬ presents d o.subject marks excludes start e (n+1) x := by
  obtain ⟨k,key,witness⟩ := sign
  have all (l) (ok : arch.code y l) := couple asked l ok (active l ok)
  obtain ⟨z,event,mark⟩ := all _ key
  have no : veto d o.subject excludes (n+1) x := ⟨z,event,witness z event mark⟩
  exact ⟨(II.p17 d h reg hit (.inr rfl) ⟨k,(original k).mpr key⟩ (by omega) clear).mpr
    (fun l hk => all _ ((original l).mp hk)),no,defeated d h reg no⟩

/-- The request uses the missing contribution and the perceived
carrier. Its derivation is independent of how that carrier was found. -/
theorem requestOfConstraint (h : Ground f) (op : Operation p t m)
    (reg : d.Registered r o.subject) {z : X} (event : d.event n o.subject z)
    (loss : Restraint d before r panel n a u)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (edge : Link q (i.idea o.subject) (i.idea u))
    (needed : indispensable q members (i.idea u))
    (monitor : ∃ k, keys k = some u ∧ (∀ b, out (i.idea o.subject) k b = some (i.idea u)) ∧
      ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
        (m.test act k ↔ r.exerts w (i.idea u) (i.idea a)))
    (past : j < n) (met : arch.met j u) (other : arch.met j y)
    (cut : ∀ k, arch.pattern j k → arch.depth k ≤ arch.impacts j k)
    (keep : ∀ k, arch.pattern j k → ∀ l, j < l → l ≤ n → ¬ arch.erased j l k)
    (opposed : ∀ v, f.holds v y → ¬ f.holds v x) :
    conscious q nature t m out (i.idea o.subject) (view.atLevel 1) (d.date n) ∧
    Request q t m out keys (i.idea o.subject) (d.date n) u ∧ arch.imaged n u y ∧
    Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x := by
  obtain ⟨_,_,_,_,missing⟩ := loss
  have aware := awareness h op reg event view dates law within
  obtain ⟨k,key,dest,read⟩ := monitor
  have via : route q out (i.idea o.subject) (i.idea u) k :=
    ⟨⟨edge,reaches law.supply needed _ law.own⟩,dest⟩
  obtain ⟨_,_,_,every⟩ := id aware
  have act := (onRoute h op law.returning via (every _ rfl).1.1).1
  obtain ⟨on,_,b,actual,_,_,emitted⟩ := id act
  have ask : Request q t m out keys (i.idea o.subject) (d.date n) u :=
    ⟨_,k,_,via,act,emitted,mt (read _ b on actual).mp missing.2.1,key⟩
  have restored := replay arch past met cut keep y other
  exact ⟨aware,ask,restored,u,y,ask,restored,opposed⟩

end RecallRelief

open RecallRelief

/-- III.13. A test monitors the contribution isolated by III.11.
The negative answer follows from the loss. The key selects the
missing supplier, while II.18 can activate a different companion.
Neither a later veto nor a gain of power is asserted. -/
theorem p13 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    {start : Nat} {L : Type} {marks : X → L → Prop}
    (image : presents d o.subject marks excludes start e n x)
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (current : TrialsOfPower (HelpfulImage.atTime d n) r panel)
    (old : bodily before r panel a) (same : control (HelpfulImage.atTime d n) before r panel u)
    {budget : Resource r o.subject a} (tight : competesForMark d budget marks e n)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (edge : Link q (i.idea o.subject) (i.idea u))
    (needed : indispensable q members (i.idea u))
    (monitor : ∃ k, keys k = some u ∧ (∀ b, out (i.idea o.subject) k b = some (i.idea u)) ∧
      ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
        (m.test act k ↔ r.exerts w (i.idea u) (i.idea a)))
    (past : j < n) (met : arch.met j u) (other : arch.met j y)
    (cut : ∀ k, arch.pattern j k → arch.depth k ≤ arch.impacts j k)
    (keep : ∀ k, arch.pattern j k → ∀ l, j < l → l ≤ n → ¬ arch.erased j l k)
    (opposed : ∀ v, f.holds v y → ¬ f.holds v x) :
    Restraint d before r panel n a u ∧
    (∀ c, n ≤ c → BodilyDispositions.contact d.event r d.date start o.subject x e →
      ∀ b : Balance d o.subject marks, UntilExcluded.keep d o.subject marks excludes start e n c x b →
      competesForMark d budget marks e c →
      (f.holds (d.date c) a ∨ f.holds (d.date c) (i.idea a)) →
      ∃ l z, n < l ∧ l < c ∧ d.event l o.subject z ∧
        (d.during l).sees (i.idea z) ∧ excludes z x) ∧
    conscious q nature t m out (i.idea o.subject) (view.atLevel 1) (d.date n) ∧
    Request q t m out keys (i.idea o.subject) (d.date n) u ∧ arch.imaged n u y ∧
    Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x := by
  have loss := restraint d h need base current old same
    (barrier d h reg (coverOfImage d image) tight).1
  obtain ⟨z,_,_,_,actual⟩ := ImaginedAffection.carrier d h reg image
  exact ⟨loss,fun _ le hit b retained => UntilExcluded.markRecovery d h reg hit b image retained le,
    requestOfConstraint h op reg actual.event loss view dates law within edge needed monitor
      past met other cut keep opposed⟩

end Ethica.Proofs.III
