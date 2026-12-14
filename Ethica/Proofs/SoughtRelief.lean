import Ethica.Proofs.PreservingLove

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining Imagery PowerVariation
open HinderingImage SupportForImages Coactivation HelpfulImage ImaginedAffection RecallRelief

variable {X A W O S N Act K J : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {p : Production f} {q : Scope f Nat} {r : CausalAccount f} {world : World X}
  {nature : X → W → N} {members panel : X → Prop}
  {t : History f W Act} {m : Mechanism f Act K Prop} {out : Output X K Prop}
  {d : Trials o Nat} {before : Trials o S} {n j : Nat} {a x y u : X}
  {keys : K → Option X} {arch : Archive X J}

namespace SoughtRelief

/-- Attribute the change to the object presented through a
perceived carrier requiring it. A causal path is required even
when the object is currently absent. -/
def feeling (d : Trials o Nat) (before : Trials o S) (r : CausalAccount f)
    (panel : X → Prop) (n : Nat) : V.Context Unit X X where
  joy _ := moreWays (thinking before r panel) (thinking (atTime d n) r panel)
  sadness _ := moreWays (thinking (atTime d n) r panel) (thinking before r panel)
  withIdea _ := (d.during n).sees
  presents v x := ∃ z, v = i.idea z ∧ d.event n o.subject z ∧
    IncludesNature f z x ∧ Path f.cause x z

theorem single {P Q : X → Prop} {z : X} (none : ∀ y, ¬ P y)
    (one : ∀ y, Q y → y = z) : moreWays P Q ↔ Q z := by
  constructor
  · intro more
    obtain ⟨y,yes,_⟩ := witness more
    exact one y yes ▸ yes
  intro yes
  exact ⟨1,⟨fun _ => z,fun _ => yes,fun j k _ => Subsingleton.elim _ _⟩,
    fun ⟨_,hit,_⟩ => none _ (hit ⟨0,Nat.zero_lt_succ _⟩)⟩

theorem hated (h : Ground f) (reg : d.Registered r o.subject)
    (loss : Constraint d before r panel n x a u)
    (only : ∀ v, panel v → v = a) :
    (feeling d before r panel n).hate x () := by
  obtain ⟨⟨z,actual,dep,path⟩,_,⟨present,off⟩,_⟩ := loss
  have just {T} {test : Trials o T} (v) (ok : thinking test r panel v) : v = i.idea a := by
    obtain ⟨b,check,rfl⟩ := ok.1
    exact congrArg i.idea (only _ check)
  refine ⟨(single ?_ (just (test := before))).mpr present,_,d.represented h reg _ z actual.event,
    z,rfl,actual.event,dep,path⟩
  exact fun v yes => off (just v yes ▸ yes)

/-- Check the textual antecedent on any panel. Bound the repertoire
during restraint and retain its members in the earlier comparison.
The causal attribution and the strict loss both follow. -/
theorem hatredOfRestraint (h : Ground f) (reg : d.Registered r o.subject)
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (loss : Constraint d before r panel n x a u) {k : Nat}
    (size : Capacity (bodily (atTime d n) r panel) k)
    (prior : ∀ b, bodily (atTime d n) r panel b → bodily before r panel b) :
    (feeling d before r panel n).hate x () := by
  obtain ⟨z,act,dep,path⟩ := loss.1
  exact ⟨(decrease d h need base now loss size prior).2,_,d.represented h reg _ z act.event,
    z,rfl,act.event,dep,path⟩

/-- Unlike a generic presentation, hatred already attributes a
decrease to a cause. Use its particular carrier in III.13. -/
theorem restraintOfHatred (h : Ground f) (reg : d.Registered r o.subject)
    (hate : (feeling d before r panel n).hate x ())
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (now : TrialsOfPower (atTime d n) r panel)
    (old : bodily before r panel a) (same : control (atTime d n) before r panel u)
    {budget : Resource r o.subject a} (tight : competes d budget n x) :
    Constraint d before r panel n x a u := by
  obtain ⟨_,_,z,_,ev,dep,path⟩ := hate.2
  exact fromCarrier d h (ImaginedAffection.actual d h reg ev) dep path need base now old same tight

open PreservingLove in
/-- The old rules all lacked an input. In the new exercises the
supplier and its idea are indispensable in their respective rules. -/
def released (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) (u b : X) :=
  panel b ∧ interrupted r (d.date n) b ∧
    decisive r (d.date (n+1)) (d.date n) u b ∧
    decisive r (d.date (n+1)) (d.date n) (i.idea u) (i.idea b)

theorem releases (h : Ground f) (need : requiresBody r o.subject panel)
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u) :
    new (bodily (atTime d n) r panel) (bodily (atTime d (n+1)) r panel) =
      released d r panel n u := by
  funext b
  apply propext
  constructor
  · intro gain
    obtain ⟨_,_,_,_,_,body,mind⟩ := helped h need now after fixed gain
    exact ⟨gain.1.1,PreservingLove.interruptedIff.mpr
      (fun on => gain.2 ⟨gain.1.1,(),member need gain.1.1 on⟩),body,mind⟩
  · rintro ⟨check,off,on,_⟩
    exact ⟨⟨check,(),member need check (occurs on.1)⟩,
      fun ⟨_,_,act⟩ => PreservingLove.interruptedIff.mp off (occurs act)⟩

/-- Earlier hatred provides the bound on common exercises needed
to cancel them. Any number of other responses can change. -/
theorem balance (h : Ground f) (hate : (feeling d before r panel n).hate x ())
    (need : requiresBody r o.subject panel)
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u) :
    (feeling d (atTime d n) r panel (n+1)).joy () ↔
      moreWays (new (bodily (atTime d (n+1)) r panel) (bodily (atTime d n) r panel))
        (released d r panel n u) := by
  obtain ⟨k,_,bound⟩ := hate.1
  change moreWays _ _ ↔ _
  rw [← releases h need now after fixed]
  simp only [moreWays,← thresholds h need now,← thresholds h need after]
  apply PreservingLove.cancelShared (k := k)
  rintro ⟨b,ok,inj⟩
  exact bound ((thresholds h need now k).mp ⟨b,fun t => (ok t).1,inj⟩)

/-- One exercised rule for each current response retains all its
contributors. No restriction is placed on newly available rules. -/
def retainedRules (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (n : Nat) :=
  ∀ b, panel b → f.holds (d.date n) b →
    ∃ req, r.rule b req ∧ ∀ z, req z → r.exerts (d.date n) z b ∧ r.exerts (d.date (n+1)) z b

theorem joyOfRelease (h : Ground f) (hate : (feeling d before r panel n).hate x ())
    (need : requiresBody r o.subject panel)
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (keep : retainedRules d r panel n) :
    (feeling d (atTime d n) r panel (n+1)).joy () ↔ ∃ b, released d r panel n u b := by
  rw [balance h hate need now after fixed]
  constructor
  · intro more
    obtain ⟨b,on,_⟩ := witness more
    exact ⟨b,on⟩
  · rintro ⟨b,on⟩
    refine ⟨1,⟨fun _ => b,fun _ => on,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
    rintro ⟨items,active,_⟩
    obtain ⟨⟨check,_,hit⟩,no⟩ := active 0
    obtain ⟨req,law,works⟩ := keep _ check (occurs hit)
    exact no ⟨check,(),req,law,need _ check req law,fun z hz => (works z hz).2⟩

/-- Even with losses elsewhere, the monitored effect is restored
exactly when the tested contributor resumes its work. -/
theorem recovered (h : Ground f) (need : requiresBody r o.subject panel)
    (loss : Constraint d before r panel n x a u)
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (ready : ∃ req, r.rule a req ∧ req u ∧
      ∀ v, req v → v ≠ u → r.exerts (d.date (n+1)) v a) :
    released d r panel n u a ↔ r.exerts (d.date (n+1)) u a := by
  constructor
  · rintro ⟨_,_,⟨⟨_,_,mem,works⟩,_⟩,_⟩
    exact works _ mem
  · intro supplier
    rw [← releases h need now after fixed]
    obtain ⟨req,rule,_,other⟩ := ready
    have check := loss.2.1.1.1
    refine ⟨⟨check,(),req,rule,need a check req rule,fun v mem => ?_⟩,loss.2.1.2⟩
    by_cases eq : v = u
    · exact eq.symm ▸ supplier
    · exact other _ mem eq

/-- The earlier loss gives an empty test. A new test for the
same ability now succeeds exactly when the supplier returns to
work, if one rule is otherwise ready and comparisons keep other
inputs fixed. No exclusion premise occurs in this equivalence. -/
theorem joyIff (h : Ground f) (need : requiresBody r o.subject panel)
    (loss : Constraint d before r panel n x a u)
    (only : ∀ v, panel v → v = a)
    (now : TrialsOfPower (atTime d n) r panel)
    (after : TrialsOfPower (atTime d (n+1)) r panel)
    (fixed : control (atTime d n) (atTime d (n+1)) r panel u)
    (ready : ∃ req, r.rule a req ∧ req u ∧
      ∀ v, req v → v ≠ u → r.exerts (d.date (n+1)) v a) :
    (feeling d (atTime d n) r panel (n+1)).joy () ↔ r.exerts (d.date (n+1)) u a := by
  have missing := loss.2.1.2
  have none (v) (hit : bodily (atTime d n) r panel v) : False :=
    missing (only v hit.1 ▸ hit)
  change moreWays _ _ ↔ _
  simp only [moreWays,← thresholds h need now,← thresholds h need after]
  have iff := single (Q := bodily (atTime d (n+1)) r panel) none (fun _ hit => only _ hit.1)
  rw [← recovered h need loss now after fixed ready,← releases h need now after fixed]
  exact iff.trans ⟨fun hit => ⟨hit,missing⟩,And.left⟩

end SoughtRelief

open SoughtRelief

/-- One time step with the other inputs held fixed and a usable supply rule. -/
structure RecoveryTrial : Prop where
  after : TrialsOfPower (atTime d (n+1)) r panel
  fixed : control (atTime d n) (atTime d (n+1)) r panel u
  ready : ∃ req, r.rule a req ∧ req u ∧
      ∀ v, req v → v ≠ u → r.exerts (d.date (n+1)) v a

/-- The same indispensable input is named by the output key and measured by its test. -/
structure MonitoredInput : Prop where
  edge : Link q (i.idea o.subject) (i.idea u)
  needed : indispensable q members (i.idea u)
  monitor : ∃ k, keys k = some u ∧ (∀ b, out (i.idea o.subject) k b = some (i.idea u)) ∧
      ∀ w act, q.present (i.idea o.subject) w 0 → t.acts w (i.idea o.subject) act →
        (m.test act k ↔ r.exerts w (i.idea u) (i.idea a))

/-- The two encounters occupy a common archive with an unbroken trace until the request. -/
structure RetainedPair : Prop where
  met : arch.met j u
  other : arch.met j y
  cut : ∀ k, arch.pattern j k → arch.depth k ≤ arch.impacts j k
  keep : ∀ k, arch.pattern j k → ∀ l, j < l → l ≤ n → ¬ arch.erased j l k

/-- III.20. Hatred supplies the carrier for the request of III.13.
Compare the responses released by the supplier with all losses.
If existing rules continue, a mark identifying the previously
blocked effect suffices. Its supplier's exercise is derived. -/
theorem p20 (h : Ground f) (op : Operation p t m) (reg : d.Registered r o.subject)
    (hate : (feeling d before r panel n).hate x ())
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower before r panel) (current : TrialsOfPower (HelpfulImage.atTime d n) r panel)
    (old : bodily before r panel a) (same : control (HelpfulImage.atTime d n) before r panel u)
    {budget : Resource r o.subject a} (tight : competes d budget n x)
    (view : Form.Display o) (dates : IdeaEvents.agrees i o.subject)
    (law : Laws q nature world out (i.idea o.subject) members)
    (within : ∀ v, view.atLevel 1 (d.date n) = view.atLevel 1 v →
      f.holds v (i.idea o.subject) → q.present (i.idea o.subject) v 0)
    (input : MonitoredInput (q := q) (o := o) (members := members) (keys := keys)
      (out := out) (t := t) (m := m) (r := r) (u := u) (a := a))
    (past : j < n)
    (trace : RetainedPair (arch := arch) (j := j) (n := n) (u := u) (y := y))
    (opposed : ∀ v, f.holds v y → ¬ f.holds v x)
    (recovery : RecoveryTrial (d := d) (r := r) (panel := panel) (n := n) (u := u) (a := a))
    {token : X} {code : X → J → Prop} {news : X → X → Prop}
    (hit : BodilyDispositions.contact d.event r d.date j o.subject y token)
    (original : ∀ k, code token k ↔ arch.code y k)
    (couple : Request q t m out keys (i.idea o.subject) (d.date n) u →
      ∀ k, arch.code y k → arch.active n u k → carries d o.subject code (n+1) k)
    (clear : ¬ veto d o.subject news (n+1) y)
    (sign : ∃ k, arch.code y k ∧ ∀ z, d.event (n+1) o.subject z → code z k → news z x) :
    Attempt q t m out keys (i.idea o.subject) (d.date n) arch n x ∧
    presents d o.subject code news j token (n+1) y ∧
    veto d o.subject news (n+1) x ∧
    (∀ start e, ¬ presents d o.subject (signature i) news start e (n+1) x) ∧
    ((feeling d (atTime d n) r panel (n+1)).joy () ↔
      moreWays (new (bodily (atTime d (n+1)) r panel) (bodily (atTime d n) r panel))
        (released d r panel n u)) ∧
    (released d r panel n u a ↔ r.exerts (d.date (n+1)) u a) ∧
    (retainedRules d r panel n →
      ((feeling d (atTime d n) r panel (n+1)).joy () ↔ ∃ b, released d r panel n u b) ∧
      ((∃ k, arch.code y k ∧ ∀ z, d.event (n+1) o.subject z → code z k → z = a) →
        (feeling d (atTime d n) r panel (n+1)).joy ())) := by
  obtain ⟨met,other,cut,keep⟩ := trace
  obtain ⟨edge,needed,monitor⟩ := input
  obtain ⟨after,fixed,ready⟩ := recovery
  have loss := restraintOfHatred h reg hate need base current old same tight
  obtain ⟨z,carrier,_⟩ := loss.1
  obtain ⟨_,ask,active,effort⟩ := requestOfConstraint h op reg carrier.event loss.2 view dates law within
    edge needed monitor past met other cut keep opposed
  obtain ⟨seen,stop,_⟩ := RecallRelief.realized (marks := signature i) (start := n)
    (e := a) h reg past hit original ask active couple clear sign
  refine ⟨effort,seen,stop,fun _ _ => defeated d h reg stop,balance h hate need current after fixed,
    recovered h need loss current after fixed ready,?_⟩
  intro retained
  have gain := joyOfRelease h hate need current after fixed retained
  refine ⟨gain,?_⟩
  rintro ⟨k,key,back⟩
  obtain ⟨z,ev,mark⟩ := couple ask k key (active _ key)
  have eq := back z ev mark
  subst z
  apply gain.mpr
  rw [← releases h need current after fixed]
  exact ⟨a,⟨old.1,(),(ImaginedAffection.actual d h reg ev).input⟩,loss.2.1.2⟩

end Ethica.Proofs.III
