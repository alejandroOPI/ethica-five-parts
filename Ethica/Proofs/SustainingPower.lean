import Ethica.Proofs.StrengthOfDesire
import Ethica.Proofs.AffirmPower

namespace Ethica.Proofs.III

open I II PartII PartIII AwareEffort ActualEssence Sustaining PursuingImages
open PowerVariation HelpfulImage StrengthOfDesire StrengthOfDesire.Circuit

variable {X A W O N Act K V M B D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {r : CausalAccount f} {d : Trials o Nat} {panel members : X → Prop}
  {p : Production f} {q : Scope f Nat} {t : History f W Act} {m : Mechanism f Act K V}
  {out : Output X K V} {nature : X → W → N} {world : World X}
  {e z : X} {n : Nat} {tests : X → M → Prop} {signal : W → B}

namespace SustainingPower

/-- Test an arbitrary stock of contributions. Every characteristic
mark must have a present carrier. Some contribution reaches that
carrier's idea and there is a path back to the mind. No striving,
choice of act, or access to its answers occurs in this test. -/
def backed (d : Trials o Nat) (q : Scope f Nat) (tests : X → M → Prop)
    (e : X) (n : Nat) (stock : X → K → V → Prop) :=
  ∀ key, tests e key → ∃ z, d.event n o.subject z ∧ tests z key ∧
    ∃ y k v, Link q (i.idea o.subject) y ∧
      (y = i.idea z ∨ Path (Link q) y (i.idea z)) ∧
      Path (Link q) (i.idea z) (i.idea o.subject) ∧ stock y k v

/-- The three semantic tests of Image.affirms, without imposing
a syntax or finiteness on the family of characteristic marks. -/
def affirms (d : Trials o Nat) (q : Scope f Nat) (tests : X → M → Prop)
    (e : X) (n : Nat) (stock : X → K → V → Prop) :=
  backed d q tests e n stock ∧
  ¬ backed d q tests e n (fun (_ : X) (_ : K) (_ : V) => False) ∧
  ∀ more, (∀ y k v, stock y k v → more y k v) → backed d q tests e n more

theorem exactTest (stock : X → K → V → Prop) :
    affirms d q tests e n stock ↔ backed d q tests e n stock ∧ ∃ key, tests e key := by
  constructor
  · rintro ⟨yes,no,_⟩
    exact ⟨yes,Classical.byContradiction fun empty =>
      no fun key mark => (empty ⟨key,mark⟩).elim⟩
  rintro ⟨yes,key,mark⟩
  refine ⟨yes,?_,?_⟩
  · intro empty
    obtain ⟨_,_,_,_,_,_,_,_,_,bad⟩ := empty key mark
    exact bad
  intro more extendsStock j good
  obtain ⟨z,hit,kind,y,k,v,start,reach,back,answer⟩ := yes j good
  exact ⟨z,hit,kind,y,k,v,start,reach,back,extendsStock y k v answer⟩

/-- For images, only outputs which can return through a carrier
matter. The unrestricted act can have other outputs. A conditional
contribution in the test is enough to find a standing route,
because the supply links are registered independently. -/
theorem profile (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (aware : conscious q nature t m out (i.idea o.subject) signal (d.date n))
    (marked : ∃ key, tests e key) :
    let x := i.idea o.subject
    let work := striving q t m out x (d.date n)
    ∃ a, t.acts (d.date n) x a ∧ (∀ b, t.acts (d.date n) x b → b = a) ∧
      work = marks m out (feeds q x) x a ∧
      (marks m out (fun _ => True) x a = work ↔
        ∀ k y, out x k (m.test a k) = some y → feeds q x y) ∧
      (pursuit d q t m out tests e n ↔ affirms d q tests e n work) ∧
      (pursuit d q t m out tests e n ↔
        affirms d q tests e n (marks m out (fun _ => True) x a)) := by
  intro x work
  obtain ⟨_,_,_,knows⟩ := aware
  have live := (knows _ rfl).1.1
  obtain ⟨_,a,active,only,eq,all,_⟩ := III.p7 h op law.dates
    law.supply (law.needed.withdrawal law.supply law.own) out (fun y via => law.register y via.1) live
  have forward (effort : pursuit d q t m out tests e n) : backed d q tests e n work := by
    intro key good
    obtain ⟨z,hit,sign,y,k,via,reach,back,_,_,b,_,_,_,answer⟩ := effort key good
    exact ⟨z,hit,sign,y,k,m.test b k,via.1.1,reach,back,answer⟩
  have reverse {stock : X → K → V → Prop} (yes : backed d q tests e n stock) :
      pursuit d q t m out tests e n := by
    intro key good
    obtain ⟨z,hit,sign,y,_,_,start,reach,back,_⟩ := yes key good
    have ret : Path (Link q) y x :=
      reach.elim (fun same => same.symm ▸ back) (fun path => joinPath path back)
    obtain ⟨k,send⟩ := law.register y start
    have via : route q out x y k := ⟨⟨start,ret⟩,send⟩
    exact ⟨z,hit,sign,y,k,via,reach,back,(onRoute h op law.returning via live).1⟩
  refine ⟨a,active,only,eq,all,⟨fun effort => (exactTest _).mpr ⟨forward effort,marked⟩,
    fun yes => reverse yes.1⟩,⟨?_,fun yes => reverse yes.1⟩⟩
  intro effort
  have yes := (exactTest work).mpr (show backed d q tests e n work ∧ ∃ key, tests e key
    from ⟨forward effort,marked⟩)
  refine (exactTest _).mpr ⟨yes.2.2 _ ?_,marked⟩
  intro y k v answer
  change striving q t m out x (d.date n) y k v at answer
  rw [eq] at answer
  exact ⟨trivial,answer.2⟩

/-- When some capacity is removed, failure of backing identifies
an earlier answer that was exercised on a route to a lost mark.
This comparison holds the physical image and supply paths fixed. -/
theorem missing {stock later : X → K → V → Prop}
    (yes : affirms d q tests e n stock) (no : ¬ backed d q tests e n later) :
    ∃ key z y k v, tests e key ∧ d.event n o.subject z ∧ tests z key ∧
      (y = i.idea z ∨ Path (Link q) y (i.idea z)) ∧ stock y k v ∧ ¬ later y k v := by
  apply Classical.byContradiction
  intro none
  apply no
  intro key good
  obtain ⟨z,hit,sign,y,k,v,start,reach,back,answer⟩ := yes.1 key good
  exact ⟨z,hit,sign,y,k,v,start,reach,back,Classical.byContradiction fun off =>
    none ⟨key,z,y,k,v,good,hit,sign,reach,answer,off⟩⟩

variable (c : Circuit d r panel)

/-- A stricter meaning of power. Read only affirmative answers
to the tests of the chosen exercises, retaining their names. -/
def decode (stock : X → c.K → Prop → Prop) (y : X) :=
  ∃ a, panel a ∧ i.idea a = y ∧ stock (c.partner a) (c.wire a) True

abbrev replies (n : Nat) :=
  striving c.q c.t c.m c.out (i.idea o.subject) (d.date n)

theorem positiveIff (trial : c.Trial n) (check : panel z) :
    replies c n (c.partner z) (c.wire z) True ↔ body d r panel n z := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro off
    have no := (c.response trial check false).mpr (iff_of_false off Bool.false_ne_true)
    obtain ⟨_,_,a,_,only,eq,_⟩ := (no _ rfl).1.1
    have bad := (no _ rfl).2
    unfold replies at yes
    rw [eq] at yes bad
    exact Bool.false_ne_true (of_eq_true (bad.2.2.symm.trans yes.2.2))
  intro hit
  have yes := (c.response trial check true).mpr (iff_of_true hit rfl)
  have answer := (yes _ rfl).2
  rwa [eq_true (show true = true from rfl)] at answer

/-- A literal equality on the III.11 panel. Negative replies
are real exertions too, and are discarded by this projection. -/
theorem recovered (trial : c.Trial n) :
    decode c (replies c n) = mind d r panel n := by
  funext y
  apply propext
  rw [mind,correspondence c.ground c.need trial.power]
  exact ⟨fun ⟨a,key,eq,on⟩ => ⟨a,(positiveIff c trial key).mp on,eq⟩,
    fun ⟨a,hit,eq⟩ => ⟨a,hit.1,eq,(positiveIff c trial hit.1).mpr hit⟩⟩

/-- Treat a named ability as the content, rather than the
support of its image. Here the independent test for affirmation
is the agent's answer on this specific wire. -/
theorem abilityIff (trial : c.Trial n) (check : panel z) :
    (Image.can (i.idea z)).affirms (decode c (replies c n)) ↔ c.known n z true := by
  rw [recovered c trial,c.response trial check true]
  have carried : mind d r panel n (i.idea z) ↔ body d r panel n z := by
    rw [mind,correspondence c.ground c.need trial.power]
    refine ⟨?_,fun hit => ⟨z,hit,rfl⟩⟩
    rintro ⟨a,hit,eq⟩
    have same : a = z := by simpa only [i.faithful] using congrArg i.object eq
    exact same ▸ hit
  exact ⟨fun yes => iff_of_true (carried.mp yes.1) rfl,fun known =>
    ⟨carried.mpr (known.mpr rfl),id,fun _ more => more _ (carried.mpr (known.mpr rfl))⟩⟩

theorem circuitProfile (trial : c.Trial n) (marked : ∃ key, tests e key) :
    pursuit d c.q c.t c.m c.out tests e n ↔ affirms d c.q tests e n (replies c n) := by
  obtain ⟨_,hit⟩ := trial.event
  have aware := SupportForImages.awareness c.ground c.op c.reg hit c.view c.dates c.law trial.within
  obtain ⟨_,_,_,_,_,test,_⟩ := profile c.ground c.op c.law aware marked
  exact test

end SustainingPower

open SustainingPower

/-- III.54 on the reading that the image affirms the mind's
contribution to sustaining it. Use the registered affection of
III.9 to identify the striving subject. A pursued image need not
depict success in an independently selected activity. -/
theorem p54 (d : Trials o Nat) (view : Form.Display o)
    (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (sync : ∀ v, q.present (i.idea o.subject) v 0 ↔ f.holds v (i.idea o.subject))
    (ev : BodyEvidence o p r o.subject D)
    (now : d.date n = o.now) (dates : IdeaEvents.agrees i o.subject)
    (marked : ∃ key, tests e key) :
    let x := i.idea o.subject
    let work := striving q t m out x (d.date n)
    First o.toActivity x ∧ conscious q nature t m out x (view.atLevel 1) (d.date n) ∧
    ∃ a, t.acts (d.date n) x a ∧ (∀ b, t.acts (d.date n) x b → b = a) ∧
      work = marks m out (feeds q x) x a ∧
      (marks m out (fun _ => True) x a = work ↔
        ∀ k y, out x k (m.test a k) = some y → feeds q x y) ∧
      (pursuit d q t m out tests e n ↔ affirms d q tests e n work) ∧
      (pursuit d q t m out tests e n ↔
        affirms d q tests e n (marks m out (fun _ => True) x a)) := by
  obtain ⟨first,_,aware,_⟩ := III.p9 view h op law.returning
    (fun v _ => (sync v).mpr) ev (fun v _ => (dates v).mpr)
  rw [← now] at aware
  exact ⟨first,aware,SustainingPower.profile h op law aware marked⟩

end Ethica.Proofs.III
