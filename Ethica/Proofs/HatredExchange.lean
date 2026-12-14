import Ethica.Proofs.ReciprocalKindness
import Ethica.Proofs.StrengthOfDesire
import Ethica.Proofs.PerceptualCounts

namespace Ethica.Proofs.III

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ApprovalEffort.Audience
open ReciprocatedHatred ReciprocatedHatred.Reading SelfAppraisal
open PowerVariation HelpfulImage StrengthOfDesire StrengthOfDesire.Circuit

variable {X F A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {x y : X} {u : Audience F y} {b : Bool} {l n base prior p q : Nat}

namespace HatredExchange

/-- III.43 does not repeat the proviso about having done
nothing to earn the other's attitude. Either establish III.40/41's
sufficient test, or inspect the explanations directly. -/
def evidence (s : Reading u) (b : Bool) :=
  (∃ (m : Reading.Memory u) (acts : List u.Y), s.unearned m b ∧
    (∀ a ∈ acts, ∃ t, m.earlier a t) ∧ s.covers acts ∧ s.refines acts) ∨
  ¬ s.survives b

theorem answer (s : Reading u) {names : u.Y → Prop}
    (seen : (incoming u names).attachment u.observer.subject b ())
    (support : evidence s b) : s.reply.attachment u.spectator b () := by
  rcases support with ⟨m,acts,no,dates,cover,meet⟩|off
  · cases b
    · exact (III.p40 s m seen no dates cover meet).2.2
    exact (III.p41 s m seen no dates cover meet).2.2
  exact (s.exactTest seen).mpr off

/-- Joint attribution. I can credit a remembered deed with
pleasing the other while needing the person in my explanation too.
Then III.41's sufficient innocence premise fails. -/
theorem shared (s : Reading u) (m : Reading.Memory u) {names : u.Y → Prop}
    (seen : (incoming u names).love u.observer.subject ())
    {a : u.Y} {t : Nat} (past : m.earlier a t)
    (both : ∀ req, s.active req → req a ∧ req u.spectator) :
    credits seeks (owns u.account m.view (m.back t) (u.trials.date u.date) a)
      u.response u.own (s.without a) ∧ ¬ s.unearned m true ∧
    evidence s true ∧ s.reply.love u.spectator () := by
  obtain ⟨_,_,self,_⟩ := III.p30 u.ground u.registered past.1 past.2.1 u.other
    u.hit (.inl ⟨rfl,u.recognition⟩) u.later u.clear u.unopposed
    (fun lt => ⟨u.cover lt,u.cover lt⟩) u.detect u.bodies
    u.pictured u.like u.safe u.neutral m.view m.dates (m.back t) past.2.2.1
    past.2.2.2 s.story s.scene s.fits (fun k test _ req law all =>
      (both req ⟨k,test,law,all⟩).1)
  have ok : evidence s true := by
    right
    intro live
    obtain ⟨req,active,off⟩ := s.absent live
    exact off (both req active).2
  have glad : seeks u.depicted := seen.1
  exact ⟨self.mpr glad,fun free => free a t past (self.mpr glad),ok,
    answer s (b := true) seen ok⟩

/-- An action becomes available for repair if the positive effort
wins the finite comparison and the agent returns the affection.
The same means need not repair every old loss. -/
def deployed (s : Reading u) (hostile friendly : X → Prop) (v : X) :=
  s.reply.love u.spectator () ∧ moreWays hostile friendly ∧ friendly v

def serves (rules : Story X X) (old now friendly : X → Prop) :=
  ∀ e, old e → ¬ now e → predicts rules friendly e

/-- Compare the resulting powers with the original stock.
The terminal trial tests the repair rules. No new exercises may
compensate for a missing one in this exact version. -/
structure Restoration (s : Reading u) (rules : Story X X) (old now : X → Prop)
    (hostile friendly terminal : X → Prop) : Prop where
  limit : ∀ e, terminal e → old e
  applied : ∀ e, old e → (terminal e ↔ now e ∨ predicts rules (deployed s hostile friendly) e)
  work : ∀ e, old e → ¬ now e → ∀ req, rules e req → ∃ v, req v

theorem restored {s : Reading u} {rules : Story X X} {old now hostile friendly terminal : X → Prop}
    (model : Restoration s rules old now hostile friendly terminal)
    (missing : ∃ e, old e ∧ ¬ now e)
    (bounded : ∃ k, Capacity terminal k)
    (kind : s.reply.love u.spectator ()) :
    ¬ moreWays terminal old ↔ moreWays hostile friendly ∧ serves rules old now friendly := by
  have all : ¬ moreWays terminal old ↔ ∀ e, old e → terminal e := by
    constructor
    · intro no e yes
      obtain ⟨k,cap⟩ := bounded
      exact Classical.byContradiction fun off => no ⟨k+1,adjoinMovement cap.1 model.limit yes off,
        fun fit => Nat.not_succ_le_self k (cap.2 _ fit)⟩
    rintro keep ⟨k,⟨g,inside,inj⟩,small⟩
    exact small ⟨g,fun i => keep _ (inside i),inj⟩
  rw [all]
  constructor
  · intro fixed
    have supports (e) (yes : old e) (no : ¬ now e) :=
      ((model.applied e yes).mp (fixed e yes)).resolve_left no
    obtain ⟨e,yes,no⟩ := missing
    obtain ⟨req,law,on⟩ := supports e yes no
    obtain ⟨v,mem⟩ := model.work e yes no req law
    refine ⟨(on v mem).2.1,?_⟩
    intro z hit off
    obtain ⟨row,rule,all⟩ := supports z hit off
    exact ⟨row,rule,fun v used => (all v used).2.2⟩
  rintro ⟨win,possible⟩ e yes
  apply (model.applied e yes).mpr
  by_cases on : now e
  · exact .inl on
  obtain ⟨req,law,all⟩ := possible e yes on
  exact .inr ⟨req,law,fun v used => ⟨kind,win,all v used⟩⟩

abbrev state (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (start finish : Nat) :=
  SoughtRelief.feeling d (atTime d start) r panel finish

def lost (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop) (start finish : Nat) :=
  fun e => body d r panel start e ∧ ¬ body d r panel finish e

/-- Old sadness persists exercise by exercise. Count the
additional missing exercises, even when a single response
would try to repair several at once. -/
theorem intensified (c : Circuit d r panel)
    (first : c.Trial l) (last : c.Trial n)
    (next : stronger d r panel false l n)
    (earlier : extendsPower d r panel false prior l)
    (later : extendsPower d r panel false l n) :
    properPart (lost d r panel prior l) (lost d r panel prior n) := by
  obtain ⟨e,hit,off⟩ := c.steps first last next
  exact ⟨fun z before => ⟨before.1,mt (later z) before.2⟩,
    e,⟨earlier e hit,off⟩,fun prev => prev.2 hit⟩

end HatredExchange

open HatredExchange

/-- III.43. Use a pictured message and the agent's simultaneous
change of power on one circuit. For hatred this is a further
loss starting from the unrepaired state. For love compare a gain
on a series whose smaller effort ties the original hostile one.
The trial indices name experiments, not chronological positions. -/
theorem p43 (c : Circuit d r panel) (m : c.Means)
    (s : Reading u) {names : u.Y → Prop}
    (seen : (incoming u names).attachment u.observer.subject b ())
    (source : evidence s b)
    (code : u.Y → X)
    (original : (state d r panel prior l).hate (code u.spectator) ())
    (old : c.Trial prior) (before : c.Trial base) (first : c.Trial l) (last : c.Trial n)
    (initial : b = true → stronger d r panel true base l)
    (same : b = false → base = prior)
    (low : Capacity (mind d r panel l) (u.pictured.body.number (fun _ => False)))
    (high : Capacity (mind d r panel n) (u.pictured.body.number (shown u.frame u.mark u.feeling)))
    (direction : extendsPower d r panel b base l) (nested : extendsPower d r panel b l n)
    (hate : Capacity (c.wants m prior l false) p)
    (small : Capacity (c.wants m base l b) p) (large : Capacity (c.wants m base n b) q) :
    s.reply.attachment u.spectator b () ∧
    (∃ e, panel e ∧ c.calls base n b e ∧ ¬ c.calls base l b e) ∧
    (p < q ↔ c.fresh m base l n b) ∧
    (b = false → properPart (lost d r panel prior l) (lost d r panel prior n)) ∧
    (b = true → ∀ rules j, c.Trial j → (∃ k, Capacity (body d r panel j) k) →
      (state d r panel prior j).cause (code u.spectator) () →
      Restoration s rules (body d r panel prior) (body d r panel l)
        (c.wants m prior l false) (c.wants m base n b) (body d r panel j) →
      (¬ (state d r panel prior j).hate (code u.spectator) () ↔ c.fresh m base l n b ∧
        serves rules (body d r panel prior) (body d r panel l) (c.wants m base n b))) := by
  have back := answer s seen source
  have start : stronger d r panel b base l := by
    cases b
    · rw [same rfl]
      exact original.1
    exact initial rfl
  have change : stronger d r panel b l n := by
    obtain ⟨_,identical,_⟩ := u.imitation
    have pair := u.own.body.sameNumber _ (u.own.similar _ u.like)
    have align : u.own.body.number u.signs =
        u.pictured.body.number (shown u.frame u.mark u.feeling) :=
      (u.own.limited identical).trans (pair _)
    rw [← align] at high
    rw [← pair] at low
    cases b
    · exact (PerceptualCounts.moreWaysIff high low).mpr
        ((u.own.body.direction _).2.1.mp back.1)
    exact (PerceptualCounts.moreWaysIff low high).mpr
      ((u.own.body.direction _).1.mp back.1)
  have test := III.p37 c m before first last start change direction nested small large
  refine ⟨back,test.2.1,test.2.2.2.1,?_,?_⟩
  · rintro rfl
    rw [← same rfl]
    exact intensified c first last change direction nested
  rintro rfl rules j final bound still realize
  have miss := c.steps (b := false) old first original.1
  have link := restored realize miss bound back
  have win := (PerceptualCounts.moreWaysIff hate large).trans test.2.2.2.1
  have iff : (state d r panel prior j).hate (code u.spectator) () ↔
      moreWays (body d r panel j) (body d r panel prior) := by
    refine (and_iff_left still).trans ?_
    change moreWays (mind d r panel j) (mind d r panel prior) ↔ _
    simp only [mind,body,moreWays,thresholds c.ground c.need final.power,
      thresholds c.ground c.need old.power]
  exact (not_congr iff).trans (link.trans (and_congr_left fun _ => win))

end Ethica.Proofs.III
