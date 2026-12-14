import Ethica.Proofs.SustainingPower
import Ethica.Proofs.PerceptualCounts
import Ethica.Proofs.SelfAppraisal

namespace Ethica.Proofs.III

open I II PartII PartIII PowerVariation HelpfulImage PursuingImages SustainingPower
open StrengthOfDesire StrengthOfDesire.Circuit

variable {X A W O M : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {a e : X} {l n j k : Nat} {tests : X → M → Prop} {key : M}

namespace FeltIncapacity

variable (c : Circuit d r panel)

/-- A present, veridical negative self-assessment. Neither the
assessment nor its content refers to an earlier condition. -/
def inability (n : Nat) (a : X) :=
  c.known n a false ∧
    Image.holds (decode c (replies c n)) (.deny (.can (i.idea a)))

theorem inabilityIff (now : c.Trial n) (check : panel a) :
    inability c n a ↔ ¬ body d r panel n a := by
  rw [inability,c.response now check false,recovered c now]
  constructor
  · exact fun yes on => Bool.false_ne_true (yes.1.mp on)
  intro off
  refine ⟨iff_of_false off Bool.false_ne_true,?_⟩
  change ¬ mind d r panel n (i.idea a)
  rw [mind,correspondence c.ground c.need now.power]
  rintro ⟨z,hit,eq⟩
  have same : z = a := by simpa only [i.faithful] using congrArg i.object eq
  exact off (same ▸ hit)

/-- A monitored input is sufficient with the other contributors
ready and necessary in the absence of a bypass. -/
def inputOn (n : Nat) (a : X) :=
  r.exerts (d.date n) (i.idea (c.source a)) (i.idea a)

theorem onIff (now : c.Trial n) (check : panel a) :
    inputOn c n a ↔ body d r panel n a := by
  have active : mind d r panel n (i.idea a) ↔ body d r panel n a := by
    rw [mind,correspondence c.ground c.need now.power]
    refine ⟨?_,fun hit => ⟨a,hit,rfl⟩⟩
    rintro ⟨z,hit,eq⟩
    have same : z = a := by simpa only [i.faithful] using congrArg i.object eq
    exact same ▸ hit
  rw [← active]
  constructor
  · intro on
    obtain ⟨req,rule,own,_,other⟩ := now.standBy a check
    refine ⟨⟨a,check,rfl⟩,(),req,rule,own,?_⟩
    intro u used
    by_cases same : u = i.idea (c.source a)
    · exact same.symm ▸ on
    exact other u used same
  rintro ⟨_,_,req,rule,own,acts⟩
  exact acts _ (Classical.byContradiction fun no =>
    now.sole a check ⟨req,rule,own,no,acts⟩)

/-- The extra link from sustaining an image to exercising a
particular ability. Every present carrier of one required mark
engages the monitored contributor. No carrier is assumed to exist. -/
def engaged (tests : X → M → Prop) (key : M) (l : Nat) (a : X) :=
  ∀ z, d.event l o.subject z → tests z key →
    z = c.source a ∧ r.exerts (d.date l) (i.idea z) (i.idea a)

theorem earlier (before : c.Trial l) (check : panel a)
    (aim : pursuit d c.q c.t c.m c.out tests e l)
    (marked : tests e key) (link : engaged c tests key l a) :
    (Image.can (i.idea a)).affirms (decode c (replies c l)) := by
  have supported := (circuitProfile c before ⟨key,marked⟩).mp aim
  obtain ⟨z,hit,matchKey,_⟩ := supported.1 key marked
  obtain ⟨rfl,active⟩ := link z hit matchKey
  exact (abilityIff c before check).mpr ((c.response before check true).mpr
    (iff_of_true ((onIff c before check).mp active) rfl))

/-- The standing test survives the loss of its earlier answer.
Both the missing response and a new conscious call are specific
to the exercise. The rest of the panel is unrestricted. -/
theorem stopped (before : c.Trial l) (now : c.Trial n) (check : panel a)
    (aim : pursuit d c.q c.t c.m c.out tests e l)
    (marked : tests e key) (link : engaged c tests key l a)
    (seen : inability c n a) :
    c.calls l n false a ∧
    replies c l (c.partner a) (c.wire a) True ∧
    ¬ replies c n (c.partner a) (c.wire a) True ∧
    (mind d r panel l (i.idea a) ∧ ¬ mind d r panel n (i.idea a)) := by
  have had := earlier c before check aim marked link
  have old := (abilityIff c before check).mp had
  have active := ((c.response before check true).mp old).mpr rfl
  have gone := (inabilityIff c now check).mp seen
  have no : ¬ decode c (replies c n) (i.idea a) := seen.2
  rw [recovered c before] at had
  rw [recovered c now] at no
  exact ⟨⟨old,seen.1⟩,(positiveIff c before check).mpr active,
    mt (positiveIff c now check).mp gone,had.1,no⟩

/-- Count the unmatched thoughts on both sides of a finite
comparison. The common bodily exercises are counted only once. -/
theorem balance (before : c.Trial l) (now : c.Trial n)
    (old : Capacity (mind d r panel l) j) (current : Capacity (mind d r panel n) k) :
    let first := mind d r panel l
    let last := mind d r panel n
    moreWays last first ↔
      moreWays (fun y => last y ∧ ¬ first y) (fun y => first y ∧ ¬ last y) := by
  intro first last
  let both := fun z => body d r panel l z ∧ body d r panel n z
  have left (y) : first y ↔ ∃ z, body d r panel l z ∧ i.idea z = y :=
    correspondence c.ground c.need before.power y
  have right (y) : last y ↔ ∃ z, body d r panel n z ∧ i.idea z = y :=
    correspondence c.ground c.need now.power y
  have shared (y) : (∃ z, both z ∧ i.idea z = y) ↔ first y ∧ last y := by
    rw [left,right]
    refine ⟨fun ⟨z,b,eq⟩ => ⟨⟨z,b.1,eq⟩,⟨z,b.2,eq⟩⟩,?_⟩
    rintro ⟨⟨z,yes,rfl⟩,w,hit,eq⟩
    have same : w = z := by simpa only [i.faithful] using congrArg i.object eq
    exact ⟨z,⟨yes,same ▸ hit⟩,rfl⟩
  have rep₁ : ∀ z, both z → first (i.idea z) := fun z h => (left _).mpr ⟨z,h.1,rfl⟩
  have rep₂ : ∀ z, both z → last (i.idea z) := fun z h => (right _).mpr ⟨z,h.2,rfl⟩
  obtain ⟨xs,listed⟩ := listMovements old
  obtain ⟨t,count⟩ := finiteCapacity (items := both) (xs.map i.object) (by
    intro z h
    exact List.mem_map.mpr ⟨_,listed _ (rep₁ z h),i.faithful z⟩)
  obtain ⟨le₁,gone⟩ := PerceptualCounts.remainder rep₁ count old
  obtain ⟨le₂,gain⟩ := PerceptualCounts.remainder rep₂ count current
  have lEq : PerceptualCounts.Extra i both first = fun y => first y ∧ ¬ last y := by
    funext y
    apply propext
    rw [PerceptualCounts.Extra,shared]
    exact and_congr_right fun yes => not_congr (and_iff_right yes)
  have rEq : PerceptualCounts.Extra i both last = fun y => last y ∧ ¬ first y := by
    funext y
    apply propext
    rw [PerceptualCounts.Extra,shared]
    exact and_congr_right fun yes => not_congr (and_iff_left yes)
  rw [lEq] at gone
  rw [rEq] at gain
  rw [PerceptualCounts.moreWaysIff current old,PerceptualCounts.moreWaysIff gain gone]
  omega

open FellowFeeling SelfAppraisal Affect

/-- III.55C. Represent censure by sadness attributed to one's
own deed as in III.30. In a comparison where this response blocks
specified contributors, its effect on an existing loss depends on
whether any of them still worked. Measure both drops from the
same starting capacity. The coupling of the panels is explicit. -/
theorem censure {F : Type} {felt : Affect} {own : Prop} {p : Constitution F}
    {without : F → Prop} {start : Nat} (sensitive : X → Prop)
    (quiet : c.Trial l) (heard : c.Trial n)
    (prior : Capacity (mind d r panel l) j) (after : Capacity (mind d r panel n) k)
    (down : j < start) (credit : credits avoids own felt p without)
    (gates : ∀ z, panel z → (inputOn c n z ↔ inputOn c l z ∧
      ¬ (sensitive z ∧ credits avoids own felt p without))) :
    start - j < start - k ↔ ∃ z, sensitive z ∧ c.known l z true ∧ panel z := by
  have first : Capacity (body d r panel l) j :=
    ⟨(thresholds c.ground c.need quiet.power j).mpr prior.1,
      fun m fit => prior.2 m ((thresholds c.ground c.need quiet.power m).mp fit)⟩
  have last : Capacity (body d r panel n) k :=
    ⟨(thresholds c.ground c.need heard.power k).mpr after.1,
      fun m fit => after.2 m ((thresholds c.ground c.need heard.power m).mp fit)⟩
  have keep (z : X) (hit : body d r panel n z) : body d r panel l z :=
    (onIff c quiet hit.1).mp ((gates z hit.1).mp ((onIff c heard hit.1).mpr hit)).1
  rw [show start - j < start - k ↔ k < j by omega,freshMovement last first keep]
  constructor
  · rintro ⟨z,yes,no⟩
    refine ⟨z,Classical.byContradiction fun off => no ?_,
      (c.response quiet yes.1 true).mpr (iff_of_true yes rfl),yes.1⟩
    exact (onIff c heard yes.1).mp ((gates z yes.1).mpr
      ⟨(onIff c quiet yes.1).mpr yes,fun h => off h.1⟩)
  rintro ⟨z,hit,yes,check⟩
  exact ⟨z,((c.response quiet check true).mp yes).mpr rfl,
    fun on => ((gates z check).mp ((onIff c heard check).mpr on)).2 ⟨hit,credit⟩⟩

end FeltIncapacity

open FeltIncapacity

/-- III.55, taking the imagined weakness as the restraint of a
specific exercise of power. Excluding replacement is sufficient.
The exact condition allowing other arrivals is given by balance. -/
theorem p55 (c : Circuit d r panel)
    (before : c.Trial l) (now : c.Trial n) (check : panel a)
    (aim : pursuit d c.q c.t c.m c.out tests e l)
    (marked : tests e key) (link : engaged c tests key l a)
    (seen : inability c n a) (finite : Capacity (body d r panel n) k)
    (noNew : ∀ z, body d r panel n z → body d r panel l z) :
    c.calls l n false a ∧
    replies c l (c.partner a) (c.wire a) True ∧
    ¬ replies c n (c.partner a) (c.wire a) True ∧
    (mind d r panel l (i.idea a) ∧ ¬ mind d r panel n (i.idea a)) ∧
    moreWays (mind d r panel n) (mind d r panel l) := by
  obtain ⟨call,yes,no,loss⟩ := stopped c before now check aim marked link seen
  have extra := adjoinMovement finite.1 noNew ((positiveIff c before check).mp yes)
    ((inabilityIff c now check).mp seen)
  exact ⟨call,yes,no,loss,k+1,(thresholds c.ground c.need before.power _).mp extra,
    fun fit => Nat.not_succ_le_self _ (finite.2 _
      ((thresholds c.ground c.need now.power _).mpr fit))⟩

end Ethica.Proofs.III
