import Ethica.Proofs.Reversal

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y F : Type}

inductive Pursuit
  | presence
  | pleasure
  | returnLove

/-- Compare the same encounter twice. The ordinary injury is measured
from neutral. In the second history the subject had once expected the
return described by the gift. A movement may serve several ends. -/
structure Rupture (X Y F : Type) where
  g : Gift X Y F
  subject : HEq g.image.viewer.body g.scene.viewer.body
  other : HEq g.image.other g.scene.object
  injury : X
  apart : injury ≠ g.scene.a.neutral
  early : List Nat
  late : List Nat
  backs : g.scene.a.Entity → Pursuit → Prop

namespace Rupture

variable (r : Rupture X Y F)

def after : Scene X := { r.g.scene with
  option := fun b => if b then r.injury else r.g.scene.a.neutral
  different := r.apart }

def former : Outlook X := ⟨r.g.scene,r.early⟩
def later : Outlook X := ⟨r.after,r.late⟩
def hurt := (r.g.scene.attitude r.injury).hate r.g.scene.object ()

def notices (qs : List Nat) := crosses qs r.g.image.start r.g.image.finish

def welcomes := 0 < (r.former.reaction r.g.image.depicted r.g.image.shown).joy
def resents := 0 < (r.later.reaction r.g.image.depicted r.g.image.shown).pain

def pursued : Pursuit → Prop
  | .presence => r.g.scene.affirms ∧ r.g.means.tries true
  | .pleasure => r.welcomes ∧ r.g.means.aims true r.g.expects
      (fun _ => r.g.predicted.felt r.g.now r.g.image.observed ∧ seeks r.g.image.observed)
  | .returnLove => r.g.aims

/-- Opposition concerns the forecast of this service. A different
way of obtaining a return need not carry the same conflict. -/
def opposed : Pursuit → Prop
  | .presence => r.after.denies
  | .pleasure => r.resents
  | .returnLove => r.g.accepted ∧ r.resents

theorem love : r.former.prior true := by
  have imitated := (imitationDisplay _ r.g.image.alike r.g.image.accurate r.g.image.openMarks).1.mpr
    r.g.pleasure
  exact (r.g.scene.attitudeIff _ r.g.external).1.mpr (r.g.gains imitated)

theorem turns (fixed : r.g.scene.noReplacement) (pain : r.hurt) :
    (r.welcomes ↔ r.notices r.early) ∧ (r.resents ↔ r.notices r.late) := by
  have pleased := (outlookLove r.former r.love fixed r.g.image.depicted).2.1
    r.g.image.start r.g.image.finish
  have grieved := (outlookHate r.later pain (Or.inl rfl) r.g.image.depicted).2.1
    r.g.image.start r.g.image.finish
  have positive (a b : Nat) : 0 < a - b ↔ b < a := ⟨Nat.lt_of_sub_pos,Nat.sub_pos_of_lt⟩
  exact ⟨(positive _ _).trans pleased,(positive _ _).trans grieved⟩

theorem route : r.g.means.analyzed ∧ r.g.means.imagined true := by
  have back : r.g.means.analyzed := by
    apply II.narrowAnalysis r.g.analyzed
    rintro u ⟨_,h⟩
    exact h.2
  exact ⟨back,(r.g.means.routeIff back _).mpr ⟨_,⟨rfl,rfl⟩,r.g.performed⟩⟩

theorem projects (motive : r.g.FromLove) (fixed : r.g.scene.noReplacement)
    (pain : r.hurt) (seen : r.notices r.early) :
    (∀ goal, r.pursued goal) ∧ (∀ goal, r.opposed goal ↔
      goal = .presence ∨ r.notices r.late) := by
  obtain ⟨old,new⟩ := r.turns fixed pain
  obtain ⟨aim,returns⟩ := r.g.seeksReturn motive
  have gain := (r.g.scene.attitudeIff _ r.g.external).1.mp r.love
  obtain ⟨affirm,attempt⟩ := representedMeans r.g.means r.route.1 true gain r.route.2
  have decline : r.after.loss := (r.g.scene.attitudeIff _ r.g.external).2.mp pain
  have deny := (reliefOption r.after decline (Or.inl rfl)).1
  constructor
  · intro goal
    cases goal with
    | presence => exact ⟨affirm,attempt⟩
    | pleasure =>
      exact ⟨old.mpr seen,r.g.means.aimsAt attempt _ _ (fun _ h => ⟨(),h.2⟩)
        (fun _ _ _ _ => ⟨r.g.felt,r.g.pleasure⟩)⟩
    | returnLove => exact aim
  · intro goal
    cases goal <;> simp [opposed,deny,returns,new]

/-- A goal can keep a modification available only if it is pursued
and unopposed. Suppressing opposition leaves ordinary injury intact. -/
def support (inhibit : Bool) (u : r.g.scene.a.Entity) :=
  ∃ goal, r.backs u goal ∧ r.pursued goal ∧ (inhibit = true → ¬ r.opposed goal)

def available (inhibit : Bool) (u : r.g.scene.a.Entity) :=
  r.g.scene.activity r.injury u ∨ r.support inhibit u

def outcome (actual : X) :=
  ∀ u, r.g.scene.activity actual u ↔ r.available true u

def origin :=
  ∀ u, r.g.scene.activity (r.g.scene.option true) u ↔
    r.g.scene.activity r.g.scene.a.neutral u ∨ r.support false u

def exposed := ∃ u goal, ¬ r.g.scene.activity r.injury u ∧
  r.backs u goal ∧ goal ≠ .presence

def difference := ∃ u, r.available false u ∧ ¬ r.available true u

/-- If the change in the other's condition escapes attention, only
a surviving contribution outside the ordinary repertoire can matter. -/
theorem surviving (motive : r.g.FromLove) (fixed : r.g.scene.noReplacement)
    (pain : r.hurt) (seen : r.notices r.early) {actual : X} (atEnd : r.outcome actual) :
    r.g.scene.a.mind r.injury < r.g.scene.a.mind actual ↔ ¬ r.notices r.late ∧ r.exposed := by
  obtain ⟨old,now⟩ := r.projects motive fixed pain seen
  have keep (u) (h : r.g.scene.activity r.injury u) := (atEnd u).mpr (Or.inl h)
  rw [← (parallelScales r.g.scene.a.toMeasures _ _).1,Measures.body,Measures.body,
    scaleComparison r.g.scene.a.bodyScale,
    freshMovement (r.g.scene.a.countBody _) (r.g.scene.a.countBody _) keep]
  constructor
  · rintro ⟨u,yes,no⟩
    obtain ⟨goal,backs,_,free⟩ := ((atEnd u).mp yes).resolve_left no
    have off := mt (now goal).mpr (free rfl)
    exact ⟨fun h => off (Or.inr h),u,goal,no,backs,fun h => off (Or.inl h)⟩
  · rintro ⟨miss,u,goal,no,backs,ne⟩
    exact ⟨u,(atEnd u).mpr (Or.inr ⟨goal,backs,old goal,fun _ h =>
      miss (((now goal).mp h).resolve_left ne)⟩),no⟩

theorem samePower (motive : r.g.FromLove) (fixed : r.g.scene.noReplacement)
    (pain : r.hurt) (seen : r.notices r.early) {actual : X} (atEnd : r.outcome actual) :
    r.g.scene.a.mind actual = r.g.scene.a.mind r.injury ↔ r.notices r.late ∨ ¬ r.exposed := by
  have rise := r.surviving motive fixed pain seen atEnd
  have keep : r.g.scene.a.body r.injury ≤ r.g.scene.a.body actual :=
    r.g.scene.bodyOrder ⟨id,fun u h => (atEnd u).mpr (Or.inl h),fun _ _ _ _ h => h⟩
  have no := mt (parallelScales r.g.scene.a.toMeasures actual r.injury).1.mpr (Nat.not_lt_of_ge keep)
  by_cases h : r.notices r.late <;> by_cases e : r.exposed <;> simp [h,e] at rise ⊢ <;> omega

/-- No representability premise is needed for full obstruction.
The injury itself realizes the remaining possibilities. -/
theorem realized (motive : r.g.FromLove) (fixed : r.g.scene.noReplacement)
    (pain : r.hurt) (seen : r.notices r.early) :
    r.outcome r.injury ↔ r.notices r.late ∨ ¬ r.exposed := by
  constructor
  · intro actual
    exact (r.samePower motive fixed pain seen actual).mp rfl
  · intro reason u
    refine ⟨Or.inl,?_⟩
    rintro (yes|⟨goal,backs,_,free⟩)
    · exact yes
    have unopposed := mt ((r.projects motive fixed pain seen).2 goal).mpr (free rfl)
    have hidden := reason.resolve_left (fun h => unopposed (Or.inr h))
    exact Classical.byContradiction fun no =>
      hidden ⟨u,goal,no,backs,fun eq => unopposed (Or.inl eq)⟩

/-- Compare the same injury with and without opposition to the old
projects. The difference must concern an attainable modification,
even if three descriptions apply to the same service. -/
theorem witness (blocked : ∀ goal, r.opposed goal) :
    r.difference ↔ ∃ u, r.support false u ∧ ¬ r.g.scene.activity r.injury u := by
  constructor
  · rintro ⟨u,yes,no⟩
    have missing : ¬ r.g.scene.activity r.injury u := fun h => no (Or.inl h)
    exact ⟨u,yes.resolve_left missing,missing⟩
  · rintro ⟨u,h,no⟩
    refine ⟨u,Or.inr h,?_⟩
    rintro (old|⟨goal,_,_,free⟩)
    · exact no old
    · exact free rfl (blocked goal)

/-- Injury alone can remove neutral possibilities. If it supplies
none outside them, the former gain guarantees a witness. -/
def depletion := ∀ u, r.g.scene.activity r.injury u →
  r.g.scene.activity r.g.scene.a.neutral u

theorem detectable (old : r.origin) (loss : r.depletion)
    (blocked : ∀ goal, r.opposed goal) : r.difference := by
  have gain := (r.g.scene.attitudeIff _ r.g.external).1.mp r.love
  have more := (scaleComparison r.g.scene.a.bodyScale _ _).mp gain
  have keep (u) (yes : r.g.scene.activity r.g.scene.a.neutral u) := (old u).mpr (Or.inl yes)
  obtain ⟨u,openAt,no⟩ := (freshMovement (r.g.scene.a.countBody _)
    (r.g.scene.a.countBody _) keep).mp more
  exact (r.witness blocked).mpr ⟨u,((old u).mp openAt).resolve_left no,fun h => no (loss u h)⟩

/-- Attribution convention. Carry the idea of the injuring cause
over to the loss of projects when switching off the opposition it
provokes would restore at least one possibility. -/
def names (b : Bool) (x : r.g.scene.a.Entity) :=
  (r.g.scene.attitude r.injury).cause x () ∧ (b = false → r.difference)

def ordinary := (r.g.scene.transition r.g.scene.a.neutral r.injury).pain
def joy := (r.g.scene.transition r.g.scene.a.neutral (r.g.scene.option true)).joy
noncomputable def hatred (actual : X) := r.g.scene.directedChange actual r.names false

/-- Project obstruction is tested independently of causal credit. -/
theorem attribution (motive : r.g.FromLove) (fixed : r.g.scene.noReplacement)
    (pain : r.hurt) (seen : r.notices r.early) (noticed : r.notices r.late)
    {actual : X} (atEnd : r.outcome actual) :
    let c := r.g.scene
    (∀ goal, r.pursued goal ∧ r.opposed goal) ∧
    (c.stages actual r.names).hate c.object true ∧
    (¬ ∃ b, (c.stages actual r.names).love c.object b) ∧
    (c.transition (c.option true) actual).pain = r.ordinary + r.joy ∧
    (r.ordinary < r.hatred actual ↔ r.difference) ∧
    (r.difference → r.hatred actual = r.ordinary + r.joy) ∧
    (¬ r.difference → r.hatred actual = r.ordinary) := by
  intro c
  obtain ⟨old,opposition⟩ := r.projects motive fixed pain seen
  have same := (r.samePower motive fixed pain seen atEnd).mpr (Or.inl noticed)
  have eq : c.transition c.a.neutral actual = c.transition c.a.neutral r.injury := by
    simp only [c,Scene.transition,same]
  have now : (c.attitude actual).hate c.object () :=
    ⟨show 0 < (c.transition c.a.neutral actual).pain from eq.symm ▸
      (show 0 < (c.transition c.a.neutral r.injury).pain from pain.1),pain.2⟩
  have credit : r.names true c.object := ⟨pain.2,by simp⟩
  have extra : r.names false c.object ↔ r.difference :=
    ⟨fun h => h.2 rfl,fun h => ⟨pain.2,fun _ => h⟩⟩
  have h := endpointLoss c r.love r.g.means r.route.1 r.route.2 actual now r.names credit
  have stages := c.reversal actual r.names false r.love.1 now.1 credit
  have base : (c.transition c.a.neutral actual).pain = r.ordinary := congrArg Affect.pain eq
  refine ⟨fun goal => ⟨old goal,(opposition goal).mpr (Or.inr noticed)⟩,
    h.2.2.1,h.2.2.2.1,?_,?_,?_,?_⟩
  · exact h.2.2.2.2.1.trans (congrArg (· + r.joy) base)
  · rw [← base]
    exact h.2.2.2.2.2.1.trans extra
  · intro changed
    exact ((stages.2.2.2.1.mpr (extra.mpr changed)).trans stages.1).trans
      (congrArg (· + r.joy) base)
  · intro no
    exact (stages.2.2.2.2.1 (mt extra.mp no)).trans base

end Rupture

/-- III.38. Hold the ordinary injury fixed. The actual endpoint is
determined by the projects left unopposed. Former love can engage
several ends through a single act. -/
theorem frustratedLove (r : Rupture X Y F) (motive : r.g.FromLove) (fixed : r.g.scene.noReplacement)
    (pain : r.hurt) (seen : r.notices r.early) (noticed : r.notices r.late)
    (old : r.origin) (loss : r.depletion) :
    r.outcome r.injury ∧ ∀ actual, r.outcome actual →
    let c := r.g.scene
    (∀ goal, r.pursued goal ∧ r.opposed goal) ∧ r.difference ∧
    (c.stages actual r.names).hate c.object true ∧
    (¬ ∃ b, (c.stages actual r.names).love c.object b) ∧
    r.ordinary < r.hatred actual ∧ r.hatred actual = r.ordinary + r.joy ∧
    ∀ earlier, c.a.body (c.option true) < c.a.body earlier →
      r.hatred actual < (c.transition earlier actual).pain ∧
      ∀ {M : Type} (efforts : Recruitment c M) {p : I.Production c.a.frame},
        Embodiment efforts.life efforts.order p → ∀ {n m},
        Capacity (efforts.engaged true (c.option true)) n →
        Capacity (efforts.engaged true earlier) m →
        (c.attitude earlier).love c.object () ∧
          (n < m ↔ efforts.fresh true (c.option true) earlier) := by
  refine ⟨(r.realized motive fixed pain seen).mpr (Or.inl noticed),?_⟩
  intro actual atEnd c
  obtain ⟨goals,hate,gone,total,more,full,_⟩ := r.attribution motive fixed pain seen noticed atEnd
  have lost := r.detectable old loss (fun goal => (goals goal).2)
  refine ⟨goals,lost,hate,gone,more.mpr lost,full lost,?_⟩
  have current : (c.attitude actual).hate c.object () := ⟨hate.1,pain.2⟩
  have h := endpointLoss c r.love r.g.means r.route.1 r.route.2 actual current r.names
    ⟨pain.2,by simp⟩
  rw [full lost,← total]
  exact h.2.2.2.2.2.2.2

theorem deeperHatred {X' Y' F' : Type} (r : Rupture X Y F) (s : Rupture X' Y' F')
    (first : r.g.FromLove) (second : s.g.FromLove)
    (held : r.g.scene.noReplacement) (kept : s.g.scene.noReplacement)
    (pain : r.hurt) (hurt : s.hurt) (saw : r.notices r.early) (sees : r.notices r.late)
    (was : s.notices s.early) (now : s.notices s.late)
    (left : r.origin) (right : s.origin) (lo : r.depletion) (hi : s.depletion)
    {x : X} {y : X'} (a : r.outcome x) (b : s.outcome y) (same : r.ordinary = s.ordinary) :
    r.hatred x < s.hatred y ↔ r.joy < s.joy := by
  have h := (frustratedLove r first held pain saw sees left lo).2 x a
  have k := (frustratedLove s second kept hurt was now right hi).2 y b
  rw [h.2.2.2.2.2.1,k.2.2.2.2.2.1,same]
  exact Nat.add_lt_add_iff_left

end Ethica.Proofs.III
