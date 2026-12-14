import Ethica.Proofs.Constancy
import Ethica.Proofs.Jealousy
import Ethica.Proofs.Esteem

namespace Ethica.Proofs.III

open PartIII Affect

variable {X Y F Z : Type} [DecidableEq Y]

/-- The gift still receives a loving return. The second forecast
describes the same service when the bond was enjoyed alone. The
rival's pleasure is distinct from the return on either forecast. -/
structure Bond (X Y F : Type) where
  gift : Gift X Y F
  alone : Rehearsal
  favor : Rehearsal
  rival : Opinion Y
  /-- In the rival's rehearsal, the beloved responds to the rival.
  We picture the rival's own reaction to that response. -/
  echo : rival.image.observed = favor.response

namespace Bond

variable (a : Bond X Y F)

def matched := a.gift.image.start = a.favor.start ∧ a.gift.image.finish ≤ a.favor.finish

omit [DecidableEq Y] in
theorem rivalJoy (equal : a.matched) : seeks a.rival.image.observed := by
  have rise : a.gift.image.start < a.gift.image.finish :=
    (a.gift.image.depicted.direction _).1.mp a.gift.pleasure
  rw [equal.1] at rise
  have more := (a.favor.depicted.direction a.favor.shown).1.mpr
    (Nat.lt_of_lt_of_le rise equal.2)
  rw [a.echo]
  exact (imitationDisplay _ a.favor.alike a.favor.accurate a.favor.openMarks).1.mpr more

def valued := a.gift.image.observed.joy < a.alone.observed.joy

def original : Backing Bool :=
  fun key b => key = false ∧ b = true ∧ a.gift.aims

def reinforced := Backing.add a.original true
  (a.rival.moves a.gift.recipient a.gift.means)

/-- The obstruction in the demonstration is a further supposition.
Here a match removes the *exclusive* forecast, leaving the shared
return intact. If no effort is under way, nothing is frustrated. -/
noncomputable def hurt : Affect := by
  classical
  exact negative (if a.gift.means.tries true ∧ a.matched then
    a.alone.response.joy - a.gift.esteem.joy else 0)

theorem pursuit (love : a.gift.FromLove) (equal : a.matched)
    (named : ¬ a.rival.reason.lost a.gift.recipient) :
    Backing.survives a.original true (fun _ => False) ∧
    a.gift.means.tries true ∧ Backing.firmer a.original a.reinforced true := by
  obtain ⟨aim,yes,glad,_⟩ := forecastReturn a.gift love
  have returns := a.gift.ownership yes
  simp only [Gift.esteem,attributed,returns,ite_true] at glad
  have back : a.gift.means.analyzed := by
    apply II.narrowAnalysis a.gift.analyzed
    rintro u ⟨b,h⟩
    exact h.2
  have tried : a.gift.means.tries true := by
    obtain ⟨effort,u,begun,_⟩ := id aim
    exact ⟨effort,u,begun⟩
  have seen : a.rival.pictured a.gift.recipient true := by
    refine ⟨a.rivalJoy equal,?_⟩
    exact Classical.byContradiction fun none => named fun t here names =>
      (none ⟨t,here,names⟩).elim
  have adds := (renewedBacking _ _ _ seen a.original true).2.2 a.gift.means back
    (fun _ => a.gift.gains glad)
  exact ⟨⟨false,⟨rfl,rfl,aim⟩,id⟩,tried,
    adds.mpr ⟨named,(a.gift.means.routeIff back _).mpr tried.2,fun h => Bool.false_ne_true h.1.symm⟩⟩

theorem obstruction (love : a.gift.FromLove) (stable : a.gift.image.comparable a.alone) :
    0 < a.hurt.pain ↔ a.matched ∧ a.valued := by
  classical
  obtain ⟨aim,_,_,order⟩ := forecastReturn a.gift love
  have tried : a.gift.means.tries true := by
    obtain ⟨effort,u,begun,_⟩ := id aim
    exact ⟨effort,u,begun⟩
  have comparison := order _ stable
  simp only [attributed,ite_true] at comparison
  by_cases equal : a.matched
  · simp only [hurt,negative,tried,equal,and_self,ite_true,true_and,valued,comparison]
    omega
  · simp [hurt,negative,equal]

/-- The rival is a third party, distinct from both participants. -/
noncomputable def story (suspects : Option Y → Prop) (project : Prop) :=
  triangle (some a.gift.recipient) none a.gift.image.observed.joy a.hurt suspects project

def enviesRival (v : Outlook Z) (suspects : Option Y → Prop) (project : Prop) :=
  (a.story suspects project).hate 2 none ∧
    0 < (v.reaction a.rival.image.depicted a.rival.image.shown).pain

/-- Identify the recalled loss in the second encounter with the
painful transition on seeing the rival. No prior hatred is required. -/
theorem resentment (v : Outlook Z) (external : v.c.object ≠ v.c.viewer.body)
    (replay : v.c.transition v.c.a.neutral (v.c.option true) = a.hurt)
    (pain : 0 < a.hurt.pain) : v.prior false := by
  apply (v.c.attitudeIff _ external).2.mpr
  apply (v.c.transitionIff _ _).2.mp
  rw [replay]
  exact pain

end Bond

/-- III.35, including the tie. A stronger impetus toward the bond
does not entail obstruction. We separately test blame, associative
attribution and perception of the rival's pleasure. -/
theorem bondRivalry (a : Bond X Y F) (love : a.gift.FromLove) (equal : a.matched)
    (named : ¬ a.rival.reason.lost a.gift.recipient)
    (stable : a.gift.image.comparable a.alone)
    (v : Outlook Z) (external : v.c.object ≠ v.c.viewer.body)
    (restores : v.c.restores) (suspects : Option Y → Prop) (project : Prop)
    (replay : project → v.c.transition v.c.a.neutral (v.c.option true) = a.hurt) :
    a.gift.mine.love a.gift.now a.gift.recipient ∧
    Backing.survives a.original true (fun _ => False) ∧
    a.gift.means.tries true ∧ Backing.firmer a.original a.reinforced true ∧
    ((a.story suspects project).hate 1 (some a.gift.recipient) ∧
        a.enviesRival v suspects project ↔
      a.valued ∧ soleSource suspects (some a.gift.recipient) ∧ project ∧
        v.distinguishes a.rival.image.depicted a.rival.image.shown) := by
  obtain ⟨start,tried,added⟩ := a.pursuit love equal named
  have loss := a.obstruction love stable
  have reactions := attitudes (some a.gift.recipient) none a.gift.image.observed.joy
    a.hurt suspects project
  have joy := Nat.lt_of_le_of_lt (Nat.zero_le _) (a.rivalJoy equal)
  let d := a.rival.image
  have responds (blame : project) (pain : 0 < a.hurt.pain) :
      0 < (v.reaction d.depicted d.shown).pain ↔ v.distinguishes d.depicted d.shown := by
    have hate := a.resentment v external (replay blame) pain
    have sees := v.opposition d.depicted d.shown hate restores
    have rise := (d.depicted.direction d.shown).1.mp (a.rivalJoy equal)
    constructor
    · intro sad
      have reverse := (outlookHate v hate restores d.depicted).2.1
        (d.depicted.number (fun _ => False)) (d.depicted.number d.shown)
      exact ⟨fun _ => reverse.mp (Nat.lt_of_sub_pos sad),
        fun down => (Nat.lt_asymm rise down).elim⟩
    · exact fun notice => (sees.mpr notice).1.mpr joy
  refine ⟨love.loves,start,tried,added,?_⟩
  constructor
  · rintro ⟨hate,rival,pain⟩
    obtain ⟨source,hurt⟩ := reactions.1.mp hate
    exact ⟨(loss.mp hurt).2,source,(reactions.2.mp rival).1,(responds (reactions.2.mp rival).1 hurt).mp pain⟩
  · rintro ⟨worth,source,blame,noticed⟩
    have hurt := loss.mpr ⟨equal,worth⟩
    exact ⟨reactions.1.mpr ⟨source,hurt⟩,reactions.2.mpr ⟨blame,hurt⟩,
      (responds blame hurt).mpr noticed⟩

end Ethica.Proofs.III
