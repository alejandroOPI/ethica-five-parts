import Ethica.Proofs.ConsciousValue
import Ethica.Proofs.PassionStrength

namespace Ethica.Proofs.IV

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.PowerVariation III.HelpfulImage III.ActualEssence
open PassionStrength ConsciousValue

variable {X A W O J : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  (c : Circuit d r panel) (m : c.Means) {base low high n k l : Nat} {u x y : X}
  (test : X → J → (X → Prop) → Prop)

namespace StrongerDesire

/-- A challenge to operation u can be met in several ways.
Each specifies the affirmative exercises needed in addition to
the request for u. The same test is used with either sign. -/
def ready (n : Nat) (u : X) (j : J) :=
  ∃ req, test u j req ∧ ∀ e, req e → available c (d.date n) e

def reaches (base n : Nat) (up : Bool) (u : X) (j : J) :=
  c.wants m base n up u ∧ ready c test n u j

/-- Each route lacks an exercise in the current bodily repertoire.
The failed input can vary from one route to another. -/
def fails (d : Trials o Nat) (r : CausalAccount f) (panel : X → Prop)
    (n : Nat) (u : X) (j : J) :=
  ∀ req, test u j req → ∃ e, req e ∧ ¬ body d r panel n e

theorem missing (now : c.Trial n) (j : J) :
    ¬ ready c test n u j ↔ fails test d r panel n u j := by
  unfold ready
  rw [affirmative c now rfl]
  constructor
  · intro no req law
    exact Classical.byContradiction fun none => no ⟨req,law,fun e used =>
      Classical.byContradiction fun off => none ⟨e,used,off⟩⟩
  rintro off ⟨req,law,all⟩
  obtain ⟨e,need,no⟩ := off req law
  exact no (all _ need)

/-- A challenge made newly possible by joy, as distinct from
one which sadness alone makes impossible. If the person's own
contributions are stable, every working route uses an exercise
to which another body contributes (II.16, III.11, IV.5). -/
theorem assistance (start : c.Trial base) (up : c.Trial high)
    (fixed : mine d r panel high = mine d r panel base)
    {j : J} (off : fails test d r panel base u j) :
    ∀ req, test u j req → (∀ e, req e → available c (d.date high) e) →
      ∃ e, req e ∧ force c base high true e ∧ PassionStrength.joint d r high base e := by
  intro req law works
  obtain ⟨e,key,missing⟩ := off req law
  have yes := works _ key
  rw [affirmative c up rfl] at yes
  exact ⟨e,key,(congrFun (readings c start up true) e).mpr ⟨yes,missing⟩,
    externalLoss c up start fixed yes missing⟩

/-- Every wanted means expresses an actual response on a
returning route, even a request made in the negative. -/
theorem strivingFor {b : Bool} (wish : c.wants m base n b u) :
    ∃ e, panel e ∧ m.move (c.wire e) = u ∧
      striving c.q c.t c.m c.out (i.idea o.subject) (d.date n)
        (c.partner e) (c.wire e) (b = true) := by
  obtain ⟨e,test,eq,call,_⟩ := wish
  exact ⟨e,test,eq,(call.2 _ rfl).2⟩

/-- The repair request can involve other contributors. Detect a
change in an input to this very answer, independently of whether
it is itself an affirmative exercise available for a challenge. -/
theorem repairInput (ask : c.calls base low false y) :
    ∃ z j, c.m.uses (z,j) (i.idea o.subject,c.wire y) ∧
      OriginOfAction.value c.t c.m z j (d.date base) ≠
      OriginOfAction.value c.t c.m z j (d.date low) := by
  obtain ⟨_,_,rfl,_,_,before⟩ := ask.1 _ rfl
  obtain ⟨_,_,rfl,_,_,after⟩ := ask.2 _ rfl
  have left := (OriginOfAction.readIff c.ground c.op _ _ _ _).mp before
  have right := (OriginOfAction.readIff c.ground c.op _ _ _ _).mp after
  have determined := (NecessityOfReason.necessaryIff c.ground c.op
    (OriginOfAction.expressed c.op (i.idea o.subject) (c.wire y)) (d.date base) _).mpr left
  apply Classical.byContradiction
  intro none
  have same : NecessityOfReason.inputs c.t c.m (i.idea o.subject) (c.wire y)
      (d.date base) (d.date low) := by
    intro z j uses v
    have eq : OriginOfAction.value c.t c.m z j (d.date base) =
        OriginOfAction.value c.t c.m z j (d.date low) :=
      Classical.byContradiction fun diff => none ⟨z,j,uses,diff⟩
    rw [OriginOfAction.readIff c.ground c.op,OriginOfAction.readIff c.ground c.op,eq]
  have impossible := (right.symm.trans (determined _ same)).mpr rfl
  contradiction

/-- If the answers are counted indiscriminately, both trials
have access to exactly the same exercises, including requests. -/
theorem indiscriminate (up : c.Trial high) (down : c.Trial low) (j : J) :
    (∃ req, test u j req ∧ ∀ e, req e → engaged c (d.date high) e) ↔
    (∃ req, test u j req ∧ ∀ e, req e → engaged c (d.date low) e) := by
  rw [whole c up rfl,whole c down rfl]

end StrongerDesire

open StrongerDesire

/-- IV.18. The same means is wanted for maintaining a gain and
repairing a loss from a common condition. Compare how many fixed
challenges it can meet with the additional help of the exercises
now available. Equal spans of change are not required. -/
theorem p18 (start : c.Trial base) (up : c.Trial high) (down : c.Trial low)
    (gain : new (body d r panel base) (body d r panel high) x)
    (loss : new (body d r panel low) (body d r panel base) y)
    (keep : c.useful m x) (restore : c.useful m y)
    (left : m.move (c.wire x) = u) (right : m.move (c.wire y) = u)
    (rise : Circuit.extendsPower d r panel true base high)
    (fall : Circuit.extendsPower d r panel false base low)
    (initial : Capacity (body d r panel base) k)
    (reduced : Capacity (body d r panel low) l)
    (small : Capacity (ready c test low u) n) :
    moreWays (mind d r panel base) (mind d r panel high) ∧
    moreWays (mind d r panel low) (mind d r panel base) ∧
    c.wants m base high true u ∧ c.wants m base low false u ∧
    (∀ j, reaches c m test base low false u j → reaches c m test base high true u j) ∧
    (moreWays (reaches c m test base low false u) (reaches c m test base high true u) ↔
      ∃ j, ready c test high u j ∧ fails test d r panel low u j) := by
  have joy : moreWays (body d r panel base) (body d r panel high) :=
    ⟨k+1,adjoinMovement initial.1 rise gain.1 gain.2,fun fit => Nat.not_succ_le_self _ (initial.2 _ fit)⟩
  have pain : moreWays (body d r panel low) (body d r panel base) :=
    ⟨l+1,adjoinMovement reduced.1 fall loss.1 loss.2,fun fit => Nat.not_succ_le_self _ (reduced.2 _ fit)⟩
  have yes : c.wants m base high true u := (c.wantsIff m start up u).mpr ⟨x,gain,keep,left⟩
  have no : c.wants m base low false u := (c.wantsIff m start down u).mpr ⟨y,loss,restore,right⟩
  have includeAll (j) (answer : reaches c m test base low false u j) :
      reaches c m test base high true u j := by
    obtain ⟨_,req,law,works⟩ := answer
    rw [affirmative c down rfl] at works
    refine ⟨yes,req,law,?_⟩
    rw [affirmative c up rfl]
    exact fun e key => rise e (fall e (works e key))
  refine ⟨?_,?_,yes,no,includeAll,?_⟩
  · simpa only [mind,body,moreWays,thresholds c.ground c.need start.power,
      thresholds c.ground c.need up.power] using joy
  · simpa only [mind,body,moreWays,thresholds c.ground c.need down.power,
      thresholds c.ground c.need start.power] using pain
  have eq : ready c test low u = reaches c m test base low false u :=
    funext fun _ => propext (and_iff_right no).symm
  rw [eq] at small
  constructor
  · intro bigger
    obtain ⟨j,full,empty⟩ := SupportForImages.witness bigger
    exact ⟨j,full.2,(missing c test down j).mp (fun works => empty ⟨no,works⟩)⟩
  rintro ⟨j,on,off⟩
  exact ⟨n+1,adjoinMovement small.1 includeAll (z := j) ⟨yes,on⟩
    (fun earlier => (missing c test down j).mpr off earlier.2),
    fun fit => Nat.not_succ_le_self _ (small.2 _ fit)⟩

end Ethica.Proofs.IV
