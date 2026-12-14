import Ethica.Proofs.TruthAlone
import Ethica.Proofs.ConstitutiveAnswerTests
import Ethica.Proofs.ImageTests

namespace Ethica.Proofs.IV.TruthAloneTests

open I II III.ExternalDestruction DurationKnowledgeTests ConstitutiveAnswerTests
open EncounterJudgment FullAccount Referral TruthAlone

/-- The second reading of the II.34 ledger is 6 at exhaustion,
otherwise 7. Here 6 and its idea 21 have their own dated support
at exhaustion, with their immediate suppliers 5 and 20.
The first reading 3 and its idea 12 follow the ordinary clock. -/
def marker (x : Nat) := x = 5 ∨ x = 6 ∨ x = 20 ∨ x = 21

def supply (x : Nat) := if x = 4 ∨ x = 6 ∨ x = 19 ∨ x = 21 then x-1 else x+1

open Classical in
def dates : Scope frame Nat where
  present x v n := x = 0 ∨ v.1 = true ∧ n ≤ v.2 ∧ (marker x → v.2 = 0)
  direct _ _ := False
  via y x := x ≠ 0 ∧ y = supply x

private theorem same {x : Nat} (pos : x ≠ 0) (v n) :
    dates.present (supply x) v n ↔ dates.present x v n := by
  have eq : marker (supply x) ↔ marker x := by
    unfold marker supply
    split <;> omega
  have ne : supply x ≠ 0 := by unfold supply; split <;> omega
  simp [dates,ne,pos,eq]

theorem dated : DatedLaws dates := by
  refine ⟨fun _ _ _ _ bad => bad.elim,?_⟩
  rintro _ _ ⟨pos,rfl⟩ v n
  exact (same pos v n).mp

theorem supplied (v n) : LiveAt dates v n := by
  intro x finite on
  have pos : x ≠ 0 := fun eq => finite (eq.symm ▸ Witness.sub)
  refine .inr ⟨supply x,⟨?_,?_,⟨pos,rfl⟩,.inr ⟨pos,?_⟩⟩,(same pos v n).mpr on⟩
  · unfold supply; split <;> omega
  · intro sub
    have zero := Witness.only sub
    unfold supply at zero
    split at zero <;> omega
  unfold supply; split <;> omega

abbrev start : World := (true,0)
def stage (_ : Nat) (_ : World) := 0
abbrev claim (v) := dates.present 12 v 1

private theorem finite {z : Nat} (ne : z ≠ 0) : ModeWithGap dates z :=
  ⟨fun sub => ne (Witness.only sub),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left ne).1⟩

private theorem first {z : Nat} (_check : z = 12 ∨ z = 15) : dates.present z start 0 :=
  .inr ⟨rfl,Nat.zero_le _,fun _ => rfl⟩

private theorem extend {z : Nat} (test : z = 12 ∨ z = 15) (v y)
    (link : Link dates y z) (_ : dates.present y v 0) : renews dates stage z y v 0 := by
  have eq : y = supply z := link.2.2.1.2
  have off : ¬ marker y := by
    unfold supply at eq
    unfold marker
    split at eq <;> omega
  exact fun _ n _ _ _ _ _ => ⟨(true,n+1),rfl,rfl,
    .inr ⟨rfl,Nat.zero_le _,fun h => (off h).elim⟩,
    .inr ⟨rfl,Nat.le_refl _,fun h => (off h).elim⟩⟩

theorem correction :
    book.mistaken (alone false) (· = 12) false claim start ∧
    book.excluded (together false true) claim start := by
  refine ⟨⟨⟨rfl,?_⟩,fun hit => (by decide : ¬ 1 ≤ 0)
    (hit.resolve_left (by decide)).2.1⟩,?_⟩
  · rintro ⟨stock,use,no⟩
    refine no (true,1) ?_ (.inr ⟨rfl,by decide,fun bad => ?_⟩)
    · intro k mem
      rw [use k mem]
      rfl
    exact False.elim ((by unfold marker; decide : ¬ marker 12) bad)
  refine ⟨(· = true),fun _ yes => .inr yes,?_⟩
  intro v agree hit
  have eq : 6 = (if v.2 = 0 then 6 else 7) := agree true rfl
  have pos := (hit.resolve_left (by decide)).2.1
  split at eq <;> omega

theorem finer :
    ∃ v stock k, stage 12 start = stage 12 v ∧ dates.present 12 v 0 ∧ claim v ∧
      qualities ideas dates 0 (truth ideas) start = qualities ideas dates 0 (truth ideas) v ∧
      together false true stock ∧ ¬ alone false stock ∧ stock k ∧
      book.about start k ≠ book.about v k :=
  measurement book _ _ ground (coded _ _ _ fit.analysis (fun _ => rfl)) dated supplied
    (z := 12) (later := 1) rfl (finite (by decide)) (first (.inl rfl)) (by decide)
    (extend (.inl rfl)) correction.1 correction.2

/-- The argument applies both to the actual image and to a
different mode in its causal content. The latter is not an
entry in the book. Both disappear in the actual history. -/
theorem predecessor :
    Agreement ideas 12 3 ∧ book.missing (alone false) claim start ∧
    Exhibits ideas 12 15 ∧ (∀ k, book.idea start k ≠ 15) ∧
    Loss dates 12 start 0 1 ∧ Loss dates 15 start 0 1 ∧
    ¬ removes ideas dates stage 12 start 0 1 (truth ideas) ∧
    ¬ removes ideas dates stage 15 start 0 1 (truth ideas) := by
  obtain ⟨eq,_,miss,all⟩ := IV.p1 book _ ground fit dated supplied stage
    (Nat.zero_le 1) correction.1 ⟨(· = false),fun _ mem => mem,rfl⟩
    rfl (finite (z := 12) (by decide)).1
  have pos : Positive ideas 12 3 := ⟨rfl,(finite (by decide)).1,.inl rfl⟩
  have extra : Positive ideas 15 3 := ⟨rfl,(finite (by decide)).1,
    .inr (.edge (.inr ⟨by decide,.inl rfl⟩))⟩
  obtain ⟨showing,_,_,protect⟩ := all 15 extra
  refine ⟨eq,miss,showing,?_,⟨first (.inl rfl),correction.1.2⟩,
    ⟨first (.inr rfl),?_⟩,
    (all 12 pos).2.2.2 (finite (by decide)) (first (.inl rfl)) (extend (.inl rfl)),
    protect (finite (by decide)) (first (.inr rfl)) (extend (.inr rfl))⟩
  · intro k; cases k <;> decide
  exact fun hit => (by decide : ¬ 1 ≤ 0) (hit.resolve_left (by decide)).2.1

/-- The correcting entry, a true idea, excludes all later
suppliers by its particular presence. Being able to tell
which object it concerns is already enough. -/
theorem specific :
    book.idea start true = 21 ∧ truth ideas 21 ∧ dates.present 21 start 0 ∧
    cuts dates stage 12 start 0 1 21 ∧
    removes ideas dates stage 12 start 0 1 ideas.object ∧
    ¬ removes ideas dates stage 12 start 0 1 (truth ideas) := by
  have actual : dates.present 21 start 0 := .inr ⟨rfl,Nat.zero_le _,fun _ => rfl⟩
  obtain ⟨_,_,yes⟩ := II.p32 ground ideas fit.analysis
  have cut : cuts dates stage 12 start 0 1 21 := by
    apply (cutsIff ground dated (fun v => supplied v 1) (finite (by decide))).mpr
    intro v _ _ read hit
    have done := (read.resolve_left (by decide)).2.2 (.inr (.inr (.inr rfl)))
    have pos := (hit.resolve_left (by decide)).2.1
    omega
  refine ⟨rfl,(yes 21).2.1,actual,cut,
    ⟨(· 6),⟨21,actual,rfl,(finite (by decide)).1,rfl⟩,?_⟩,predecessor.2.2.2.2.2.2.1⟩
  rintro v sameName here ⟨y,on,thought,_,obj⟩
  change (if y % 3 = 0 then 0 else 1) = 0 at thought
  change y / 3 - 1 = 6 at obj
  have eq : y = 21 := by split at thought <;> omega
  exact cut v sameName here (eq ▸ on)

/-- Fix the whole remaining duration as part of the nature of 12.
Every comparison then ends too soon. Even the test which asks no
question suffices, and renewal fails at its first step. -/
def frozen (_ : Nat) (v : World) := v.2

theorem fixedEnd :
    removes ideas dates frozen 12 start 0 1 (truth ideas) ∧
    Link dates 13 12 ∧ dates.present 13 start 0 ∧
    ¬ renews dates frozen 12 13 start 0 := by
  have here : dates.present 13 start 0 := .inr ⟨rfl,Nat.zero_le _,fun _ => rfl⟩
  refine ⟨⟨fun _ => True,trivial,?_⟩,⟨by decide,(finite (by decide)).1,
    ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,here,?_⟩
  · intro v eq _ _ y link on
    have late := dated.transmits _ _ link.2.2.1 v 1 on
    have le := (late.resolve_left (by decide)).2.1
    change 0 = v.2 at eq
    omega
  intro step
  obtain ⟨v,eq,_,_,late⟩ := step start 0 (Nat.zero_le _) rfl rfl here here
  have le := (late.resolve_left (by decide)).2.1
  change 0 = v.2 at eq
  omega

end Ethica.Proofs.IV.TruthAloneTests

namespace Ethica.Proofs.IV.TruthAloneTests

open II ImageTrials ImageTests DispositionTests Imagery TruthAlone

/-- At date 1 the message predicts the absence of 4 at date 2.
The alternatives agree through receipt of the message. -/
def index (returns : Bool) (n : Nat) := if n = 2 ∧ returns then 0 else n

def run (returns : Bool) : Trials observer Nat where
  date n := d.date (index returns n)
  actual n := d.actual (index returns n)
  fidelity n := d.fidelity (index returns n)
  event n := d.event (index returns n)

private theorem recorded (b : Bool) : (run b).Registered account 3 :=
  ⟨fun n => laws (index b n),
    ⟨0,6,(eventIff 0 6).mpr rfl,d.represented ground reg 0 6 ((eventIff 0 6).mpr rfl)⟩,
    fun no => (no rfl).elim⟩

def news (z x : Nat) := z = 9 ∧ x = 4
def force (s z : Nat) := if z = 9 then s else 1
def accurate (b : Bool) := ¬ frame.holds ((run b).date 2) 4
def persists (b : Bool) (s : Nat) :=
  presents (run b) 3 stripe (overcomes news (force s)) 0 6 1 4

/-- Truth and falsity here belong to a prediction made on the
strength of a received sign. The idea of the sign is perceived in
both cases. Only varying the force changes the outcome. -/
theorem forecast (b : Bool) (s : Nat) :
    ((run b).during 1).sees (ideas.idea 9) ∧
    (accurate b ↔ b = false) ∧ (¬ persists b s ↔ 1 < s) := by
  have arrived : (run b).event 1 3 9 := (eventIff 1 9).mpr rfl
  have seen := (run b).represented ground (recorded b) 1 9 arrived
  have result := report (run b) ground (recorded b) (now := 0) (later := 1)
    (marks := stripe) (x := 4) (e := 6) (hit 4 (.inl rfl)) (by decide)
    ⟨(),.inl rfl⟩ (fun _ _ => ⟨9,arrived,.inr rfl⟩) news (force s)
  refine ⟨seen,?_,result.trans ?_⟩
  · cases b
    · exact iff_of_true (gone 2 (by decide) 4 (.inl rfl)) rfl
    · have initially : frame.holds (d.date 0) 4 :=
        (II.BodilyDispositions.actual _ _ _ (hit 4 (.inl rfl))).2.1
      exact iff_of_false (fun bad => bad initially) (by decide)
  refine ⟨?_,fun stronger => ⟨9,arrived,seen,⟨rfl,rfl⟩,stronger⟩⟩
  rintro ⟨y,_,_,⟨rfl,_⟩,stronger⟩
  exact stronger

end Ethica.Proofs.IV.TruthAloneTests
