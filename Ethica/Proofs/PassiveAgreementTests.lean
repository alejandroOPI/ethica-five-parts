import Ethica.Proofs.PassiveAgreement
import Ethica.Proofs.AgreeingPower
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.IV.PassiveAgreementTests

open I II III III.ActualEssence III.OriginOfAction III.AwareEffort III.StrengthOfDesireTests
open III.HelpfulImageTests (frame ideas World Scene ground)
open III.SupportForImagesTests (name quiet group other powers partner minimal)
open PassiveAgreement SelfPreservation

abbrev now : World := (true,.recall)
abbrev idle : World := (true,.idle)

/-- Two subjects, 1 and 4, with first ideas 11 and 14. They know
that they are participating. The second reading distinguishes the
successful exercise from idle recall. -/
def report (read : Bool) (w : World) :=
  (w.1,w.2 = Scene.recall ∨ w.2 = Scene.idle,read = true ∧ w.2 = Scene.recall)

def viewer (x : Nat) (read : Bool) (take : x = 1 ∨ x = 4) : Observer ideas (Bool × Prop × Prop) where
  act y := y = ideas.idea x
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  now := now
  actual := by
    rintro _ rfl
    rcases take with rfl|rfl
    · exact rfl
    · exact .inl rfl
  fidelity z := (HelpfulImageTests.dated z _).mp
  subject := x
  a3 := by rintro _ rfl ne; exact (ne (congrArg ideas.idea (ideas.faithful x))).elim
  focus := by
    intro z eq
    change z+10 = x+10 at eq
    omega
  absent := by
    rcases take with rfl|rfl
    · exact ⟨(false,.base),Bool.false_ne_true⟩
    · exact ⟨(false,.base),by simp [frame,HelpfulImageTests.live,HelpfulImageTests.pattern]⟩
  object := (· = x)
  includes := rfl
  view _ := report read

def one (read : Bool) := viewer 1 read (.inl rfl)
def two (read : Bool) := viewer 4 read (.inr rfl)

theorem same : report false now = report false idle := by simp [report]

theorem shared : AgreeingPower.shared scope 11 14 :=
  ⟨group,laws.supply,.inl rfl,.inr rfl,laws.needed,minimal 14 (.inr rfl)⟩

theorem common :
    AgreeingPower.helps scope 11 14 0 now ∧ AgreeingPower.helps scope 11 14 0 idle := by
  have works := (IV.p31 ground.cognition laws.dates laws.attack
    (AgreeingPower.together shared)).2.2.2.2
  exact ⟨(works _ _).mpr ⟨.inl rfl,rfl,.inl rfl⟩,
    (works _ _).mpr ⟨.inl rfl,rfl,.inr (.inl rfl)⟩⟩

theorem link (x : Nat) (part : group x) (k : Bool) :
    route scope send x (other x) k :=
  ⟨⟨by have edge := (partner (partner part).1).2.2; rw [(partner part).2.1] at edge; exact edge,
    .edge (partner part).2.2⟩,fun _ => rfl⟩

theorem actual (x : Nat) (k : Bool) (v : World) :
    value history rule x k v = answer v x k :=
  (((op.law v x (answer v x)).mp rfl).2 k).symm

theorem hidden (x : Nat) (part : group x) {o : Observer ideas (Bool × Prop × Prop)}
    (time : o.now = now) (info : view o = report false) :
    passion o history rule x true := by
  refine ⟨idle,by rw [time,info,same],?_⟩
  intro eq
  have fixed : value history rule x true o.now = value history rule x true idle :=
    congrArg Prod.fst eq
  simp [actual,time,answer,part,now,idle] at fixed

theorem allAnswers :
    ∀ v k, effort scope history rule send 11 v k ↔ effort scope history rule send 14 v k := by
  intro v k
  have a := link 11 (.inl rfl) k
  have b := link 14 (.inr rfl) k
  rw [output ⟨_,a.1,a.2 _⟩,output ⟨_,b.1,b.2 _⟩,readIff ground op,readIff ground op,
    actual,actual]
  simp [answer,group]

abbrev Input := {j // rule.uses j (11,true)}

/-- Align the single input to 14 with the single input to 11. -/
def second (v : World) (_ : Input) :=
  effort scope history rule send 11 v true

theorem parallel (v : World) : supports scope history rule send 11 true v = second v := by
  funext j
  have src : j.val.1 = 14 := j.property.2.1
  have key : j.val.2 = true := j.property.2.2
  simp only [supports,second,src,key]
  exact propext (allAnswers v true).symm

theorem back : channels scope rule send 11 true := by
  intro z l use
  have eq : z = 14 := use.2.1
  subst z
  have p := link 14 (.inr rfl) l
  exact ⟨_,p.1,p.2 _⟩

/-- Both respond affirmatively, both are passive, the powers
coincide on every synchronized trial, and both remain members of
the same organization. Independent comparisons break agreement. -/
theorem paired :
    (one false).subject ≠ (two false).subject ∧
    AgreeingPower.shared scope 11 14 ∧
    passion (one false) history rule 11 true ∧ passion (two false) history rule 14 true ∧
    striving scope history rule send 11 now 14 true True ∧
    striving scope history rule send 14 now 11 true True ∧
    (∀ v, supports scope history rule send 11 true v = second v) ∧
    ¬ agree (view (one false)) (view (two false)) now now
      (supports scope history rule send 11 true) second := by
  have pass := hidden 11 (.inl rfl) (o := one false) rfl rfl
  have yes : value history rule 11 true now := by rw [actual]; exact ⟨.inl rfl,rfl,rfl⟩
  obtain ⟨sent,_,exclusion⟩ := p32 (o := one false) (self := report false)
    ground op laws (show scope.present 11 now 0 from ⟨.inl rfl,rfl,.inl rfl⟩)
    (link 11 (.inl rfl) true) back (fun _ => Iff.rfl) (view (two false)) now second
  have affirm : value history rule 11 true (one false).now = True := eq_true yes
  rw [affirm] at sent
  have right : striving scope history rule send 14 now 11 true True :=
    ⟨14,rfl,(link 14 (.inr rfl) true).1,rfl,_,rfl,eq_true ⟨.inr rfl,rfl,rfl⟩⟩
  exact ⟨by change (1 : Nat) ≠ 4; decide,shared,pass,hidden 14 (.inr rfl) rfl rfl,
    sent,right,parallel,(exclusion pass).1⟩

/-- Add a single distinction to each view without changing either
exercise. Independent agreement now succeeds, and both subjects
are active in this respect. -/
theorem active :
    action (one true) history rule 11 true ∧ action (two true) history rule 14 true ∧
    agree (view (one true)) (view (two true)) now now
      (supports scope history rule send 11 true) second := by
  have known (v : World) (eq : report true now = report true v) : now = v := by
    have eq1 : true = v.1 := congrArg Prod.fst eq
    have eq2 : (true = true ∧ now.2 = Scene.recall) = (true = true ∧ v.2 = Scene.recall) :=
      congrArg (fun x => x.2.2) eq
    exact Prod.ext eq1 (Eq.mp eq2 ⟨rfl,rfl⟩).2.symm
  refine ⟨fun v same => congrArg _ (known v same),fun v same => congrArg _ (known v same),?_⟩
  exact PassiveAgreement.criterion.mpr ⟨parallel now,fun v same => congrArg _ (known v same),
    fun v same => congrArg _ (known v same)⟩

def muted (x : Nat) (k : Bool) (a : Prop) :=
  if x = 14 ∧ k then none else send x k a

theorem registered : Laws scope name quiet muted 11 group :=
  { laws with
    register := by
      intro y edge
      obtain ⟨k,visible⟩ := laws.register y edge
      exact ⟨k,fun v => by simpa [muted] using visible v⟩ }

/-- Silence on exactly the hidden key makes all the recorded
profiles empty. The mechanism and affirmative answer at 11 survive. -/
theorem silence :
    passion (one false) history rule 11 true ∧
    striving scope history rule muted 11 now 14 true True ∧
    ¬ channels scope rule muted 11 true ∧
    agree (view (one false)) (view (two false)) now now
      (supports scope history rule muted 11 true) (fun _ _ => False) := by
  refine ⟨paired.2.2.1,?_,?_,?_⟩
  · obtain ⟨_,rfl,path,_,act⟩ := paired.2.2.2.2.1
    exact ⟨11,rfl,path,rfl,act⟩
  · intro all
    obtain ⟨_,_,hit⟩ := all 14 true ⟨.inl rfl,rfl,rfl⟩
    simp [muted] at hit
  intro v _ _ _
  funext j
  have src : j.val.1 = 14 := j.property.2.1
  have key : j.val.2 = true := j.property.2.2
  apply eq_false
  simp only [supports,src,key]
  rintro ⟨_,_,rfl,_,sent,_⟩
  simp [muted] at sent

/-- Restrict the scholium's comparison to three colour attributions.
The common lack of red gives no positive common attribution there. -/
theorem colours :
    (¬ (0 : Nat) = 2 ∧ ¬ (1 : Nat) = 2) ∧
    ¬ ∃ k : Fin 3, k = 0 ∧ k = 1 := by
  refine ⟨by decide,(absence (a := fun k : Fin 3 => k = 0)
    (b := fun k => k = 1) ?_).1⟩
  intro k same hit
  exact (by decide : (0 : Fin 3) ≠ 1) (hit.symm.trans (same.mp hit))

end Ethica.Proofs.IV.PassiveAgreementTests
