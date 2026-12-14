import Ethica.Proofs.EncounterOrigins
import Ethica.Proofs.ProximateInputsTests
import Ethica.Proofs.CommonFeaturesTests

namespace Ethica.Proofs.III.EncounterOriginsTests

open I II PartII II.BodilyDispositions II.ExternalPresence II.IdeaEvents
open II.Profiles hiding Settled clear
open OriginOfAction hiding account
open CompositeStrivingTests EncounterOrigins
open II.OtherObjectTests (occurs)
open II.ResponseProfileTests (output required faithful)
open II.CommonFeaturesTests (part orSeparates)

def trial : Trials observer Nat where
  date _ := start
  actual _ _ _ := .inr rfl
  fidelity _ _ _ := .inr rfl
  event _ := occurs true

private theorem reg : trial.Registered account 2 where
  laws _ := registered
  felt := ⟨0,3,.inl ⟨.inl rfl,rfl⟩,
    II.p12 _ ground registered 2 rfl 3 (.inl ⟨.inl rfl,rfl⟩)⟩
  vary no := (no rfl).elim

def req (e z : Nat) := frame.cause z e ∧ z ≠ e

private theorem pair (k b : Bool) : req (output k b) 2 ∧ req (output k b) 4 :=
  ⟨⟨.inl (required 2 (.inl rfl) k b).1,(required 2 (.inl rfl) k b).2⟩,
   ⟨.inl (required 4 (.inr rfl) k b).1,(required 4 (.inr rfl) k b).2⟩⟩

private theorem hit : contact trial.event account trial.date 0 2 4 3 :=
  ⟨.inl ⟨.inl rfl,rfl⟩,by decide,req 3,fun _ => Iff.rfl,
    (pair false true).1,(pair false true).2,fun _ _ => rfl⟩

private theorem only (e) (joint : contact trial.event account trial.date 0 2 4 e) : e = 3 :=
  (joint.1.resolve_right (fun h => (by decide : (2 : Nat) ≠ 4) h.1)).2

def gate : Test trial account 2 0 4 where
  gate e := e = 3
  received := by rintro _ rfl _; exact hit.1
  localView := by
    intro v same
    obtain ⟨_,_,body,acts⟩ := (same 3 rfl).mp (registered.active 2 3 rfl hit.1)
    exact (acts _ body).symm
  remove := by
    refine ⟨{start with base := (false,true)},?_,?_,?_⟩
    · exact fun h => h.elim (by decide) Bool.false_ne_true
    · rintro e _ ⟨_,_,body,acts⟩
      exact (Bool.false_ne_true (acts _ body)).elim
    · rintro _ rfl _ law _ missing
      exact (missing ((law 4).mpr (pair false true).2)).elim

def feature (w : State) (_ : Nat) := w.base.1

def imprint : CommonFeatures.Response account 2 4 3 part feature Bool where
  left := 6
  right := 9
  first := .inr (.inl ⟨rfl,rfl⟩)
  second := .inr (.inr ⟨rfl,rfl⟩)
  mix a b := a || b
  mark z := decide (z = 3)
  law := by
    rintro w ⟨_,_,b,_,acts⟩
    have on : w.base.1 = true := acts _ b
    simp [feature,on]

/-- Setting one probes transmission at position 8 of the composite.
The tested setting records bodily presence through the mark of 3. -/
def panel : Panel account 2 4 Bool Bool where
  source := 6
  motion w k := if k then w.route 8 else w.base.1
  output := output
  test w _ := w
  faithful := faithful
  possible := by
    intro w here _ k
    have on : w.base.1 = true := here.resolve_left (by decide)
    exact ⟨req _,fun _ => Iff.rfl,(pair k _).1,(pair k _).2,fun _ _ => on⟩

def experiment : EncounterOrigins.Encounter trial 0 panel false feature Bool Unit where
  date := rfl
  reg := reg
  distinct := by decide
  test := gate
  known := (II.p26 trial ground powers evidence reg (by decide) gate).2.2.mpr ⟨3,hit⟩
  extended := rfl
  part := part
  common := ⟨fun _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  marks := by intro e joint; rw [only e joint]; exact ⟨imprint,orSeparates⟩
  tested e joint := (only e joint).symm
  context _ := ()
  marked := rfl
  change := by
    have acts (w : State) (on : w.base.1 = true) : input account w 6 2 :=
      ⟨req _,fun _ => Iff.rfl,⟨assembly.cause false,by decide⟩,fun _ _ => on⟩
    refine ⟨acts start rfl,fun s => (by decide : (6:Nat) ≠ 0) (onlyRoot s),
      (IdeaParts.strictIff ground.cognition ideas (.edge (assembly.cause false))).mp (strict false),
      true,by decide,⟨false,Bool.false_ne_true⟩,?_⟩
    intro b
    let w := {start with route := fun z => if z = 8 then b else true}
    refine ⟨w,.inr rfl,.inr rfl,rfl,acts w rfl,rfl,?_⟩
    rintro (_|_) ne
    · rfl
    · exact (ne rfl).elim
  gate := by
    rintro v alive _ _ rfl
    exact ⟨fun _ => ⟨req _,fun _ => Iff.rfl,(pair false true).1,
        fun _ _ => alive.resolve_left (by decide)⟩,
      fun _ => registered.active 2 3 rfl hit.1⟩

/-- Only the finite feedback pair changes its answers. In the control,
the route at 8 is disconnected from the transmitted value. -/
def wire (connected : Bool) (w : State) : State :=
  {w with route := fun z => if connected && z == 8 then w.route 8 else w.base.1}

noncomputable def run (b : Bool) : History frame State Act :=
  {history with
    acts w := history.acts (wire b w)
    precedes w := history.precedes (wire b w)}

theorem lawful (b) : Operation powers (run b) rule where
  law w := operation.law (wire b w)
  realizes := operation.realizes
  represent := operation.represent
  separate := operation.separate
  manifest w := operation.manifest (wire b w)

private theorem read (b w z k) :
    value (run b) rule z k w = response (wire b w) z k :=
  (readIff ground (lawful b) _ _ _ _).mp ⟨_,rfl,rfl⟩

def query (k : Bool) : Key := (k,false)

private theorem commonInputs (b) : ∀ z l, rule.uses (z,l) (2,query false) →
    ∃ encode : Bool → Value, ∀ w, value (run b) rule z l w = encode (feature w 2) := by
  rintro z l ⟨_,eq,key⟩
  change z = 21 at eq
  change l = query false at key
  subst z l
  refine ⟨fun bit => (1,bit),fun w => ?_⟩
  rw [read]
  cases b <;> rfl

theorem linked : Reading (run true) rule panel false feature query where
  inputs := commonInputs true
  answers := by
    intro k
    refine ⟨fun pair => output k pair.2,fun w => ?_⟩
    rw [read]
    cases k <;> rfl

theorem joint :
    action observer (run true) rule 2 (query false) ∧
    passion observer (run true) rule 2 (query true) ∧
    (∀ k, EssentialInputs.sensitive rule (21,query k) (2,query k)) ∧
    (∀ w k, value (run true) rule 0 k start = value (run true) rule 0 k w) ∧
    (∃ w, ¬ frame.holds w 2 ∧ value (run true) rule 2 (query false) start ≠
      value (run true) rule 2 (query false) w) ∧
    calendar.present 2 changed 0 ∧
    value (run true) rule 21 (query true) start ≠ value (run true) rule 21 (query true) changed := by
  obtain ⟨act,_,k,ne,_,_,_,_,pass,_⟩ := exercises ground (lawful true) evidence
    assembly.toFormation (fun j => (sub j).toFormation) experiment linked
  cases k
  · exact (ne rfl).elim
  · refine ⟨act,pass,fun k => ProximateInputsTests.effective _,?_,?_,live _ (.inr rfl),?_⟩
    · intro w k
      rw [read,read]
      rfl
    · obtain ⟨w,absent⟩ := observer.absent
      refine ⟨w,absent,?_⟩
      rw [read,read]
      exact fun eq => absent (.inr (congrArg Prod.snd eq).symm)
    · rw [read,read]
      decide

/-- The II.29 failure persists and the II.38 common mark is still
readable. Disconnecting one wire removes every passion at the body. -/
theorem disconnected :
    Profiles.Settled (view observer) (fun w => feature w 2) start ∧
    ¬ Profiles.Settled (view observer) (ideasOf ideas panel) start ∧
    (∀ z l, rule.uses (z,l) (2,query false) →
      ∃ encode : Bool → Value, ∀ w, value (run false) rule z l w = encode (feature w 2)) ∧
    ¬ Reading (run false) rule panel false feature query ∧
    ∀ k, ¬ passion observer (run false) rule 2 k := by
  obtain ⟨common,_,v,k,_,same,_,diff⟩ := EncounterOrigins.contrast ground evidence experiment
  have stable (z l w) (eq : view observer start = view observer w) :
      value (run false) rule z l start = value (run false) rule z l w := by
    rw [read,read]
    change start.base.1 = w.base.1 at eq
    simp only [response,wire,Bool.false_and,Bool.false_eq_true,ite_false,eq]
  refine ⟨common,fun all => diff (congrFun (all v same) k),commonInputs false,?_,?_⟩
  · intro link
    obtain ⟨decode,law⟩ := link.answers k
    apply diff
    change ideas.idea (panel.profile start k) = _
    rw [← law,stable _ _ v same,law]
    rfl
  · intro j pass
    obtain ⟨z,l,_,no⟩ := (origins ground (lawful false) observer 2 j).2.mp pass
    exact no (stable z l)

end Ethica.Proofs.III.EncounterOriginsTests
