import Ethica.Proofs.ProximateInputs
import Ethica.Proofs.CompositeStrivingTests
import Ethica.Proofs.EssentialInputs
import Ethica.Proofs.OwnLaws

namespace Ethica.Proofs.III.ProximateInputsTests

open I II II.IdeaParts PartII CompositeStrivingTests
open OriginOfAction hiding account
open II.IdeaPartTests (parts children)

/-- Keep the same mind and bodily formation. The view now records
the direction transmitted at position 1 as well as bodily presence. -/
def mind : Observer ideas (Bool × Bool) where
  toActivity := observer.toActivity
  subject := observer.subject
  a3 := observer.a3
  focus := observer.focus
  absent := observer.absent
  object := observer.object
  includes := observer.includes
  view z s := (observer.view z s,s.route 1)

def body : BodyEvidence mind powers account 2 Unit where
  event := evidence.event
  domain := evidence.domain
  q := evidence.q
  reg := ⟨evidence.reg.dated,evidence.reg.active,fun _ _ _ _ _ _ _ same =>
    .symm (congrArg Prod.fst same)⟩
  locality := evidence.locality
  readable := evidence.readable
  covered := evidence.covered
  realized := evidence.realized
  extended := evidence.extended
  felt := by
    obtain ⟨e,hit,contrib,z,first,seen⟩ := evidence.felt
    exact ⟨e,hit,contrib,z,first,fun v same => by have eq := congrArg Prod.fst same; exact seen v eq⟩
  vary no := (no rfl).elim
  a5 e mode seen := allowed e mode ⟨seen.1,_,(firstIdea _ observer.a3 observer.focus _).mpr rfl,
    fun _ eq => .inr eq.symm⟩
  add := evidence.add
  channels := evidence.channels
  identify := evidence.identify

abbrev openKey : Key := (false,false)
abbrev hiddenKey : Key := (true,false)
def turned : State := {start with route := fun x => x != 1}

private theorem answer (s : State) (x : Nat) (k : Key) :
    value history rule x k s = response s x k :=
  (readIff ground operation _ _ _ _).mp ⟨response s x,rfl,rfl⟩

theorem different :
    clear mind history rule 21 openKey ∧ ¬ clear mind history rule 21 hiddenKey ∧
    (calendar.present 2 turned 0 ∧ value history rule 2 openKey start ≠
      value history rule 2 openKey turned) ∧
    (calendar.present 2 changed 0 ∧ value history rule 2 hiddenKey start ≠
      value history rule 2 hiddenKey changed) := by
  refine ⟨?_,?_,⟨live _ (.inr rfl),?_⟩,⟨live _ (.inr rfl),?_⟩⟩
  · intro v same
    rw [answer,answer]
    have turn := congrArg Prod.snd same
    exact Prod.ext rfl turn
  · intro known
    have eq := known changed rfl
    rw [answer,answer] at eq
    exact (by decide : true ≠ false) (congrArg Prod.snd eq)
  · rw [answer,answer]
    decide
  · rw [answer,answer]
    decide

/-- Both inputs can independently affect the selected output under
intervention. A redundant entry cannot explain the passive verdict. -/
theorem effective (k : Key) : EssentialInputs.sensitive rule (21,k) (2,k) := by
  obtain ⟨g,root⟩ := I.root ground
  let row := fun (a : Value) (z : Nat) (l : Key) (v : Value) => (z,l) = (21,k) ∧ v = a
  have reads (a : Value) : rule.answer g 2 k (row a) = a := by
    have yes : ∃ v, row a 21 k v := ⟨a,rfl,rfl⟩
    exact (Classical.epsilon_spec yes).2
  refine ⟨g,root,row (1,true),row (1,false),?_,?_⟩
  · intro z l ne
    funext a
    simp only [row,ne,false_and]
  · change rule.answer g 2 k _ ≠ rule.answer g 2 k _
    rw [reads,reads]
    decide

/-- The same constituent at 21 supplies an adequate and an
inadequate answer. Both contribute to actual, varying exercises
of 2. No ranking of these three parts below 2 is possible. -/
theorem simultaneous :
    First mind.toActivity (ideas.idea 2) ∧
    ¬ Nonempty (Assembly account 2 (enlarge parts 21)) ∧
    action mind history rule 2 openKey ∧ passion mind history rule 2 hiddenKey ∧
    (∃ x k, rule.uses (x,k) (2,openKey) ∧ clear mind history rule x k ∧
      value history rule x k start ≠ value history rule x k turned) ∧
    IV.OwnLaws.byNature history rule (view mind) start 2 openKey ∧
    ¬ IV.OwnLaws.byNature history rule (view mind) start 2 hiddenKey := by
  obtain ⟨_,_,⟨b,_⟩,_,_,no⟩ := boundary
  have cover := atBody ideas (enlarge parts 21) rule 2
  obtain ⟨first,_,vary,act,_⟩ := III.p3 ground operation body b layers (cover openKey)
  obtain ⟨_,_,_,_,pass⟩ := III.p3 ground operation body b layers (cover hiddenKey)
  have visible : action mind history rule 2 openKey := by
    apply act.mpr
    intro x k edge _
    have eq : (x,k) = (21,openKey) := Prod.ext edge.2.1 edge.2.2
    cases eq
    exact different.1
  have obscure : passion mind history rule 2 hiddenKey := by
    have path : Path (IdeaOrder frame ideas) (ideas.idea 21) (ideas.idea 2) :=
      .edge (II.p7Edge ground.cognition ideas giver.2.2.2)
    exact pass.mpr ⟨21,hiddenKey,⟨.inl rfl,rfl,rfl⟩,path,path,
      .inr ⟨none,trivial,.inl rfl⟩,different.2.1⟩
  have test (k) := IV.OwnLaws.composite ground operation body b layers (cover k)
    (self := view mind) (fun _ => Iff.rfl)
  obtain ⟨x,k,edge,_,_,clearInput,ne⟩ := (vary visible).2 turned
    (fun eq => different.2.2.1.2 (congrArg Prod.fst eq))
  exact ⟨first,no,visible,obscure,⟨x,k,edge,clearInput,ne⟩,(test openKey).1.mpr (act.mp visible),
    (test hiddenKey).2.mpr (pass.mp obscure)⟩

-- Inputs to effect 3 on the same frame. 2 and 4 contribute directly.
-- The question at 4 depends on 0, which also consults itself. Compare
-- whether 0 contributes directly to this very question at 3.
def wires (both : Bool) (a b : Nat × Unit) :=
  (b.1 = 3 ∧ (a.1 = 2 ∨ a.1 = 4 ∨ (both = true ∧ a.1 = 0))) ∨
  ((b.1 = 4 ∨ b.1 = 0) ∧ a.1 = 0)

theorem causal (both) (a b) (edge : wires both a b) : frame.cause a.1 b.1 := by
  rcases edge with ⟨out,two|four|⟨_,zero⟩⟩|⟨_,zero⟩
  · rw [two,out]
    exact .inl (.inl (.inl (.inr (.inl ⟨.inl rfl,rfl⟩))))
  · rw [four,out]
    exact .inl (.inl (.inl (.inr (.inl ⟨.inr rfl,rfl⟩))))
  · rw [zero]; exact rootCause _
  · rw [zero]; exact rootCause _

def inside := accounts ideas 2 parts (fun _ => True)

theorem external :
    ¬ Path (IdeaOrder frame ideas) (ideas.idea 4) (ideas.idea 2) ∧ ¬ inside 4 := by
  have outside : ¬ Path (IdeaOrder frame ideas) (ideas.idea 4) (ideas.idea 2) := by
    intro path
    have prior : Involves frame 2 4 := by
      simpa only [ideas.faithful] using ideaInvolves ideas path _ (.self _)
    have avoid {a b} (p : Involves frame a b) :
        a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 20 → b ≠ 4 := by
      induction p with
      | self => omega
      | via need _ ih =>
        simp only [frame,added,exchange,PartKnowledgeTests.frame,PartKnowledgeTests.causes,
          IdeaPartTests.world,IdeaPartTests.extra,OtherObjectTests.occurs,OtherObjectTests.candidates] at need
        intro _ _ _ _
        apply ih <;> omega
    exact avoid prior (by decide) (by decide) (by decide) (by decide) rfl
  exact ⟨outside,fun hit => outside (supported ground.cognition ideas assembly _ hit)⟩

theorem two : inside 2 :=
  .inl ⟨21,⟨giver.2.2.2,by intro j; cases j <;> decide⟩,
    .inr (.edge (II.p7Edge ground.cognition ideas partner.2.2.2))⟩

theorem zero : inside 0 :=
  .inl ⟨0,⟨rootCause _,by intro j; cases j <;> decide⟩,.inl rfl⟩

private def chain (n : Nat) : Nat × Unit := (if n = 0 then 4 else 0,())

private theorem steps (both : Bool) (n) : wires both (chain (n+1)) (chain n) := by
  cases n <;> simp [wires,chain]

theorem routeIff (both : Bool) : reaches (wires both) inside 3 () ↔ both = true := by
  constructor
  · intro cover
    obtain ⟨n,hit,member⟩ := cover chain (.inl ⟨rfl,.inr (.inl rfl)⟩) (steps both)
    cases n with
    | zero => exact (external.2 member).elim
    | succ => simpa [wires,chain] using hit
  · rintro rfl c first steps
    have initial : (c 0).1 = 2 ∨ (c 0).1 = 4 ∨ (c 0).1 = 0 := by
      simpa [wires] using first
    rcases initial with eq|eq|eq
    · exact ⟨0,first,eq.symm ▸ two⟩
    · have next : (c 1).1 = 0 := by simpa [wires,eq] using steps 0
      exact ⟨1,.inl ⟨rfl,.inr (.inr ⟨rfl,next⟩)⟩,next.symm ▸ zero⟩
    · exact ⟨0,first,eq.symm ▸ zero⟩

theorem comparison :
    (∃ x k, wires true (x,k) (3,()) ∧
      ¬ Path (IdeaOrder frame ideas) (ideas.idea x) (ideas.idea mind.subject)) ∧
    localizes powers mind (wires true) inside 3 () ∧
    ¬ localizes powers mind (wires false) inside 3 () := by
  refine ⟨⟨4,(),.inl ⟨rfl,.inr (.inl rfl)⟩,external.1⟩,
    (localizesIff ground powers (causal true)).mpr (.inl ((routeIff true).mpr rfl)),?_⟩
  intro all
  rcases (localizesIff ground powers (causal false)).mp all with hit|unique
  · exact Bool.false_ne_true ((routeIff false).mp hit)
  · have eq := unique changed rfl
    exact (by decide : true ≠ false) (congrArg (fun s => s.route 8) eq)

/-- The positive case need not be vacuous. Demand that 2 alone
stay fixed. With either graph the chain 4, 0, 0, ... avoids 2 and
can carry variation. The extra edge in the first graph makes 0
itself a proximate witness. Without it only 4 can be unclear. -/
theorem mixed (both : Bool) :
    ∃ (t : History frame State (Unit → Prop)) (m : Mechanism frame (Unit → Prop) Unit Prop),
      m.uses = wires both ∧ Operation powers t m ∧
      passion mind t m 3 () ∧ m.uses (2,()) (3,()) ∧ clear mind t m 2 () ∧
      ((∃ x, m.uses (x,()) (3,()) ∧ inside x ∧ ¬ clear mind t m x ()) ↔ both = true) := by
  have gap : ¬ reaches (wires both) (· = 2) 3 () := by
    intro cover
    obtain ⟨n,_,mem⟩ := cover chain (.inl ⟨rfl,.inr (.inl rfl)⟩) (steps both)
    cases n <;> simp [chain] at mem
  have ne : mind.now ≠ changed :=
    fun eq => (by decide : true ≠ false) (congrArg (fun s => s.route 8) eq)
  obtain ⟨t,m,edges,law,pass,fixed⟩ := missed ground powers (causal both)
    (show view mind mind.now = view mind changed from rfl) ne gap
  have used : wires both (2,()) (3,()) := .inl ⟨rfl,.inl rfl⟩
  have known : clear mind t m 2 () :=
    fun s _ => (fixed 2 () used rfl _).trans (fixed 2 () used rfl s).symm
  refine ⟨t,m,edges,law,pass,edges.symm ▸ used,known,?_,?_⟩
  · rintro ⟨x,link,member,no⟩
    rw [edges] at link
    have casesOf : x = 2 ∨ x = 4 ∨ (both = true ∧ x = 0) := by
      simpa [wires] using link
    rcases casesOf with rfl|rfl|hit
    · exact (no known).elim
    · exact (external.2 member).elim
    · exact hit.1
  · intro on
    have cover : reaches m.uses inside 3 () := edges.symm ▸ (routeIff both).mpr on
    obtain ⟨x,_,link,member,no⟩ := locate ground law cover pass
    exact ⟨x,link,member,no⟩

end Ethica.Proofs.III.ProximateInputsTests
