import Ethica.Proofs.EmbodiedIdeas
import Ethica.Proofs.DatedImages
import Ethica.Proofs.ActiveLimitTests

namespace Ethica.Proofs.V

open I II Register

namespace DatedImages

variable {X A W K V : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i V}
  (d : Trials o Nat) {r : CausalAccount f} {date : Nat → W}
  (marks : X → X → K → Prop) (excludes : X → X → Prop)

/-- The types of affection recorded at least once. -/
def register (date : Nat → W) : Register X W :=
  ⟨o.subject,date,fun z => ∃ n, d.event n o.subject z⟩

def depicted (n : Nat) (z x : X) :=
  ∃ t e k, Imagery.presents d o.subject (marks x) excludes t e n x ∧
    marks x e k ∧ marks x z k ∧ d.event n o.subject z

/-- Every II.17 image on an aligned calendar has a current idea of
a carrier. No inference from the existence of the external object
at the later date is available or needed. -/
theorem registeredImage (h : Ground f) (reg : d.Registered r o.subject)
    (same : aligned d date) :
    (register d date).image i (depicted d marks excludes) = image d marks excludes := by
  funext n x
  apply propext
  constructor
  · rintro ⟨_,_,t,e,_,hit,_⟩
    exact ⟨t,e,hit⟩
  rintro ⟨t,e,hit⟩
  obtain ⟨z,k,key,matchKey,actual⟩ := III.ImaginedAffection.carrier d h reg hit
  obtain ⟨_,settled⟩ := actual.seen
  obtain ⟨y,first,all⟩ := settled
  rw [(firstIdea _ o.a3 o.focus y).mp first] at all
  exact ⟨z,⟨⟨n,actual.event⟩,all _ (same n z actual.event)⟩,
    t,e,k,hit,key,matchKey,actual.event⟩

end DatedImages

namespace RegisterTests
open II.DispositionTests renaming account → causal
open II.DispositionTests (frame ideas ground agrees inputs)
open II.ImageTrials (eventIff)
open II.ImageTests (ink quiet)
open DatedImagesTests (calendar record registered same seen living after)

abbrev book := DatedImages.register record calendar

theorem laws : book.sound ideas ∧ book.required causal := by
  apply book.ofVariation
  rintro _ e ⟨rfl,n,hit⟩
  have eq := (eventIff n e).mp hit.2
  have bounds : 6 ≤ e ∧ e ≤ 9 := by split at eq <;> omega
  refine ⟨agrees e (by omega),?_⟩
  rintro _ (rfl : _ = inputs e)
  exact Or.inr (Or.inl ⟨bounds.1,bounds.2,Or.inr (Or.inl rfl)⟩)

abbrev content := DatedImages.depicted record (ink 2) quiet

theorem during :
    ¬ frame.holds (calendar 1) 10 ∧ recollection (book.image ideas content) 1 10 ∧
    frame.holds (calendar 1) 3 ∧
    ∃ e, book.affirmation ideas 1 e ∧ IdeaEvents.input causal (calendar 1) 3 e := by
  obtain ⟨_,gone,_,_,hit,_⟩ := living
  have now : recollection (book.image ideas content) 1 10 := by
    rw [DatedImages.registeredImage record _ _ ground registered same]
    exact fromHistory hit
  exact ⟨gone,now,p21 book laws.1 laws.2 content (.inr now)⟩

/-- Allow arbitrary contents and arbitrarily long finite chains.
The old, unopposed trace still survives on the same dates. -/
theorem noReplay (n : Nat) (late : 2 ≤ n) :
    Recalled seen (fun _ _ => False) n 10 ∧
    ∀ tell x, ¬ book.image ideas tell n x ∧ ¬ recollection (book.image ideas tell) n x := by
  obtain ⟨gone,_,stale⟩ := after n late
  refine ⟨stale,fun tell x => ?_⟩
  exact ⟨fun hit => gone (p21 book laws.1 laws.2 tell (.inl hit)).1,
    fun hit => gone (p21 book laws.1 laws.2 tell (.inr hit)).1⟩

end RegisterTests

namespace PassionDates
open III.ActiveLimitTests renaming account → causal
open III.HelpfulImageTests (World frame ideas Scene dated Rule panel need ground)
open III.ActiveLimitTests (d history rule contrast at6 code op answer)
open III.PowerVariation (thinking)
open III.OriginOfAction (passion)

def calendar (n : Nat) : World := if n < 2 then d.date n else (false,.idle)
def book : Register Nat World := ⟨1,calendar,panel⟩

theorem laws : book.sound ideas ∧ book.required causal :=
  ⟨fun e _ n => (dated e (calendar n)).mp,need⟩

/-- Extend the information test of III.1 to raw states, without
postulating a living observer at each point of the calendar. -/
def unresolved (n : Nat) :=
  ∃ v, code (calendar n) = code v ∧
    III.OriginOfAction.account history rule 11 true (calendar n) ≠
    III.OriginOfAction.account history rule 11 true v

def episode (n : Nat) :=
  unresolved n ∧ ∃ e, panel e ∧ IdeaEvents.input causal (calendar n) 11 (ideas.idea e)

theorem episodes : ∀ n, episode n → frame.holds (calendar n) 1 := by
  apply p34 book ground.cognition laws.1 laws.2 episode
  rintro _ ⟨_,e,test,actual⟩
  exact ⟨e,test,III.PowerVariation.occurs actual⟩

/-- At an inactive date the same information test still finds
different inputs to the negative answer. There is no current
affirmation of 5 or 6 and no corresponding episode. -/
theorem ambiguity :
    unresolved 2 ∧ ¬ frame.holds (calendar 2) 1 ∧
    ¬ (∃ e, book.affirmation ideas 2 e) ∧ ¬ episode 2 := by
  have gone : ¬ frame.holds (calendar 2) 1 := fun bad => Bool.false_ne_true bad
  refine ⟨⟨(false,.fatigue),rfl,?_⟩,gone,?_,fun hit => gone (episodes 2 hit)⟩
  · intro eq
    have same := (III.OriginOfAction.accountIff ground op).mp eq
      14 false ⟨.inl rfl,rfl⟩ True
    have active : answer (calendar 2) 14 false = True := propext (iff_true_intro ⟨.inr rfl,rfl⟩)
    obtain ⟨_,rfl,bad⟩ := same.mp ⟨_,rfl,active⟩
    have here : answer (false,.fatigue) 14 false := of_eq_true bad
    exact (by decide : Scene.fatigue ≠ Scene.idle) here.2
  · rintro ⟨e,hit⟩
    obtain ⟨_,_,own,on⟩ := book.contribution laws.1 laws.2 hit
    exact gone (causal.present _ _ _ (on _ own))

/-- In III.59 the failed thought of 6 cannot be the current
affirmation. The exercise toward 15 survives the loss of 16.
The date after both trials need support no observer. -/
theorem loss :
    passion (d.during 1) history rule 11 true ∧
    ¬ frame.holds (calendar 1) (ideas.idea 6) ∧
    thinking (III.HelpfulImage.atTime d 1) causal panel 15 ∧
    book.image ideas (indicates ideas) 1 1 ∧ episode 1 ∧ frame.holds (calendar 1) 1 ∧
    ¬ frame.holds (calendar 2) 1 := by
  have keep : thinking (III.HelpfulImage.atTime d 1) causal panel 15 := by
    refine ⟨⟨5,.inl rfl,rfl⟩,(),_,Rule.echo,rfl,?_⟩
    rintro _ rfl
    exact ⟨⟨rfl,by simp [III.HelpfulImage.atTime,d]⟩,by simp [III.HelpfulImageTests.edge]⟩
  have current := book.ofThought ideas causal (n := 1) (fun _ => rfl) keep
  have pass := contrast.2.2.2.1
  have felt : episode 1 := ⟨pass,5,.inl rfl,keep.2.choose_spec⟩
  exact ⟨pass,fun yes => (by decide : (1:Nat) ≠ 0)
    ((at6 1).mp ((dated 6 _).mp yes)),keep,
    (book.ownImage ground.cognition laws.1 laws.2 1).mpr current,felt,episodes 1 felt,
    fun impossible => Bool.false_ne_true impossible⟩

/-- Same designation, same frame, different classification. A copy
of pattern 4 can be produced independently of the original body. -/
def copy : Register Nat World := { book with mode := (· = 4) }

theorem bypass :
    copy.sound ideas ∧ ¬ copy.required causal ∧
    IdeaEvents.input causal (calendar 1) 1 4 ∧
    copy.image ideas (indicates ideas) 2 1 ∧ ¬ frame.holds (calendar 2) 1 ∧
    IdeaEvents.input causal (calendar 2) 0 4 ∧ ¬ IdeaEvents.input causal (calendar 2) 1 4 := by
  have law : causal.rule 4 (· = 0) := Rule.general _ (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have no : ¬ frame.holds (calendar 2) 1 := fun bad => Bool.false_ne_true bad
  have edge := causal.produces _ _ Rule.trace 1 rfl
  refine ⟨fun e _ n => (dated e (calendar n)).mp,
    fun all => (by decide : (1:Nat) ≠ 0) (all 4 rfl _ law),
    ⟨_,Rule.trace,rfl,?_⟩,⟨4,⟨rfl,?_⟩,natureOfCause ground.cognition edge,
    p7Edge ground.cognition ideas edge⟩,no,⟨_,law,rfl,?_⟩,?_⟩
  · rintro _ rfl
    exact ⟨⟨rfl,.inr (.inl rfl)⟩,by simp [III.HelpfulImageTests.edge]⟩
  · exact .inr (.inl rfl)
  · rintro _ rfl
    exact ⟨⟨trivial,.inr (.inl rfl)⟩,.inl rfl⟩
  · rintro ⟨_,_,own,on⟩
    exact no (causal.present _ _ _ (on _ own))

/-- The idea map still has a left inverse. It now assigns to every
object a thought on the always present residue class. -/
def mistimed : Ideas frame := { ideas with
  idea x := 10*(x+1)
  object y := y/10-1
  faithful := by intro x; omega
  thinking := by intro x; simp [ideas,show 10 ≤ 10*(x+1) by omega] }

theorem misdated :
    book.required causal ∧ ¬ book.sound mistimed ∧
    book.image mistimed (indicates mistimed) 2 1 ∧
    ¬ frame.holds (calendar 2) 5 ∧ ¬ frame.holds (calendar 2) 1 := by
  have gone : ¬ frame.holds (calendar 2) 5 := fun bad => Bool.false_ne_true bad.1
  have on : frame.holds (calendar 2) (mistimed.idea 5) := trivial
  have edge := causal.produces _ _ Rule.plain 1 rfl
  exact ⟨laws.2,fun sound => gone (sound 5 (.inl rfl) 2 on),
    ⟨5,⟨.inl rfl,on⟩,natureOfCause ground.cognition edge,p7Edge ground.cognition mistimed edge⟩,
    gone,fun bad => Bool.false_ne_true bad⟩

end PassionDates
end Ethica.Proofs.V
