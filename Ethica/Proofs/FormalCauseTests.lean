import Ethica.Proofs.Possession
import Ethica.Proofs.IntuitionTests

namespace Ethica.Proofs.V.FormalTests

open I I.Witness III.StrivingTests InsightTests

/-- Two possible bodies have the same attribute of extension.
The first bit selects the body. The other bit changes the length
of this life without affecting the profile of contributions. -/
def ideas : II.Ideas frame where
  thought := 0
  extension := 1
  distinct := Nat.zero_ne_one
  idea := presentation.idea
  object := presentation.object
  faithful := presentation.faithful
  aspect x := if x % 3 = 1 then 1 else 0
  thinking x := by change (if (3*x+3) % 3 = 1 then 1 else 0) = 0; split <;> omega

def reader (n : Nat) (pos : n ≠ 0) (ext : n % 3 = 1) : II.Mind ideas where
  subject := n
  body := n
  now := true
  event x e := e = x+1
  sees y := y = ideas.idea (n+1)
  act y := y = ideas.idea n ∨ y = ideas.idea n + 1
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,Or.inl rfl⟩
  actual _ _ := Or.inr rfl
  fidelity _ _ := Or.inr rfl
  a3 := by
    rintro y (rfl | rfl) ne
    · exact (ne (congrArg ideas.idea (ideas.faithful _))).elim
    · exact ⟨n,Or.inl rfl,Nat.lt_succ_self _⟩
  focus := by
    intro z member
    change 3*z + 3 = 3*n + 3 ∨ 3*z + 3 = 3*n + 3 + 1 at member
    omega
  transient := ⟨false,fun h => Bool.false_ne_true (h.resolve_left pos)⟩
  localize e eq _ := congrArg ideas.idea eq
  occurrence _ _ _ := Or.inr rfl
  discriminate x other := ⟨x+1,rfl,fun same => other (by
    change 3*(x+1) + 3 = 3*(n+1) + 3 at same
    omega)⟩
  extended := by simp [ideas,ext]

def minds (s : TestCase) :=
  if s.1 then reader 1 Nat.one_ne_zero rfl else reader 4 (by decide) rfl

def records (s : TestCase) : Biography (minds s) :=
  account (minds s) (fun _ => Nat.succ_ne_zero _) (if s.2 then 2 else 3) (by split <;> decide)

def live (s : TestCase) := (records s).embodied

theorem commonDay : overlap minds records live := by
  have first (s) : live s 0 := by
    refine .inr (decide_eq_true ?_)
    split <;> decide
  have initial (s) : datedView minds records s 0 =
      (True,fun x => x = 2 ∨ x = 1,fun _ => False) := by
    refine Prod.ext (propext (iff_true_intro (first s))) (Prod.ext ?_ ?_)
    · funext x
      apply propext
      constructor
      · rintro ⟨_,_,yes|⟨_,yes⟩⟩
        · exact .inl yes
        · exact .inr yes
      · intro yes
        have on : 0 < (if s.2 then 2 else 3) := by split <;> decide
        exact ⟨(minds s).body+1,⟨rfl,.inr (decide_eq_true on)⟩,yes.imp_right (fun h => ⟨rfl,h⟩)⟩
    · funext x
      exact propext (iff_false_intro (fun ⟨_,_,pair⟩ => pair))
  exact fun s u => ⟨0,0,first s,first u,(initial s).trans (initial u).symm⟩

theorem topicArises : inExercise play minds subject () := by
  refine ⟨none,fun a => if a.1 = 1 then 2 else 4,fun s =>
    ⟨_,(III.determinedExercise play embodied _ _ _).mpr rfl,?_⟩⟩
  rcases s with ⟨_|_,y⟩ <;> rfl

theorem intuition :
    insight play subject ideas aspects 0 (coreView play minds) () ∧
    explainedBy (coreView play minds) (fun s => play.essence (subject () s)) ∧
    byBoth play minds records live (fun s => expression play subject 0 s ()) ∧
    ¬ byDuration minds records live (subject ()) ∧
    ¬ PartII.Determines (coreView play minds) (fun s => live s 2) := by
  obtain ⟨g,r,_,_,criterion,obtained,_,_⟩ := p31 play minds records subject embodied (distinctActual.onTopics play _) aspects
  rw [only r.1.1.1] at criterion obtained
  have knows := obtained () topicArises
  have available := (intuitionIff play minds records subject embodied (distinctActual.onTopics play _) aspects
    ReferenceTests.basic commonDay ()).1.mpr knows
  refine ⟨knows,(criterion ()).2.mp ((criterion ()).1.mpr knows),available,?_,?_⟩
  · intro onlyDates
    exact (by decide : (4 : Nat) ≠ 2)
      ((p29 play minds records embodied commonDay _).2.mp onlyDates
        (false,false) (true,false))
  · intro knowsDates
    have yes : live (true,false) 2 := .inr rfl
    have no : ¬ live (true,true) 2 := fun hit =>
      Bool.false_ne_true (hit.resolve_left (by decide))
    exact no (Eq.mp (knowsDates (true,false) (true,true) rfl) yes)

/-- The very same body has a different recurring image in two
cases. An exclusively temporal explanation works on every living
day. It fails as soon as dated evidence is removed. -/
def constantMind (_ : TestCase) := observer

def marked (s : TestCase) : Biography (constantMind s) :=
  { storyOf 2 (by decide) with content := fun _ _ x => x = subject () s }

def during (s : TestCase) := (marked s).embodied

theorem incidental :
    byDuration constantMind marked during (subject ()) ∧
    ¬ overlap constantMind marked during ∧
    ¬ representedLaw play constantMind marked subject 0 (fun _ _ => True) () ∧
    ¬ explainedBy (coreView play constantMind) (subject ()) := by
  have temporal : byDuration constantMind marked during (subject ()) := by
    intro s u t v first _ eq
    have same := congrArg (fun a => a.2.1 (subject () s)) eq
    have whenAlive : t < 2 := (bodyDates 2 t (by decide)).mp first
    obtain ⟨_,_,name⟩ := (show (marked u).image v (subject () s) from
      Eq.mp same ⟨2,⟨rfl,.inr (decide_eq_true whenAlive)⟩,rfl⟩)
    exact name
  have no : ¬ explainedBy (coreView play constantMind) (subject ()) := by
    rintro ⟨law,works⟩
    exact (by decide : (4 : Nat) ≠ 2)
      ((works (false,false)).symm.trans (works (true,false)))
  refine ⟨temporal,?_,?_,no⟩
  · intro common
    exact (by decide : (4 : Nat) ≠ 2)
      ((p29 play constantMind marked embodied common _).2.mp temporal
        (false,false) (true,false))
  · intro all
    exact no ((intuitionIff play constantMind marked subject embodied (distinctActual.onTopics play _) aspects
      ReferenceTests.basic (commonAbsence _ _ ground.cognition) ()).2.mp all)

theorem studies : ∀ k, representedLaw play minds records subject 0 (fun _ _ => True) k := by
  rintro ⟨⟩
  exact (intuitionIff play minds records subject embodied (distinctActual.onTopics play _) aspects ReferenceTests.basic
    (commonAbsence _ _ ground.cognition) ()).1.mpr intuition.1

theorem lasting :
    intellectualLove play subject 0 seen () (true,false) ∧
    ¬ contentment seen seen (true,false) ∧
    (∀ w s, realizedView play minds w (coreView play minds) ∧
      intellectualLove play subject 0 (coreView play minds) () s) ∧
    ∀ q, III.learned old seen (true,false) q → III.knows (coreView play minds) (true,false) q := by
  obtain ⟨real,all⟩ := p33 play subject minds records embodied (distinctActual.onTopics play _) aspects
    ReferenceTests.basic studies
  obtain ⟨_,_,love,keep⟩ := (all true _ (real true)).2 old (true,false) (fun _ _ _ => rfl)
    () ⟨(false,false),rfl,(by decide : 2 ≠ 4)⟩
  exact ⟨love,joy.2.2.2,fun w s => ⟨real w,(all w _ (real w)).1 () s⟩,keep⟩

theorem interference :
    let richer := fun s => (coreView play minds s, live s 2)
    (∀ k s, intellectualLove play subject 0 richer k s) ∧
    (∃ s, ¬ intellectualLove play subject 0 old () s) ∧
    ¬ PartII.Determines old (coreView play minds) := by
  intro richer
  have stable {D : Type} (changed : TestCase → D) := p37 play subject minds records embodied (distinctActual.onTopics play _) aspects ReferenceTests.basic
    studies true _ (lasting.2.2.1 true (true,false)).1 changed
  have loss := (interruption play subject embodied (distinctActual.onTopics play _) ReferenceTests.basic old ()).mpr
    ⟨(false,false),(true,false),rfl,(by decide : 4 ≠ 2)⟩
  refine ⟨fun k s => Classical.byContradiction fun missing =>
    stable richer (fun _ _ eq => congrArg Prod.fst eq) ⟨k,s,missing⟩,loss,fun keeps => ?_⟩
  exact stable old keeps ⟨(),loss⟩

end Ethica.Proofs.V.FormalTests
