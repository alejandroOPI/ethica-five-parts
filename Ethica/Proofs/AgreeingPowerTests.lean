import Ethica.Proofs.AgreeingPower
import Ethica.Proofs.SustainingTests
import Ethica.Proofs.CertaintyTests

namespace Ethica.Proofs.IV.AgreeingPowerTests

open I II III PartII PartIII III.Sustaining III.ExternalDestruction
open II.DurationKnowledgeTests II.ExternalDurationTests III.ExternalDestructionTests
open II.ConstitutiveAnswerTests (observer)
open AgreeingPower

/-- Two pairs sharing 4 and a further pair with exactly the
same dates. The destructive occurrence against 3 remains. -/
def network : Scope frame Nat := { marked with
  via := fun x y => marked.via x y ∨ ((x = 3 ∨ x = 4 ∨ x = 6) ∧ y = x+1) }

theorem dates : DatedLaws network := by
  refine ⟨dated.absolute,?_⟩
  rintro _ _ (edge|⟨rfl|rfl|rfl,rfl⟩)
  · exact dated.transmits _ _ edge
  all_goals simp [network,marked]

private theorem lift {a b} (edge : Link marked a b) : Link network a b :=
  ⟨edge.1,edge.2.1,.inl edge.2.2.1,edge.2.2.2⟩

theorem living (w n) : LiveAt network w n := by
  intro x mode here
  rcases markedLive w n x mode here with direct|⟨z,edge,on⟩
  · exact .inl direct
  exact .inr ⟨z,lift edge,on⟩

theorem threat : Exercise network profile world := by
  have keeps {z : Nat} (edge : Link network z 3) : Link marked z 3 := by
    refine ⟨edge.1,edge.2.1,edge.2.2.1.resolve_right ?_,edge.2.2.2⟩
    rintro ⟨rfl|rfl|rfl,eq⟩ <;> contradiction
  constructor
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
    lift ⟨by decide,fun sub => (by decide : (2 : Nat) ≠ 0) (Witness.only sub),
      ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,?_,?_,?_⟩
  · exact fun _ eq early hit _ edge => cut _ eq early hit _ (keeps edge)
  · exact fun v z edge => renewsHere v z (keeps edge)
  · rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [network,marked]

def pair (x y z : Nat) := z = x ∨ z = y

theorem necessary {x y z} (member : pair x y z) : indispensable network (pair x y) z := by
  rintro group sub ⟨a,on⟩ works
  obtain ⟨b,active,edge⟩ := works a on
  have one := sub _ on
  have two := sub _ active
  have ne := edge.1
  unfold pair at one two member
  rcases one with rfl | rfl <;> rcases two with rfl | rfl <;>
    rcases member with rfl | rfl <;> first | assumption | exact (ne rfl).elim

theorem cycle (x : Nat) (key : x = 3 ∨ x = 4 ∨ x = 6) :
    supplied network (pair x (x+1)) := by
  have large : 2 < x := by omega
  intro z isMember
  rcases isMember with eq|eq <;> subst z
  · exact ⟨x+1,.inr rfl,by omega,fun s => by have := Witness.only s; omega,
      .inl ⟨by omega,by simp [Nat.not_le_of_gt large]⟩,.inr ⟨by omega,.inl rfl⟩⟩
  exact ⟨x,.inl rfl,by omega,fun s => by have := Witness.only s; omega,
      .inr ⟨key,rfl⟩,.inr ⟨by omega,.inr (.inl rfl)⟩⟩

theorem two (x : Nat) (key : x = 3 ∨ x = 4 ∨ x = 6) : shared network x (x+1) :=
  ⟨_,cycle x key,.inl rfl,.inr rfl,necessary (.inl rfl),necessary (.inr rfl)⟩

/-- The output of 3 also supplies 5 through the common participant
4. The help is real even on a date followed by a joint loss. -/
theorem linked :
    ¬ world.canDestroy 3 5 ∧ ¬ world.canDestroy 5 3 ∧
    helps network 3 5 0 start ∧ Loss network 3 start 0 1 ∧ Loss network 5 start 0 1 := by
  obtain ⟨first,second,_,same,help⟩ := p31 ground.cognition dates threat
    (x := 3) (y := 5) ⟨4,two 3 (.inl rfl),two 4 (.inr (.inl rfl))⟩
  have gone : ¬ network.present 3 start 1 := by simp [network,marked,start]
  exact ⟨first,second,(help _ _).mpr present,⟨present,gone⟩,
    (same _ _).mp present,mt (same _ _).mpr gone⟩

theorem known (a : Form.Display observer) (k : Nat) :
    a.knowsAgain (Certainty.right observer CertaintyTests.answer (helps network 3 4 0))
      k observer.now := by
  have same := (p31 ground.cognition dates threat
    (together (two 3 (.inl rfl)))).2.2.2.2
  apply recognition observer CertaintyTests.answer a same
  have eq : (fun w => network.present 3 w 0) = ConstitutiveAnswerTests.target := by
    funext w
    simp [network,marked,ConstitutiveAnswerTests.target,ConstitutiveAnswerTests.question]
  rw [eq]
  exact (Certainty.reflectionIff _ _ _ _ _).mpr
    ⟨CertaintyTests.integrated.1.correct,CertaintyTests.integrated.1.settled⟩

def source : CausalAccount frame :=
  sourceAccount frame 0 (fun w _ => w.1 = true) (fun _ => .inl rfl) (fun _ _ => Iff.rfl)

private theorem expressed (x : Nat) (ne : x > 2) (w : W) :
    network.present x w 0 ↔ IdeaEvents.input source w 0 x := by
  have test : network.present x w 0 ↔ w.1 = true := by
    simp [network,marked,show x ≠ 0 by omega,show ¬ x ≤ 2 by omega]
  rw [test]
  exact ⟨fun on => ⟨fun j => j = 0 ∧ x ≠ 0,fun _ => Iff.rfl,⟨rfl,by omega⟩,
    fun _ h => ⟨h.1,on⟩⟩,fun ⟨_,_,key,acts⟩ => (acts _ key).2⟩

theorem fits (budget : HinderingImage.Resource source 0 4) :
    Compatible (CounteringAffect.exercises source 0) 3 4 ∧
    OpposedExercise.fits budget (budget.load 3) ∧ ¬ CounteringAffect.crowds source 0 3 4 :=
  room dates (together (two 3 (.inl rfl))) budget 0 ⟨start,present⟩
    (expressed _ (by decide)) (fun w => (expressed _ (by decide) w).mp)

private theorem closed {u v : Nat} (path : Path (Link network) u v) : u ≤ 5 → v ≤ 5 := by
  have edge {a b} (ab : Link network a b) : a ≤ 5 → b ≤ 5 := by
    rcases ab.2.2.1 with ⟨_,eq⟩|⟨test,eq⟩
    · change a = (if b ≤ 2 then 3-b else b+1) at eq
      split at eq <;> omega
    omega
  induction path with
  | edge ab => exact edge ab
  | step ab _ ih => exact fun small => ih (edge ab small)

/-- The source and recipient can have matching profiles, identical
dates and a common attribute, each making its own III.6 contribution.
This need not supply any route from the first to the second. -/
theorem separate :
    CommonPower.shares powers 3 6 ∧ profile 3 = profile 6 ∧
    (∀ w n, network.present 3 w n ↔ network.present 6 w n) ∧
    contributes network 3 ∧ contributes network 6 ∧
    ¬ world.canDestroy 3 6 ∧ ¬ helps network 3 6 0 start := by
  have effort (x : Nat) (key : x = 3 ∨ x = 4 ∨ x = 6) : contributes network x :=
    Sustaining.returns (cycle x key) (necessary (.inl rfl)) (.inl rfl)
  refine ⟨⟨0,rfl,rfl⟩,rfl,fun w n => by simp [network,marked],
    effort 3 (.inl rfl),effort 6 (.inr (.inr rfl)),(fun h => by cases h.1),?_⟩
  rintro ⟨_,u,edge,_,_,path⟩
  exact (by decide : ¬ 6 ≤ 5) (closed (.step edge path) (by decide))

def choices (g : Nat → Prop) := g = pair 3 4 ∨ g = pair 4 5

theorem stricter :
    more (fun g => choices g ∧ ¬ replacement network g 3 4)
      (fun g => choices g ∧ ¬ replacement network g 4 4) := by
  have active : ∀ g, choices g → supplied network g ∧ g 4 := by
    rintro _ (rfl|rfl)
    · exact ⟨cycle 3 (.inl rfl),.inr rfl⟩
    exact ⟨cycle 4 (.inr (.inl rfl)),.inl rfl⟩
  apply (moreIff choices active (by rintro _ (rfl|rfl) _ key <;> exact necessary key) 3 4).mp
  exact ⟨fun g hit => ⟨hit.1,(active _ hit.1).2⟩,pair 4 5,⟨.inr rfl,.inl rfl⟩,
    fun h => (by decide : ¬ (3 = 4 ∨ 3 = 5)) h.2⟩

/-- The two routes together permit substitution. Both 3 and 5
contribute, but neither alone is required to maintain 4. -/
theorem alternatives :
    let all := fun z => pair 3 4 z ∨ pair 4 5 z
    supplied network all ∧ all 3 ∧ all 5 ∧ replacement network all 3 4 ∧ replacement network all 5 4 := by
  intro all
  refine ⟨?_,.inl (.inl rfl),.inr (.inr rfl),⟨pair 4 5,?_,.inl rfl,cycle 4 (.inr (.inl rfl))⟩,
    ⟨pair 3 4,?_,.inr rfl,cycle 3 (.inl rfl)⟩⟩
  · rintro z (left|right)
    · obtain ⟨a,key,give⟩ := cycle 3 (.inl rfl) z left
      exact ⟨a,.inl key,give⟩
    obtain ⟨a,key,give⟩ := cycle 4 (.inr (.inl rfl)) z right
    exact ⟨a,.inr key,give⟩
  · exact fun u hit => ⟨.inr hit,by unfold pair at hit; omega⟩
  exact fun u hit => ⟨.inl hit,by unfold pair at hit; omega⟩

end Ethica.Proofs.IV.AgreeingPowerTests
