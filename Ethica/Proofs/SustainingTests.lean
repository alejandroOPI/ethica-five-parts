import Ethica.Proofs.Sustaining
import Ethica.Proofs.ExternalDestructionTests

namespace Ethica.Proofs.III.SustainingTests

open I II PartII PartIII ExternalDestruction ExternalDestructionTests Sustaining
open DurationKnowledgeTests ExternalDurationTests

/-- A separate test of causal efficacy, on the original frame.
Every active mode can be recovered from a distinct output. -/
def effects : Probe Nat Unit := fun u y _ => ∃ z, u z ∧ y = z+1

theorem causal : LocalProbe frame effects := by
  intro u v y same _
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,(same _ (.inr ⟨by omega,.inr (.inl rfl)⟩)).mp hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,(same _ (.inr ⟨by omega,.inr (.inl rfl)⟩)).mpr hz,rfl⟩

theorem read : ReadsPower powers (fun _ => True) effects := by
  intro _ _ u v _ _ eq a _
  have same (z : Nat) : u z ↔ v z := by
    simpa [effects] using eq (z+1) ()
  exact ⟨fun ⟨x,hx,on⟩ => ⟨x,(same x).mp hx,on⟩,fun ⟨x,hx,on⟩ => ⟨x,(same x).mpr hx,on⟩⟩

/-- Give 3 a reverse link to 4. No change to any occurrence,
basic causal edge or fact about the adversary. -/
def assisted : Scope frame Nat :=
  { marked with via := fun y x => marked.via y x ∨ (y = 3 ∧ x = 4) }

theorem schedule : DatedLaws assisted := by
  refine ⟨ExternalDestructionTests.dated.absolute,?_⟩
  rintro _ _ (edge|⟨rfl,rfl⟩)
  · exact ExternalDestructionTests.dated.transmits _ _ edge
  · exact fun _ _ yes => Or.inr ⟨(yes.resolve_left (by decide)).1,(yes.resolve_left (by decide)).2⟩

theorem lift {z u : Nat} (link : Link marked z u) : Link assisted z u :=
  ⟨link.1,link.2.1,.inl link.2.2.1,link.2.2.2⟩

theorem liveAt (v : W) (n : Nat) : LiveAt assisted v n := by
  intro z mode here
  rcases markedLive v n _ mode here with direct|⟨u,edge,active⟩
  · exact .inl direct
  · exact .inr ⟨u,lift edge,active⟩

theorem attack : ExternalDestruction.Exercise assisted profile world := by
  have keeps {z : Nat} (edge : Link assisted z 3) : Link marked z 3 :=
    ⟨edge.1,edge.2.1,edge.2.2.1.resolve_right (fun bad => by cases bad.2),edge.2.2.2⟩
  constructor
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
    lift ⟨by decide,fun sub => (by decide : (2 : Nat) ≠ 0) (Witness.only sub),
      ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,?_,?_,?_⟩
  · exact fun _ eq early hit _ edge => cut _ eq early hit _ (keeps edge)
  · exact fun v z edge => renewsHere v z (keeps edge)
  · rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [assisted,marked]

def pair (z : Nat) := z = 3 ∨ z = 4

theorem together : supplied assisted pair ∧ indispensable assisted pair 3 := by
  constructor
  · rintro _ (rfl|rfl)
    · exact ⟨4,.inr rfl,lift ⟨by decide,fun s => (by decide : 4 ≠ (0 : Nat)) (Witness.only s),
        ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩⟩
    · exact ⟨3,.inl rfl,by decide,fun s => (by decide : 3 ≠ (0 : Nat)) (Witness.only s),
        .inr ⟨rfl,rfl⟩,.inr ⟨by decide,.inr (.inl rfl)⟩⟩
  · rintro group sub ⟨z,hz⟩ supplied
    rcases sub _ hz with rfl|rfl
    · exact hz
    obtain ⟨u,hu,edge⟩ := supplied 4 hz
    exact (Or.resolve_right (sub _ hu) edge.1) ▸ hu

theorem active :
    contributes assisted 3 ∧ ¬ ActiveStriving world ∧
    ∃ z w v n t, Link assisted 3 z ∧ Path (Link assisted) z 3 ∧ n < t ∧
      assisted.present 2 w n ∧ ¬ assisted.present 2 v n ∧ profile 3 w = profile 3 v ∧
      Loss assisted 3 w n t ∧ Loss assisted z w n t ∧
      assisted.present z v n ∧ assisted.present z v t ∧ assisted.present 3 v t := by
  obtain ⟨_,⟨z,edge,_,back,_⟩,under⟩ :=
    III.p6 ground powers schedule attack together.1 (together.2.withdrawal together.1 (.inl rfl))
  exact ⟨⟨_,edge,back⟩,fun all => (all 3).2 2 ⟨rfl,rfl⟩,(under 2 ⟨rfl,rfl⟩).2.2⟩

/-- The same dates, the same effective output of 3 under I.36 (observations),
and the same positive exercise of destructive power as before.
Only the second organization has a return path. -/
theorem contrast :
    marked.present = assisted.present ∧
    (∃ z, DifferentOutput effects 3 z ∧ frame.cause 3 z ∧ frame.needs z 3) ∧
    E3P4 world ∧ E3P5 world ∧ world.canDestroy 2 3 ∧
    ¬ contributes marked 3 ∧ contributes assisted 3 ∧
    ∃ group, supplied marked group ∧ ¬ group 3 ∧ (∀ z, group z → marked.present z start 0) ∧
      ∃ z, group z ∧ Link marked z 3 := by
  have idle : ¬ contributes marked 3 := by
    rintro ⟨z,edge,_⟩
    obtain ⟨ne,eq⟩ := edge.2.2.1
    change 3 = (if z ≤ 2 then 3-z else z+1) at eq
    split at eq <;> omega
  exact ⟨rfl,I.probeEffect ground powers causal read 3 trivial,separation.1,separation.2.1,⟨rfl,rfl⟩,
    idle,active.1,bypass ground ExternalDestructionTests.dated (markedLive _ _) mode present idle⟩

/-- Delete just the incoming supply of 5. Keep every date, the
actual threat to 3 and the two links between 3 and 4. -/
def detached : Scope frame Nat :=
  { assisted with via := fun y x => assisted.via y x ∧ x ≠ 5 }

private theorem forget {x y : Nat} (edge : Link detached y x) : Link assisted y x :=
  ⟨edge.1,edge.2.1,edge.2.2.1.1,edge.2.2.2⟩

private theorem keep {x y : Nat} (edge : Link assisted y x) (ne : x ≠ 5) :
    Link detached y x :=
  ⟨edge.1,edge.2.1,⟨edge.2.2.1,ne⟩,edge.2.2.2⟩

theorem calendar : DatedLaws detached :=
  ⟨schedule.absolute,fun _ _ edge => schedule.transmits _ _ edge.1⟩

/-- Without a producer, conditional renewal says nothing.
At 5 the reserve in its own profile already explains its end. -/
theorem unsupported :
    ¬ LiveAt detached start 0 ∧ Loss detached 5 start 0 1 ∧
    (∀ z, Link detached z 5 → detached.present z start 0 →
      renews detached profile 5 z start 0) ∧
    AccountsFor detached profile 5 start 0 1 (fun _ => False) := by
  have on : detached.present 5 start 0 := .inr ⟨rfl,Nat.zero_le _⟩
  have no (z) (edge : Link detached z 5) : False := edge.2.2.1.2 rfl
  refine ⟨?_,⟨on,by simp [detached,assisted,marked,start]⟩,
    fun z edge => (no z edge).elim,?_⟩
  · intro live
    rcases live 5 (fun sub => (by decide : (5 : Nat) ≠ 0) (Witness.only sub)) on with
      ⟨_,bad⟩|⟨z,edge,_⟩
    · exact bad
    · exact no z edge
  · intro v _ same _ late
    have zero : 0 = v.2 := same
    have enough : 1 ≤ v.2 := (late.resolve_left (by decide)).2
    omega

/-- III.6 still produces an actual loss and its alternative for
3, even though the original history lacks a source for 5. -/
theorem survivesDeletion :
    ¬ LiveAt detached start 0 ∧ contributes detached 3 ∧
    ∃ z w v n t, Link detached 3 z ∧ Path (Link detached) z 3 ∧ n < t ∧
      detached.present 2 w n ∧ ¬ detached.present 2 v n ∧ profile 3 w = profile 3 v ∧
      Loss detached 3 w n t ∧ Loss detached z w n t ∧
      detached.present z v n ∧ detached.present z v t ∧ detached.present 3 v t := by
  have supply : supplied detached pair := by
    intro x hx
    obtain ⟨y,inside,edge⟩ := together.1 x hx
    exact ⟨y,inside,keep edge (by rcases hx with rfl|rfl <;> decide)⟩
  have need : indispensable detached pair 3 := by
    intro group sub some work
    apply together.2 group sub some
    intro x hx
    obtain ⟨y,inside,edge⟩ := work x hx
    exact ⟨y,inside,forget edge⟩
  have danger : ExternalDestruction.Exercise detached profile world := by
    constructor
    rintro _ _ ⟨rfl,rfl⟩
    refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
      keep (lift ⟨by decide,fun sub => (by decide : (2 : Nat) ≠ 0) (Witness.only sub),
        ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩) (by decide),?_,?_,?_⟩
    · exact fun v eq early hit z edge => cut v eq early hit z
        ⟨edge.1,edge.2.1,edge.2.2.1.1.resolve_right (fun bad => by cases bad.2),edge.2.2.2⟩
    · exact fun v z edge => renewsHere v z
        ⟨edge.1,edge.2.1,edge.2.2.1.1.resolve_right (fun bad => by cases bad.2),edge.2.2.2⟩
    · rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [detached,assisted,marked]
  obtain ⟨_,⟨z,edge,_,back,_⟩,under⟩ :=
    III.p6 ground powers calendar danger supply (need.withdrawal supply (.inl rfl))
  exact ⟨unsupported.1,⟨z,edge,back⟩,(under 2 ⟨rfl,rfl⟩).2.2⟩

end Ethica.Proofs.III.SustainingTests
