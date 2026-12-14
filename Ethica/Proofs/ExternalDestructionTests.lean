import Ethica.Proofs.ExternalDestruction
import Ethica.Proofs.ExternalDurationTests

namespace Ethica.Proofs.III.ExternalDestructionTests

open I II ExternalDestruction DurationKnowledge DurationKnowledgeTests ExternalDurationTests PartIII

abbrev start : W := (true,0)

/-- 3 and its producer 4 have fixed natures. A more remote source
5 carries a varying reserve. -/
def profile (z : Nat) (v : W) := if z = 5 then v.2 else 0

theorem step (u : W) (z : Nat) (edge : Link clock z 3) (_ : clock.present z u 0) :
    renews clock profile 3 z u 0 := by
  have eq : z = 4 := edge.2.2.1.2
  subst z
  exact fun _ n _ _ _ _ _ =>
    ⟨(true,n+1),rfl,rfl,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩

theorem later : Loss clock 3 start 0 1 :=
  ⟨.inr ⟨rfl,Nat.zero_le _⟩,by simp [clock,start]⟩

theorem life : RecordsLife clock history mechanism 3 1 1 True := by
  intro v
  simp [Readout,actIff,mechanism]

theorem bounded : ¬ LocalDescent profile history mechanism (· ≤ 4) 3 1 := by
  rintro ⟨_,_,_,chain,first,steps⟩
  have one : (chain 1).1 = (chain 0).1 + 1 := (steps 0).2.1.2.1
  have two : (chain 2).1 = (chain 1).1 + 1 := (steps 1).2.1.2.1
  have small : (chain 2).1 ≤ 4 := (steps 2).1
  rw [first] at one
  simp only at one
  omega

/-- The actual clock supplies an explanation from 5, an external
variation on an I.29 (total) path, and arbitrarily many longer comparisons.
No single occurrence at date zero excludes later support. -/
theorem withdrawal :
    Loss clock 3 start 0 1 ∧
    AccountsFor clock profile 3 start 0 1 (· = 5) ∧
    (∀ n, OpenDuration clock profile 3 0 n) ∧
    (∃ v y j, Enters (f := frame) (· ≤ 4) 3 y ∧ Varies history mechanism start v (y,j) ∧
      PartII.Path frame.cause y 3) ∧
    (¬ ∃ e, clock.present e start 0 ∧ cuts clock profile 3 start 0 1 e) := by
  have mode := singular 3 (by decide)
  have longer (n) := indefinite ground laws (fun v => live v 0) mode step (Nat.zero_le n)
  obtain ⟨v,y,j,_,_,_,path⟩ := traceLoss clock profile ground powers operation
    (by decide) life (longer 1) bounded later
  refine ⟨later,?_,longer,⟨v,y,j,path⟩,(noMarkerIff ground laws (fun v => live v 1) mode).mpr ?_⟩
  · intro u _ _ same yes
    have zero : 0 = u.2 := same 5 rfl
    have positive := (yes.resolve_left (by decide)).2
    omega
  · intro e present
    obtain ⟨u,same,continues⟩ := extend ground laws (live start 0) mode later.1
      (renew 3 0 (by decide)) 1 (Nat.zero_le 1)
    exact ⟨u,rfl,Eq.mp (congrFun same _) later.1,Eq.mp (congrFun same e) present,continues⟩

/-- Change only the dates and supply of 1 and 2. They now occur
together at exhaustion. They form a two-cycle in the dated relation.
Every mode from 3 on still has the previous supplier and dates. -/
def marked : Scope frame Nat where
  present x v n := x = 0 ∨ v.1 = true ∧ (if x ≤ 2 then v.2 = 0 else n ≤ v.2)
  direct _ _ := False
  via y x := x ≠ 0 ∧ y = if x ≤ 2 then 3-x else x+1

theorem forward {x y} (edge : marked.via y x) (v n) :
    marked.present y v n ↔ marked.present x v n := by
  obtain ⟨ne,eq⟩ := edge
  change y = (if x ≤ 2 then 3-x else x+1) at eq
  simp only [marked]
  split at eq
  · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    simp [show y ≠ 0 by omega,ne]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    simp [show y ≠ 0 by omega,ne]

theorem dated : DatedLaws marked :=
  ⟨fun _ _ _ _ no => no.elim,fun _ _ edge v n => (forward edge v n).mp⟩

theorem markedLive (v : W) (n : Nat) : LiveAt marked v n := by
  intro x mode here
  have ne : x ≠ 0 := fun eq => mode (eq.symm ▸ Witness.sub)
  let y := if x ≤ 2 then 3-x else x+1
  have edge : marked.via y x := ⟨ne,rfl⟩
  refine Or.inr ⟨y,⟨?_,?_,edge,Or.inr ⟨ne,?_⟩⟩,(forward edge v n).mpr here⟩
  · unfold y; split <;> omega
  · intro sub
    have eq := Witness.only sub
    unfold y at eq; split at eq <;> omega
  · unfold y; split <;> omega

theorem mode : ModeWithGap marked 3 :=
  ⟨fun sub => (by decide : (3 : Nat) ≠ 0) (Witness.only sub),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩

theorem renewsHere (v : W) (z : Nat) (edge : Link marked z 3) (_ : marked.present z v 0) :
    renews marked profile 3 z v 0 := by
  have eq : z = 4 := edge.2.2.1.2
  subst z
  exact fun _ n _ _ _ _ _ =>
    ⟨(true,n+1),rfl,rfl,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩

theorem cut : cuts marked profile 3 start 0 1 1 := by
  apply byReserve (fun v _ => v.2) (fun _ => 1) 0
  · intro v yes
    exact Nat.le_of_eq (yes.resolve_left (by decide)).2
  · intro z edge v earlier
    have eq : z = 4 := edge.2.2.1.2
    subst z
    exact (earlier.resolve_left (by decide)).2
  · exact fun _ _ => Nat.lt_succ_self _

theorem present : marked.present 3 start 0 := .inr ⟨rfl,Nat.zero_le _⟩

theorem interruption :
    Loss marked 3 start 0 1 ∧ ∃ chain, Upstream marked start 0 1 chain ∧
      ∀ n, ¬ intrinsic marked profile 3 start 0 (chain n) :=
  positiveCause ground dated markedLive mode present renewsHere (Nat.zero_le _)
    (.inr ⟨rfl,rfl⟩) (fun sub => Nat.one_ne_zero (Witness.only sub)) cut

def world : World Nat where
  internalTo x z := x = z ∨ (x = 3 ∧ z = 5)
  canDestroy y x := y = 2 ∧ x = 3
  expressesPower _ := True
  resists _ _ := False

theorem exercise : ExternalDestruction.Exercise marked profile world where
  witness := by
    rintro _ _ ⟨rfl,rfl⟩
    refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
      ⟨by decide,fun sub => (by decide : (2 : Nat) ≠ 0) (Witness.only sub),
        ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,cut,renewsHere,?_⟩
    rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [marked]

theorem separation :
    E3P4 world ∧ E3P5 world ∧ world.internalTo 3 5 ∧ world.canDestroy 2 3 ∧
      ¬ DestructionLifts world := by
  obtain ⟨external,apart⟩ := III.p5 ground dated markedLive exercise
  exact ⟨external,apart,.inr ⟨rfl,rfl⟩,⟨rfl,rfl⟩,fun lift =>
    (by decide : (5 : Nat) ≠ 3) (lift 2 3 5 (.inr ⟨rfl,rfl⟩) ⟨rfl,rfl⟩).2⟩

/-- Give the recipient and its immediate supplier different
features. At zero both vanish. At each positive duration exactly
one vanishes. Both values of each individual feature recur at
arbitrarily large durations. -/
def separate (x : Nat) (v : W) :=
  if x = 4 then (if v.2 = 0 then 0 else 1 - v.2%2) else v.2%2

theorem separateDurations (n : Nat) :
    OpenDuration clock separate 3 0 n ∧ OpenDuration clock separate 4 0 n := by
  constructor
  · intro w _
    refine ⟨(true,2*n+2+w.2%2),?_,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,by dsimp; omega⟩⟩
    simp [separate]
    omega
  · intro w _
    by_cases zero : w.2 = 0
    · refine ⟨(true,2*n+1),?_,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,by dsimp; omega⟩⟩
      simp [separate,zero]
    · refine ⟨(true,2*n+2+w.2%2),?_,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,by dsimp; omega⟩⟩
      simp [separate,zero]
      omega

/-- Neither nature separately fixes a term. The pair does fix
the term here. Reading II.D5 separately does not license treating
the initial producer and recipient as one fixed explanation. -/
theorem pairDetermines :
    Link clock 4 3 ∧ clock.present 4 start 0 ∧ Loss clock 3 start 0 1 ∧
    (∀ n, OpenDuration clock separate 3 0 n ∧ OpenDuration clock separate 4 0 n) ∧
    AccountsFor clock separate 3 start 0 1 (· = 4) ∧
    ¬ renews clock separate 3 4 start 0 := by
  have fixes : AccountsFor clock separate 3 start 0 1 (· = 4) := by
    intro v _ first both later
    have second := both 4 rfl
    have pos := (later.resolve_left (by decide)).2
    simp [separate,show v.2 ≠ 0 by omega] at first second
    omega
  have edge : Link clock 4 3 :=
    ⟨by decide,fun s => (by decide : (4 : Nat) ≠ 0) (Witness.only s),
      ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩
  have here : clock.present 4 start 0 := .inr ⟨rfl,Nat.zero_le _⟩
  refine ⟨edge,here,later,separateDurations,fixes,?_⟩
  intro renew
  obtain ⟨v,same,source,early,late⟩ := renew start 0 (Nat.zero_le _) rfl rfl here here
  exact fixes v (laws.transmits _ _ edge.2.2.1 _ _ early) same (by rintro _ rfl; exact source)
    (laws.transmits _ _ edge.2.2.1 _ _ late)

end Ethica.Proofs.III.ExternalDestructionTests
