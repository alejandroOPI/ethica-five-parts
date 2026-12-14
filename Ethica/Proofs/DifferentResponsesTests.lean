import Ethica.Proofs.DifferentResponses
import Ethica.Proofs.ImageTrials
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.III.DifferentResponsesTests

open I II PartII PartIII Affect BodilyDispositions DispositionTests
open ImageTrials (observer d setting eventIff)
open FellowFeeling DifferentResponses

noncomputable section

/-- In the joint occurrence involving 1 and 2, read the affection
on body 2 as well. One date and one event table serve both minds. -/
def events (n x e : Nat) :=
  if x = 2 then e = internal (setting n).1 else d.event n x e

def first : Trials observer Nat := { d with event := events }

private theorem live2 (s : Trial) : frame.holds (date s) (ideas.idea 2) :=
  (here _ _).mpr (.inr ⟨s,rfl,.inl (by decide)⟩)

def listener : Observer ideas (Option Trial) where
  act y := y = ideas.idea 2
  before := Nat.lt
  asymmetric _ _ := Nat.lt_asymm
  thinking := ⟨_,rfl⟩
  now := date (setting 0)
  actual := by rintro _ rfl; exact live2 _
  fidelity x := (here _ x).mp
  subject := 2
  a3 := by rintro _ rfl bad; exact (bad rfl).elim
  focus := by intro z eq; simpa only [ideas.faithful] using congrArg ideas.object eq
  absent := ⟨none,by simp [frame,live]⟩
  object x := x = 2
  includes := rfl
  view _ w := w

def second : Trials listener Nat where
  date := d.date
  event := events
  actual := by rintro _ _ rfl; exact live2 _
  fidelity := d.fidelity

theorem firstHit (n e) (hit : events n 3 e) :
    contact events account d.date n 3 1 e :=
  (profileIff _ _ _).mpr
    ((show event (setting n) 3 e from hit).resolve_left
      (fun left => (by decide : (3:Nat) ≠ 1) left.1))

theorem secondHit (n e) (hit : events n 2 e) :
    contact events account d.date n 2 1 e := by
  change e = internal (setting n).1 at hit
  subst e
  obtain ⟨_,_,_,req,law,one,_,all⟩ := DispositionTests.incoming (setting n)
  refine ⟨rfl,by decide,req,law,?_,one,all⟩
  rw [show req = inputs _ from law]
  cases (setting n).1 <;> exact .inl ⟨by decide,by decide,.inr rfl⟩

theorem one : first.Registered account 3 := by
  have laws : ∀ n, Registration (first.during n) account (events n) := by
    intro n
    constructor
    · rintro _ e (rfl : _ = 3) event
      exact (ImageTrials.laws n).dated 3 e rfl event
    · rintro _ e (rfl : _ = 3) event
      exact (ImageTrials.laws n).active 3 e rfl event
    intro x e _ _ z act v same
    exact (show first.date n = v from same) ▸ act
  have event : events 0 3 6 := (eventIff 0 6).mpr rfl
  exact ⟨laws,⟨0,6,event,II.p12 _ ground (laws 0) 3 rfl 6 event⟩,fun no => (no rfl).elim⟩

theorem two : second.Registered account 2 := by
  have laws : ∀ n, Registration (second.during n) account (events n) := by
    intro n
    constructor
    · rintro _ e (rfl : _ = 2) event
      apply agrees
      rw [show e = internal (setting n).1 from event]
      unfold internal
      omega
    · rintro _ e (rfl : _ = 2) event
      obtain ⟨_,_,req,law,own,_,all⟩ := secondHit _ _ event
      exact ⟨_,law,own,all⟩
    intro x e _ _ z act v same
    exact (show second.date n = v from same) ▸ act
  have event : events 0 2 4 := rfl
  exact ⟨laws,⟨0,4,event,II.p12 _ ground (laws 0) 2 rfl 4 event⟩,fun no => (no rfl).elim⟩

theorem varied : Series first account 1 10 1 := by
  have atZero : events 0 3 6 := (eventIff _ _).mpr rfl
  have after : events 1 3 9 := (eventIff _ _).mpr rfl
  constructor
  · refine ⟨fun j => if j = 0 then 6 else 9,?_,?_⟩
    · intro j
      simp only
      split
      · exact ⟨0,1,firstHit 0 6 atZero⟩
      exact ⟨1,1,firstHit 1 9 after⟩
    intro j k eq
    simp only at eq
    split at eq <;> split at eq <;> omega
  · rintro ⟨pick,all,inj⟩
    have eq (j) : pick j = 6 := (eventIff _ _).mp (all j).choose_spec.1
    exact (by decide : (0 : Fin 2) ≠ 1) (inj ((eq 0).trans (eq 1).symm))
  · rintro n e ⟨_,hit⟩
    exact firstHit _ _ hit.1
  rintro n e ⟨x,hit⟩ ⟨req,law,used,active⟩
  cases n
  · exact ⟨x,hit⟩
  rename_i n
  have eq : e = 9 := (eventIff (n+1) _).mp hit.1
  rw [show req = inputs e from law,eq] at used
  exact False.elim <| (by unfold inputs; omega : ¬ inputs 9 10) used

theorem also : second.receives account 2 2 := by
  refine ⟨fun j => if j = 0 then 4 else 5,?_,?_⟩
  · intro j
    simp only
    split
    · exact ⟨0,1,secondHit 0 4 rfl⟩
    exact ⟨1,1,secondHit 1 5 rfl⟩
  intro j k eq
  simp only at eq
  split at eq <;> split at eq <;> omega

theorem prepared : standing first account 10 0 6 ∧ ¬ standing second account 10 0 4 := by
  obtain ⟨_,_,req,law,_,part,on⟩ := ImageTrials.hit 10 (.inr rfl)
  refine ⟨⟨req,law,part,on⟩,?_⟩
  rintro ⟨row,rule,key,_⟩
  exact (by unfold inputs; omega : ¬ inputs 4 10) ((show row = inputs 4 from rule) ▸ key)

def enabled (opposed : Bool) (input : Bool → Prop) :=
  (input false ∧ ¬ input true) ∨
  (input true ∧ (if opposed then ¬ input false else input false))

open Classical in
def movement (opposed : Bool) : Disposition Bool where
  State := Bool
  a := CapacityTests.scales
  state input := if enabled opposed input then true else false
  fixed s t := by cases s <;> cases t <;> rfl

/-- A single movement with two possible routes. In one version
the conditioning input blocks the response to the external cue.
In the other version the inputs work together on the second route. -/
def book (opposed : Bool) : Constitution Bool where
  body := movement opposed
  rule e pos neg := e = (2 : Nat) ∧
    ((pos = (· = false) ∧ neg = (· = true)) ∨
     (opposed = true ∧ pos = (· = true) ∧ neg = (· = false)) ∨
     (opposed = false ∧ pos = (fun _ => True) ∧ neg = (fun _ => False)))
  realizes := by
    intro input e
    have test : (movement opposed).available input e ↔
        e = (2 : Nat) ∧ enabled opposed input := by
      by_cases yes : enabled opposed input
      · simp only [Disposition.available,movement,yes,ite_true,and_true]
        exact Iff.rfl
      simp only [Disposition.available,movement,iff_false_intro yes,and_false,iff_false]
      exact fun h => h.1 rfl
    rw [test]
    constructor
    · rintro ⟨rfl,ok|ok⟩
      · exact ⟨_,_,⟨rfl,.inl ⟨rfl,rfl⟩⟩,by rintro _ rfl; exact ok.1,
          by rintro _ rfl; exact ok.2⟩
      cases opposed
      · exact ⟨_,_,⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩,
          by rintro (_|_) _; exact ok.2; exact ok.1,fun _ h => h.elim⟩
      exact ⟨_,_,⟨rfl,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩,
        by rintro _ rfl; exact ok.1,by rintro _ rfl; exact ok.2⟩
    rintro ⟨_,_,⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩,on,off⟩
    · exact ⟨rfl,.inl ⟨on false rfl,off true rfl⟩⟩
    · exact ⟨rfl,.inr ⟨on true rfl,off false rfl⟩⟩
    exact ⟨rfl,.inr ⟨on true trivial,on false trivial⟩⟩

theorem opposed : Interference (book true) (2 : Nat) where
  alternatives := by
    intro pos neg
    simp [book,Bool.exists_bool]
    exact fun _ => rfl
  rest _ ne _ _ rule := (ne rule.1).elim

theorem opposite :
    Fits first.able 2 ∧ Fits second.able 2 ∧
    (reply (book true) first account 10 1 0 6).hate 1 () ∧
    (reply (book true) second account 10 1 0 4).love 1 () ∧
    ∃ n e, 0 < n ∧ e ≠ 6 ∧ contact events account d.date n 3 1 e ∧
      (reply (book true) first account 10 1 n e).love 1 () := by
  obtain ⟨before,⟨_,_,_,hate,love⟩,n,e,after,ne,hit,yes⟩ :=
    III.p51 opposed ground one two (by decide) rfl varied
      (firstHit 0 6 ((eventIff _ _).mpr rfl)) (secondHit 0 4 rfl) prepared.1 prepared.2
  exact ⟨before,(II.byRegisteredTrials second ground two also).1,hate,love,n,e,after,ne.symm,hit,yes⟩

/-- Even the very same rule need not reverse the second
person's attitude. The conditioning participant exists at the
common date but never supplies the second person's affection. -/
theorem constant :
    frame.holds (second.date 0) 10 ∧ second.receives account 2 2 ∧
    ∀ n e, events n 2 e →
      ¬ standing second account 10 n e ∧
      (reply (book true) second account 10 1 n e).love 1 () ∧
      ¬ (reply (book true) second account 10 1 n e).hate 1 () := by
  obtain ⟨_,_,_,_,_,key,active⟩ := ImageTrials.hit 10 (.inr rfl)
  refine ⟨account.present _ _ _ (active 10 key),also,?_⟩
  intro n e hit
  have off : ¬ standing second account 10 n e := by
    rintro ⟨row,law,part,_⟩
    change e = internal (setting n).1 at hit
    rw [show row = inputs e from law,hit] at part
    cases h : (setting n).1 <;> simp [h,inputs,internal] at part
  have test := signsIff opposed ground two (secondHit n e hit) 10
  exact ⟨off,test.1.mpr off,mt test.2.mp off⟩

/-- Change just the second route. Both conditions now give
the same strictly positive affect, via different rules. -/
theorem masked (held cue : Prop) (present : cue) :
    change (book false) held cue = ⟨1,0⟩ := by
  have ok : enabled false (DifferentResponses.signs held cue) := by
    by_cases yes : held
    · exact .inr ⟨yes,present⟩
    exact .inl ⟨present,yes⟩
  have no : ¬ enabled false (DifferentResponses.signs held False) := fun h => h.elim And.left And.right
  simp only [change,conditioned,book,movement,Disposition.change,ok,ite_true,ite_eq_right no]
  rfl

theorem uniform :
    Series first account 1 10 1 ∧ second.receives account 2 2 ∧
    (∀ n e, events n 3 e → (reply (book false) first account 10 1 n e).love 1 () ∧
      ¬ (reply (book false) first account 10 1 n e).hate 1 ()) ∧
    (∀ n e, events n 2 e → (reply (book false) second account 10 1 n e).love 1 () ∧
      ¬ (reply (book false) second account 10 1 n e).hate 1 ()) := by
  have all {o : Observer ideas (Option Trial)} (t : Trials o Nat) (reg : t.Registered account o.subject)
      (n e) (hit : contact t.event account t.date n o.subject 1 e) :
      (reply (book false) t account 10 1 n e).love 1 () ∧
      ¬ (reply (book false) t account 10 1 n e).hate 1 () := by
    have yes := (DifferentResponses.present ground reg hit).2.2
    have eq := masked (standing t account 10 n e) _ yes
    refine ⟨⟨?_,_,yes,rfl⟩,?_⟩
    · change seeks (change _ _ _)
      rw [eq]
      exact Nat.zero_lt_one
    intro bad
    have down : avoids (change _ _ _) := bad.1
    rw [eq] at down
    exact (by decide : ¬ (1:Nat) < 0) down
  exact ⟨varied,also,fun n e hit => all first one n e (firstHit n e hit),
    fun n e hit => all second two n e (secondHit n e hit)⟩

end
end Ethica.Proofs.III.DifferentResponsesTests
