import Ethica.Proofs.ReturnedJoy
import Ethica.Proofs.RequitedLoveTests
import Ethica.Proofs.SelfAppraisalTests
import Ethica.Proofs.OutlookLimits

namespace Ethica.Proofs.III.ReturnedJoyTests

open I II PartII PartIII Affect FellowFeeling ApprovalEffort ReturnedJoy
open ApprovalEffortTests (audience regard)
open RequitedLoveTests (bond replay tag)
open FavouredBeliefTests (claim)
open PromotingActionTests (plan)
open PowerVariation

noncomputable section

/-- One scale is linear. The other puts extra weight on getting
past two. The scales stay fixed across all reports. -/
def scale (self : Bool) (n : Nat) := if self ∧ 2 < n then n + 3 else n

def measure (self : Bool) : Measures Nat :=
  { OutlookTests.expanding with
    mental := scale self
    mindScale := by
      intro a b less
      unfold scale
      split <;> split <;> first | omega | grind }

open Classical in
def movements (self : Bool) (lo hi : Nat) : Disposition Bool where
  State := Nat
  a := measure self
  state input := if input false then hi else lo
  fixed _ _ := rfl

def entry (n e : Nat) := ∃ j : Fin n, e = j.val + 2

def constitution (self : Bool) (lo hi : Nat) : Constitution Bool where
  body := movements self lo hi
  rule e pos neg :=
    (entry hi e ∧ pos = (· = false) ∧ neg = fun _ => False) ∨
    (entry lo e ∧ pos = (fun _ => False) ∧ neg = (· = false))
  realizes := by
    intro input e
    have eq : (movements self lo hi).available input e ↔
        entry ((movements self lo hi).state input) e := by
      exact ⟨fun hit => (hit.resolve_right (fun bad => bad.1 rfl)).2,
        fun mem => .inl ⟨rfl,mem⟩⟩
    rw [eq]
    constructor
    · intro yes
      by_cases on : input false
      · simp only [movements,on,ite_true] at yes
        exact ⟨_,_,.inl ⟨yes,rfl,rfl⟩,by rintro _ rfl; exact on,fun _ h => h.elim⟩
      simp only [movements,ite_eq_right on] at yes
      exact ⟨_,_,.inr ⟨yes,rfl,rfl⟩,fun _ h => h.elim,by rintro _ rfl; exact on⟩
    rintro ⟨_,_,⟨yes,rfl,rfl⟩|⟨yes,rfl,rfl⟩,key,off⟩
    · simp only [movements,key false rfl,ite_true]
      exact yes
    simp only [movements,ite_eq_right (off false rfl)]
    exact yes

theorem matchRules (b c : Bool) (lo hi : Nat) :
    (constitution b lo hi).simulates (constitution c lo hi) :=
  ⟨id,fun _ _ eq => eq,fun _ _ _ law => ⟨_,_,law,fun _ => id,fun _ => id⟩⟩

section

open DispositionTests (frame ground ideas account inputs)
open SelfAppraisalTests (trials view back)
open ImageTrials (eventIff)
open FellowFeelingTests (marks openAll)

/-- Use the reversed chronology of III.30. Deed 9 precedes
the later report about the same audience as in III.33. -/
def hearing (lo hi : Nat) : Audience Bool (2 : Nat) where
  Y := Nat
  Attribute := Nat
  State := Option DispositionTests.Trial
  Report := Option DispositionTests.Trial
  frame := frame
  ideas := ideas
  observer := ImageTrials.observer
  trials := trials
  account := account
  ground := ground
  registered := ⟨fun n => ImageTrials.laws (SelfAppraisalTests.index n),
    ⟨1,6,(eventIff 0 6).mpr rfl,
      ImageTrials.d.represented ground ImageTrials.reg 0 6 ((eventIff 0 6).mpr rfl)⟩,
    fun no => (no rfl).elim⟩
  spectator := 1
  performance := 2
  names := (audience true).names
  refers := rfl
  distinct := by decide
  feeling := 4
  impact := 6
  start := 1
  date := 1
  excludes := ImageTests.quiet
  other := (audience true).other
  hit := (audience true).hit
  partner := (audience true).partner
  later := Nat.le_refl _
  clear := (audience true).clear
  unopposed := (audience true).unopposed
  cover := fun lt => (Nat.lt_irrefl _ lt).elim
  detect := fun lt => (Nat.lt_irrefl _ lt).elim
  bodies n := constitution (n == 3) lo hi
  pictured := constitution false lo hi
  mark := marks 5
  inhibit := openAll
  like := ⟨matchRules true false _ _,matchRules false true _ _⟩
  safe := by
    intro k _
    have checked : (audience true).own.tests k := by
      cases k
      · exact ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
      exact ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inr rfl⟩
    exact (audience true).safe k checked
  neutral _ _ _ := id

def translate (n : Nat) := if n = 9 then 8 else if n = 8 then 9 else n

def report (lo hi : Nat) : ReturnedJoy.Report Bool (audience true) where
  heard := hearing lo hi
  people := id
  self := rfl
  beloved := rfl
  deed := (9 : Nat)
  date := 0
  registered := (eventIff 1 9).mpr rfl
  prior := Nat.zero_lt_one
  view := view
  dates := DispositionTests.agrees 3 (by decide)
  back := back
  past := rfl
  retain := fun v same => congrArg (fun w => view.atLevel 1 (back w)) ((view.same 1 _ _).mp same)
  code := translate
  onto := by intro x; exact ⟨translate x,by unfold translate; grind⟩

end

theorem origin (lo hi) : (report lo hi).start = lo := by
  change (movements false lo hi).state (fun _ => False) = lo
  simp [movements]

theorem endAt (lo hi) : (report lo hi).finish = hi := by
  have present : FellowFeelingTests.picture 5 false := .self _
  change (movements false lo hi).state (FellowFeelingTests.picture 5) = hi
  simp only [movements,present,ite_true]

theorem happy (lo hi) (less : lo < hi) : seeks (report lo hi).heard.depicted := by
  apply ((report lo hi).heard.pictured.body.direction _).1.mpr
  change (report lo hi).start < (report lo hi).finish
  rwa [origin,endAt]

open HelpfulImageTests PreservingLoveTests

theorem down : control (day 2) (day 0) account panel 4 := by
  intro _ a check _
  refine ⟨(),?_,?_⟩
  all_goals
    intro z ne
    rcases check with rfl|rfl <;>
      simp [day,HelpfulImage.atTime,d,ideas,account,acts,stage] at ne ⊢ <;>
      grind [live]

theorem startOne : Capacity (bodily (day 0) account panel) 1 := by
  refine CapacityTests.single 5 ((actionIff _ _).mpr ⟨.inl rfl,rfl,by decide⟩) ?_
  intro e hit
  obtain ⟨rfl|rfl,on⟩ := (actionIff _ _).mp hit
  · rfl
  simp [live,stage] at on

theorem finishTwo : Capacity (bodily (day 2) account panel) 2 := by
  apply (listCapacity _ _).mp
  refine ⟨fun j => j.val+5,fun _ _ eq => Fin.ext (Nat.add_right_cancel eq),?_⟩
  intro e
  rw [actionIff]
  constructor
  · rintro ⟨rfl|rfl,_⟩
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  rintro ⟨j,rfl⟩
  have alt : j.val + 5 = 5 ∨ j.val + 5 = 6 := by omega
  dsimp only
  rcases alt with eq|eq <;> rw [eq] <;> simp [panel,stage,live]

/-- A single performance and two possible reports. The increase
can also be tested on the very exercises of the giver's attempt. -/
theorem twoReturns :
    bond.attends ∧ (report 0 1).returned plan 4 (tag true 4) ∧
    (report 0 2).returned plan 4 (tag true 4) ∧
    (report 0 1).pleased plan 4 ∧ (report 0 2).pleased plan 4 ∧
    (report 0 1).heard.depicted.joy < (report 0 2).heard.depicted.joy ∧
    (report 0 1).glory plan 4 < (report 0 2).glory plan 4 ∧
    moreWays (mind 0) (mind 2) := by
  have before : account.exerts (d.date (claim true).base) 14 (ideas.idea 6) ↔
      (audience true).own.body.available (fun _ => False) (2 : Nat) := by
    refine iff_of_false ?_ ?_
    · simp [account,acts,claim,d,stage,ideas,live,pattern]
    intro hit
    obtain ⟨_,_,law,on,_⟩ := ((audience true).own.realizes _ _).mp hit
    exact on false (law.2.1.symm ▸ (show FellowFeelingTests.pos true false from ⟨rfl,rfl⟩))
  have link := ApprovalEffortTests.alternateRoute.2.1.2.trans
    (and_iff_right (bond.attention originalLove replay).2).symm
  have matched : (report 0 1).comparable (report 0 2) :=
    ⟨(origin 0 1).trans (origin 0 2).symm,rfl,rfl⟩
  obtain ⟨attend,v,started,_,_,_,one,two,mine,also,rank,physical⟩ :=
    III.p34 (audience true) bond (claim true) plan ground reg originalLove replay
      (regard true) (ApprovalEffortTests.only true) before link (.inr rfl)
      ApprovalEffortTests.path (ApprovalEffortTests.sole true) (PromotingActionTests.ready true)
      (tag true) (fun _ _ => rfl) (report 0 1) (report 0 2) (fun _ _ => ⟨rfl,rfl⟩)
      (happy _ _ (by decide)) (happy _ _ (by decide)) matched
  have id : v = 4 := started.1
  subst v
  have better := ((report 0 1).order (report 0 2) matched (happy _ _ (by decide))).1.mpr
    (by rw [endAt,endAt]; decide)
  have lift := rank.mp better
  exact ⟨attend,one,two,mine,also,better,lift,(physical 0 2 (power 0) (power 2)
    (HelpfulImageTests.isolated 2 (by decide)) down (by rw [endAt]; exact startOne)
    (by rw [endAt]; exact finishTwo)).mp lift⟩

/-- The same approval and signs. Count movements from two to
three versus zero to two. On the giver's fixed scale the first
step is worth four. On the recipient's it is worth one. -/
theorem reversal :
    let s := report 2 3
    let t := report 0 2
    s.returned plan 4 (tag true 4) ∧ t.returned plan 4 (tag true 4) ∧
    s.pleased plan 4 ∧ t.pleased plan 4 ∧
    s.heard.pictured.body.a.mental = t.heard.pictured.body.a.mental ∧
    s.heard.own.body.a.mental = t.heard.own.body.a.mental ∧
    s.heard.depicted.joy < t.heard.depicted.joy ∧ t.glory plan 4 < s.glory plan 4 := by
  intro s t
  have active := (PromotingActionTests.settings true).2.1
  obtain ⟨yes,mine⟩ := s.shared plan 4 active rfl (tag true 4) rfl (happy _ _ (by decide))
  obtain ⟨other,theirs⟩ := t.shared plan 4 active rfl (tag true 4) rfl (happy _ _ (by decide))
  refine ⟨yes,other,mine,theirs,rfl,rfl,?_⟩
  simp only [Report.glory,mine,theirs,ite_true,s.amounts.1,t.amounts.1,s.amounts.2,t.amounts.2]
  dsimp only [s,t]
  rw [origin,origin,endAt,endAt]
  change scale false 3 - scale false 2 < scale false 2 - scale false 0 ∧
    scale true 2 - scale true 0 < scale true 3 - scale true 2
  decide

end
end Ethica.Proofs.III.ReturnedJoyTests
