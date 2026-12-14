import Ethica.Proofs.ImitationTests
import Ethica.Proofs.Echo

namespace Ethica.Proofs.III.EchoTests

open V PartIII Affect ImitationTests I I.Witness CapacityTests

noncomputable section

/-- Two marks are needed to open or close one possibility. -/
def joint (b : Bool) : Disposition Bool where
  State := Bool
  a := scales
  state s := (body b).state (fun _ => s true ∧ s false)
  fixed := (body b).fixed

def display (b : Bool) : Display where
  Cue := Bool
  own := joint b
  depicted := joint b
  viewer := observer
  sameBody := (sample b).sameBody
  other := (3 : Nat)
  external := (sample b).external
  event := (2 : Nat)
  occurs := (sample b).occurs
  affects := (sample b).affects
  physical := (sample b).physical
  contact := (sample b).contact
  record := (sample b).record
  excluded := (sample b).excluded
  time := 0
  entry := (sample b).entry
  clear := (sample b).clear
  mark c := if c then .inl (3 : Nat) else .inr (2 : Nat)
  inhibited _ := False

variable (b live : Bool)

theorem shownBoth (c : (display b).Cue) : (display b).shown c := by
  change Bool at c
  cases c
  · exact ⟨(3 : Nat),Involves.self _,Or.inr rfl⟩
  · exact Involves.self _

def both : Rehearsal where
  toDisplay := display b
  alike := fun s => matchesBody b (fun _ => s true ∧ s false)
  accurate c _ := shownBoth b c
  openMarks _ _ := id

theorem change (s : Bool → Prop) (hit : s true ∧ s false) :
    (joint b).change s = value b := by
  simp only [Disposition.change,joint,body,hit,ite_false,false_and]
  cases b <;> rfl

theorem incoming :
    (withCauses (both b).observed (· = (0 : Nat))).attachment 0 b () := by
  apply (withCausesIff _ _ _ _).mpr
  have eq := change b (both b).shown ⟨shownBoth b true,shownBoth b false⟩
  change (if b then 0 < ((joint b).change _).joy else 0 < ((joint b).change _).pain) ∧ _
  rw [eq]
  cases b <;> exact ⟨Nat.zero_lt_one,rfl⟩

theorem imitated : if b then 0 < (both b).response.joy else 0 < (both b).response.pain := by
  have copy := imitationDisplay (both b).toDisplay (both b).alike (both b).accurate (both b).openMarks
  have felt := ((withCausesIff _ _ _ b).mp (incoming b)).1
  cases b
  · exact copy.2.2.2.mpr felt
  · exact copy.2.2.1.mpr felt

/-- The viewer has paired person 2 with the first mark and person
3 with the second. Person 1 may also be present in their own right. -/
def reports : Testimony (both b) (0 : Nat) 1 where
  different := Nat.zero_ne_one
  now := 2
  acted _ := False
  explains _ _ := False
  direct _ := live = true
  memory t item := match item with
    | .inl x => x = t + 2
    | .inr c => t = if (show Bool from c) then 0 else 1

theorem innocent : (reports b live).unearned := by
  rintro _ _ ⟨_,_,absurd,_⟩
  exact absurd

theorem marks (xs : List Nat) (c : Bool) :
    (reports b live).input xs c ↔ (1 ∈ xs ∧ live = true) ∨ (if c then 2 else 3) ∈ xs := by
  let r := reports b live
  have shown : (both b).shown c := shownBoth b c
  have hit : (both b).received c :=
    ((both b).toDisplay.intact (both b).accurate).mpr (both b).openMarks ▸ shown
  constructor
  · rintro ⟨_,_,x,mem,given⟩
    rcases (r.supplied x c).mp given with ⟨rfl,yes,_⟩|⟨_,t,_,eq,time⟩
    · exact Or.inl ⟨mem,yes⟩
    · change x = t + 2 at eq
      change t = if c then 0 else 1 at time
      subst x t
      cases c <;> exact Or.inr mem
  · intro one
    refine ⟨hit,innocent _ _ c shown,?_⟩
    rcases one with ⟨mem,visible⟩|mem
    · exact ⟨1,mem,Or.inl ⟨rfl,visible,shown⟩⟩
    · refine ⟨_,mem,(r.supplied _ _).mpr (Or.inr ?_)⟩
      cases c
      · exact ⟨by decide,1,by change _ < 2; decide,rfl,rfl⟩
      · exact ⟨by decide,0,by change _ < 2; decide,rfl,rfl⟩

theorem repeatsBoth (r : Testimony (both b) (0 : Nat) 1) (xs : List Nat) :
    r.repeats xs ↔ r.input xs true ∧ r.input xs false := by
  constructor
  · rintro ⟨a,_,yes⟩
    apply Classical.byContradiction
    intro missing
    have zero : (joint b).change (r.input xs) = ⟨0,0⟩ := by
      simp [Disposition.change,joint,body,missing]
    change approves a ((joint b).change (r.input xs)) at yes
    rw [zero] at yes
    cases a <;> simp [approves,seeks,avoids] at yes
  · intro hit
    have felt := imitated b
    refine ⟨b,?_,?_⟩
    · cases b
      · exact ((both false).own.direction _).2.2.2.mp felt
      · exact ((both true).own.direction _).2.2.1.mp felt
    · change approves b ((joint b).change (r.input xs))
      rw [change b _ hit]
      cases b <;> exact Nat.zero_lt_one

theorem enough (xs : List Nat) :
    (reports b live).repeats xs ↔ (1 ∈ xs ∧ live = true) ∨ (2 ∈ xs ∧ 3 ∈ xs) := by
  let r := reports b live
  have rule := repeatsBoth b r xs
  rw [rule,marks,marks]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  exact or_and_left.symm

/-- Each messenger is insufficient alone. Together they replace
the speaker. When directly seen, the speaker still receives credit. -/
theorem twoMessengers :
    let r := reports b true
    let reply := withCauses (both b).response r.names
    r.unearned ∧ r.immediate ∧ r.alternative ∧ ¬ soleSource r.names 1 ∧
    (∀ x, x ≠ 1 → ¬ r.repeats [x]) ∧
    reply.attachment 1 b () ∧ reply.attachment 2 b () ∧ reply.attachment 3 b () := by
  intro r reply
  have alt : r.alternative := r.alternatives.mpr
    ⟨[2,3],by decide,(enough b true _).mpr (by simp)⟩
  have seen : r.immediate := fun _ _ => rfl
  obtain ⟨_,back,only,_⟩ := r.exchange b _ (incoming b) (r.directView seen) (innocent _ _)
  have add (x : Nat) (named : r.names x) : reply.attachment x b () :=
    (withCausesIff _ _ _ _).mpr ⟨((withCausesIff _ _ _ _).mp back).1,named⟩
  refine ⟨innocent _ _,seen,alt,fun unique => only.mp unique alt,?_,back,add 2 ?_,add 3 ?_⟩
  · intro x diff
    rw [enough]
    simp only [List.mem_singleton]
    omega
  · exact ⟨[3],by rw [enough]; decide,(enough b true _).mpr (by decide)⟩
  · exact ⟨[2],by rw [enough]; decide,(enough b true _).mpr (by decide)⟩

/-- Keep the same imagined attitude and the same imitated change.
Only the two messengers now supply its signs. -/
theorem hearsay :
    let r := reports b false
    let reply := withCauses (both b).response r.names
    (withCauses (both b).observed (· = (0 : Nat))).attachment 0 b () ∧
    r.unearned ∧ ¬ r.immediate ∧ r.alternative ∧
    reply.attachment 2 b () ∧ reply.attachment 3 b () ∧ ¬ reply.attachment 1 b () := by
  intro r reply
  have felt := imitated b
  have add (x : Nat) (named : r.names x) : reply.attachment x b () :=
    (withCausesIff _ _ _ _).mpr ⟨felt,named⟩
  refine ⟨incoming b,innocent _ _,fun h => Bool.false_ne_true (h true (shownBoth b true)),
    r.alternatives.mpr ⟨[2,3],by decide,(enough b false _).mpr (by decide)⟩,
    add 2 ?_,add 3 ?_,?_⟩
  · exact ⟨[3],by rw [enough]; decide,(enough b false _).mpr (by decide)⟩
  · exact ⟨[2],by rw [enough]; decide,(enough b false _).mpr (by decide)⟩
  · intro back
    obtain ⟨xs,no,yes⟩ := ((withCausesIff _ _ _ _).mp back).2
    apply no
    rw [enough] at yes ⊢
    simpa using yes

/-- A prior encounter pairs the other person with both marks.
No direct sign is needed now. Recalling a deed that explains
one of them makes the pair insufficient under the screening rule. -/
def later (deed : Bool) : Testimony (both b) (0 : Nat) 1 where
  different := Nat.zero_ne_one
  now := 1
  acted _ := deed = true
  explains _ c := c = true
  direct _ := False
  memory t item := t = 0 ∧ (item = .inl 1 ∨ ∃ c, item = .inr c)

theorem recalled :
    let r := later b false
    let s := later b true
    let response := (both b).response
    ¬ r.immediate ∧ r.presented ∧ r.unearned ∧
    (withCauses response r.names).attachment 1 b () ∧
    s.presented ∧ ¬ s.unearned ∧ ¬ (withCauses response s.names).attachment 1 b () := by
  intro r s response
  have access (deed : Bool) : (later b deed).presented := fun c _ =>
    Or.inr ⟨0,Nat.zero_lt_one,⟨rfl,Or.inl rfl⟩,rfl,Or.inr ⟨c,rfl⟩⟩
  have no : r.unearned := by
    rintro _ _ ⟨_,_,acted,_⟩
    exact Bool.false_ne_true acted
  have deed : s.earned true := ⟨0,Nat.zero_lt_one,rfl,rfl⟩
  refine ⟨fun h => h true (shownBoth b true),access _,no,
    (r.exchange b _ (incoming b) (access _) no).2.1,access _,
    fun h => h true (shownBoth b true) deed,?_⟩
  intro back
  obtain ⟨xs,_,a,_,yes⟩ := ((withCausesIff _ _ _ _).mp back).2
  have missing : ¬ (s.input (1::xs) true ∧ s.input (1::xs) false) := fun h => h.1.2.1 deed
  have zero : (joint b).change (s.input (1::xs)) = ⟨0,0⟩ := by
    simp [Disposition.change,joint,body,missing]
  change approves a ((joint b).change (s.input (1::xs))) at yes
  rw [zero] at yes
  cases a <;> simp [approves,seeks,avoids] at yes

/-- The sender can still make a difference when they supply only
one mark. Without full restoration, even indispensability can
coexist with shared credit. -/
def divided : Testimony (both b) (0 : Nat) 1 :=
  { reports b false with
    direct c := c = true
    memory t item := t = 0 ∧ (item = .inl 2 ∨ item = .inr false) }

theorem splitSigns (xs : List Nat) :
    (divided b).repeats xs ↔ 1 ∈ xs ∧ 2 ∈ xs := by
  let r := divided b
  have seen (c : Bool) : (both b).received c := by
    rw [((both b).toDisplay.intact (both b).accurate).mpr (both b).openMarks]
    exact shownBoth b c
  have one : r.input xs true ↔ 1 ∈ xs := by
    constructor
    · rintro ⟨_,_,x,mem,given⟩
      rcases (r.supplied x true).mp given with h|⟨_,t,_,_,_,eq⟩
      · exact h.1 ▸ mem
      · rcases eq with eq|eq <;> cases eq
    · intro mem
      exact ⟨seen _,innocent b false true (shownBoth _ _),1,mem,Or.inl ⟨rfl,rfl,shownBoth _ _⟩⟩
  have two : r.input xs false ↔ 2 ∈ xs := by
    constructor
    · rintro ⟨_,_,x,mem,given⟩
      rcases (r.supplied x false).mp given with h|⟨_,t,_,⟨_,eq⟩,_⟩
      · exact (Bool.false_ne_true h.2.1).elim
      · rcases eq with eq|eq
        · exact Sum.inl.inj eq ▸ mem
        · contradiction
    · intro mem
      exact ⟨seen _,innocent b false false (shownBoth _ _),2,mem,(r.supplied _ _).mpr
        (Or.inr ⟨by decide,0,by change 0 < 2; decide,⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩)⟩
  rw [← one,← two]
  exact repeatsBoth b r xs

theorem sharedNeed :
    let r := divided b
    let reply := withCauses (both b).response r.names
    r.unearned ∧ ¬ r.presented ∧ ¬ r.alternative ∧
      reply.attachment 1 b () ∧ reply.attachment 2 b () := by
  intro r reply
  have named (x : Nat) (h : r.names x) : reply.attachment x b () :=
    (withCausesIff _ _ _ _).mpr
      ⟨imitated b,h⟩
  refine ⟨innocent b false,?_,?_,named 1 ?_,named 2 ?_⟩
  · intro yes
    have eq := r.exactInput.mpr ⟨yes,innocent b false⟩
    have yes : r.repeats [1] := by
      rw [repeatsBoth,eq,((both b).toDisplay.intact (both b).accurate).mpr (both b).openMarks]
      exact ⟨shownBoth b true,shownBoth b false⟩
    exact (by decide : ¬ (2 ∈ [1])) ((splitSigns b _).mp yes).2
  · intro alt
    obtain ⟨xs,no,yes⟩ := r.alternatives.mp alt
    exact no ((splitSigns b xs).mp yes).1
  · exact ⟨[2],by rw [splitSigns]; decide,(splitSigns b _).mpr (by decide)⟩
  · exact ⟨[1],by rw [splitSigns]; decide,(splitSigns b _).mpr (by decide)⟩

def priorEncounter : Encounter Nat Unit where
  seen t x := (t = 0 ∧ x = 2) ∨ (t = 1 ∧ x = 0)
  feature x _ := x = 2 ∨ x = 0
  felt t a := t = 0 ∧ a = (sample b).observed
  credits t x a := t = 1 ∧ x = 0 ∧ ∃ s, s < t ∧ s = 0 ∧ a = (sample b).observed

theorem stranger :
    let d := sample b
    let r := Testimony.alone d Nat.zero_ne_one
    let e := priorEncounter b
    r.unearned ∧ ¬ r.alternative ∧ (if b then e.love 1 0 else e.hate 1 0) ∧
    (withCauses d.response r.names).attachment 1 b () := by
  intro d r e
  have fresh : ∀ s, s < r.now → ¬ e.seen s 0 := by
    intro s prior
    change s < 1 at prior
    rintro (⟨_,eq⟩|⟨eq,_⟩) <;> omega
  have sign : approves b d.observed := by
    rw [sampleObserved]
    cases b <;> exact Nat.zero_lt_one
  have scene := fromResemblance r (fun _ _ => Or.inl trivial) e b (first := 2) (t := 0)
    (f := ()) Nat.zero_lt_one (Or.inl ⟨rfl,rfl⟩) ⟨rfl,rfl⟩ ⟨Or.inl rfl,Or.inr rfl⟩
    fresh (fun _ no => no.elim) (fun _ => ⟨rfl,rfl,0,Nat.zero_lt_one,rfl,rfl⟩) sign
  exact ⟨scene.2.1,Testimony.noSubstitute _,scene.2.2.1,scene.2.2.2.2⟩

end
end Ethica.Proofs.III.EchoTests
