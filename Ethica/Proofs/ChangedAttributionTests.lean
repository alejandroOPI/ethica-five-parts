import Ethica.Proofs.ChangedAttribution
import Ethica.Proofs.ThirdPartyCauseTests

namespace Ethica.Proofs.III.ChangedAttributionTests
open SharedTransition ThirdPartyCause ThirdPartyCauseTests ChangedAttribution
  SharedTransitionTests

/-- Two passages use the same intervention pattern. Each musician
adds one exercise to the pianist's repertoire, or in the other
experiment costs the pianist one exercise. The viewer uses the
actual thought 16 from III.19 at both levels. -/
def repertoire (up : Bool) (s : Bool × Bool) := if up then level s else 2 - level s

def music (up : Bool) : Series Nat Bool (Bool × Bool) Nat Bool where
  p := duet
  scene _ := (true,true)
  count := repertoire up
  tests := [1,2]
  mind := PreservingLoveTests.mind
  token := 16
  image := image
  n := 2
  l := 4
  yes := yes
  no := no
  change := change
  options s := options (repertoire up s)
  trial s := read (repertoire up s)
  size _ := size _
  reports _ := graded _ (size _)

private theorem resolvedTwo (a b : Nat) (la : a ≤ 2) (lb : b ≤ 2) :
    separates [1,2] a b := by
  constructor
  · intro lt
    exact ⟨b,by simp; omega,lt,Nat.le_refl b⟩
  · intro lt
    exact ⟨a,by simp; omega,lt,Nat.le_refl a⟩

theorem works (up actor : Bool) : (music up).effective actor up := by
  have small (s : Bool × Bool) : repertoire up s ≤ 2 := by
    rcases s with ⟨_|_,_|_⟩ <;> cases up <;> decide
  intro v acts
  refine ⟨?_,resolvedTwo _ _ (small _) (small _),resolvedTwo _ _ (small _) (small _)⟩
  rcases v with ⟨_|_,_|_⟩ <;> cases up <;> cases actor <;>
    simp [music,duet,Picture.depicts,turns,repertoire,level] at *

def first (_ : Bool) (s : Bool × Bool) := s.1
def later (keep : Bool → Bool) (t : Bool) (s : Bool × Bool) :=
  (if keep t then s.1 else true,s.2)

theorem soloist (up t : Bool) : (music up).identifies first true t :=
  fun _ same => Eq.symm same

theorem partner (up : Bool) (keep : Bool → Bool) (t : Bool) :
    (music up).identifies (later keep) false t :=
  fun _ same => (congrArg Prod.snd same).symm

theorem omitted (up : Bool) (keep : Bool → Bool) (t : Bool) :
    (music up).omission (later keep) true t ↔ keep t = false := by
  cases eq : keep t
  · exact iff_of_true ⟨(false,true),by simp [later,eq,music],Bool.false_ne_true⟩ rfl
  ·
    refine iff_of_false ?_ (by decide)
    rintro ⟨v,same,absent⟩
    have kept := congrArg Prod.fst same
    exact absent (by simpa [later,eq,music,duet] using kept.symm)

/-- The second musician is genuinely new to the account. A
description of both interventions preserves the entire attachment
to the first musician, down to every weighted sum. -/
theorem added (up : Bool) :
    let c := (music up).view first
    let d := (music up).view (later (fun _ => true))
    (∀ t, c.attachment true up t ∧ ¬ c.attachment false up t ∧
      d.attachment true up t ∧ d.attachment false up t) ∧
    ∀ weight ts, amount weight (c.attachment true up) ts =
      amount weight (d.attachment true up) ts := by
  intro c d
  have result := III.changedAttribution (music up) first (later (fun _ => true))
    (by decide : false ≠ true) (works _ _) (works _ _) (soloist up) (partner _ _)
  have all (t) := (music up).refineView first (later (fun _ => true))
    (fun _ _ same => congrArg Prod.fst same) t (result.1 t).1
  refine ⟨fun t => ⟨(result.1 t).1,?_,all t,(result.1 t).2⟩,?_⟩
  · intro credit
    have no := ((music up).identified first t (works up false)).mp credit (true,false) rfl
    exact Bool.false_ne_true no
  intro weight ts
  have same : c.attachment true up = d.attachment true up :=
    funext fun t => propext (iff_of_true (result.1 t).1 (all t))
  rw [same]

theorem replacedOne (up : Bool) :
    let c := (music up).view first
    let d := (music up).view (later id)
    d.attachment true up true ∧ ¬ d.attachment true up false ∧
    (∀ t, d.attachment false up t) ∧
    properPart (d.attachment true up) (c.attachment true up) ∧
    ∀ weight, amount weight (d.attachment true up) [true,false] <
      amount weight (c.attachment true up) [true,false] ↔ 0 < weight false := by
  intro c d
  obtain ⟨all,now,_,part,_,balance⟩ := III.changedAttribution (music up) first (later id)
    (by decide : false ≠ true) (works _ _) (works _ _) (soloist up) (partner _ _)
  have lost := (omitted up id false).mpr rfl
  refine ⟨(now true).mpr (fun no => Bool.false_ne_true ((omitted up id true).mp no).symm),
    fun yes => (now false).mp yes lost,fun t => (all t).2,part.mpr ⟨_,lost⟩,?_⟩
  intro weight
  exact (balance weight [true,false]).2.trans
    ⟨fun ⟨t,_,miss,pos⟩ => (show t = false from (omitted _ _ _).mp miss) ▸ pos,
      fun pos => ⟨false,by simp,lost,pos⟩⟩

theorem replacedAll (up : Bool) :
    let d := (music up).view (later (fun _ => false))
    (∀ t, d.attachment false up t) ∧ ¬ ∃ t, d.attachment true up t := by
  intro d
  obtain ⟨all,_,gone,_⟩ := III.changedAttribution (music up) first (later (fun _ => false))
    (by decide : false ≠ true) (works _ _) (works _ _) (soloist up) (partner _ _)
  exact ⟨fun t => (all t).2,gone.mpr fun t => (omitted _ _ _).mpr rfl⟩

def sole (up : Bool) : Division ((music up).view first) up where
  units _ := [true,true]
  support t _ actor := by
    obtain ⟨credit,no,_⟩ := (added up).1 t
    cases actor
    · exact iff_of_false (by decide) (fun cause =>
        no ((V.Context.attachmentIff _ _ _ _).mpr
          ⟨((V.Context.attachmentIff _ _ _ _).mp credit).1,cause⟩))
    exact iff_of_true (by decide) ((V.Context.attachmentIff _ _ _ _).mp credit).2

def splitCredit (up grow : Bool) :
    Division ((music up).view (later (fun _ => true))) up where
  units _ := if grow then [true,true,false] else [true,false]
  support t _ actor := by
    obtain ⟨_,_,left,right⟩ := (added up).1 t
    have credit : ((music up).view (later (fun _ => true))).attachment actor up t := by
      cases actor
      · exact right
      exact left
    exact iff_of_true (by cases grow <;> cases actor <;> decide)
      ((V.Context.attachmentIff _ _ _ _).mp credit).2

/-- Both actors remain identified on both passages. If the new
musician receives an extra unit instead of one of the two original
units, the first musician's strength stays exactly the same. -/
theorem budgets (up : Bool) :
    let ts := [true,false]
    (splitCredit up false).strength true ts < (sole up).strength true ts ∧
      (splitCredit up true).strength true ts = (sole up).strength true ts := by
  intro ts
  have same (t) :
      ((music up).view (later (fun _ => true))).feeling up t ↔
      ((music up).view first).feeling up t := by cases up <;> exact Iff.rfl
  have fixed : (splitCredit up false).total ts = (sole up).total ts := by
    unfold Division.total
    rw [funext fun t => propext (same t)]
    rfl
  have only (t z) (ne : z ≠ true) : (music up).omission first z t := by
    cases z
    · exact ⟨(true,false),rfl,Bool.false_ne_true⟩
    contradiction
  refine ⟨((music up).shares (sole up) (splitCredit up false) (by decide : false ≠ true)
    only (works up false) (ts := ts) (t := true) (by decide) (partner up _ _) fixed).2,?_⟩
  have eq : ((music up).view (later (fun _ => true))).attachment true up =
      ((music up).view first).attachment true up := funext fun t =>
    propext (iff_of_true ((added up).1 t).2.2.1 ((added up).1 t).1)
  unfold Division.strength
  rw [eq]
  rfl

end Ethica.Proofs.III.ChangedAttributionTests
