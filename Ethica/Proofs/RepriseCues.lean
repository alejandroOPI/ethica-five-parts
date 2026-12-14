import Ethica.Proofs.RepriseTests

namespace Ethica.Proofs.III.RepriseTests

open EndeavourTests

/-- The first room suffices to distinguish the two performances
even though the piece alone is ambiguous. -/
theorem roomCue :
    let e := concert room later true false
    ¬ e.again.intends e room ∧ e.available 0 [1] ∧ (e.usingCues [1]).exactly e room := by
  intro e
  have seen : e.available 0 [1] := by
    intro x mem
    have eq := List.mem_singleton.mp mem
    subst x
    exact ⟨Nat.le_refl _,anotherRoom.2.1⟩
  refine ⟨anotherRoom.2.2.2,seen,anotherRoom.1.1,good.event,⟨⟨rfl,rfl⟩,.edge good.causes.1⟩,
    ⟨0,⟨(by decide : 0 < 2),(first (s := room) (t := later) (happy := true)
      (stop := false) (Nat.zero_le _)).2.1⟩,fun x mem => (seen x mem).1⟩,?_⟩
  intro j matchDay
  have before : j < 2 := matchDay.1.1
  have key : e.seen j 1 := matchDay.2 1 (by simp)
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rfl
  · exact ((by decide : ¬ (1 = 0 ∨ 1 = 2)) key).elim

theorem noPositiveCue :
    let e := concert room allNotes true false
    e.again.intends e room ∧ ¬ ∃ xs, e.available 0 xs ∧ (e.usingCues xs).exactly e room := by
  intro e
  refine ⟨additionalGuest.1,?_⟩
  rintro ⟨xs,_,_,_,_,_,all⟩
  have next : e.delighted 1 := ⟨trivial,rfl,Nat.zero_lt_one⟩
  have eq : e.seen 1 = room := all 1 ⟨⟨(by decide : 1 < 2),next⟩,fun _ _ => trivial⟩
  have extra : e.seen 1 2 := trivial
  rw [eq] at extra
  exact (by decide : ¬ 2 ≤ 1) extra

theorem guestTest :
    let e := concert room allNotes true false
    ¬ (∃ xs, e.available 0 xs ∧ (e.usingCues xs).exactly e room) ∧
    e.details 2 ∧ (e.answers 0 [2]).exactly e room := by
  intro e
  have zero : e.first 0 := first (Nat.zero_le _)
  have mem : e.remembers := memory trivial trivial
  have effort := additionalGuest.1.1
  refine ⟨noPositiveCue.2,(e.detailsIff 2).mpr ⟨mem,1,(by decide : 1 < 2),trivial,trivial⟩,
    effort,good.event,⟨⟨rfl,rfl⟩,.edge good.causes.1⟩,⟨0,⟨zero.1,zero.2.1⟩,fun _ _ => Iff.rfl⟩,?_⟩
  intro j h
  have before : j < 2 := h.1.1
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · rfl
  · exact ((by decide : ¬ 2 ≤ 1) ((h.2 2 (by simp)).mp trivial)).elim

/-- The operation's input here is the undated collection of
recalled things and the responses to every selection of them. -/
def content (e : Reprise good Nat) := (e.details,e.revives)

noncomputable abbrev a := concert room later true false
noncomputable abbrev b := concert later room true false

theorem sameRecall : content a = content b := by
  have left : a.remembers := memory (Or.inl rfl) (Or.inr rfl)
  have right : b.remembers :=
    II.memoryReport (cue := 2) (t := 0) (by decide : 0 < 2) ⟨Or.inr rfl,Or.inl rfl⟩ (.contact rfl)
  have swap (e f : Reprise good Nat) (before : e.now = 2) (after : f.now = 2)
      (firstDay : e.seen 0 = f.seen 1) (secondDay : e.seen 1 = f.seen 0) (x : Nat)
      (h : ∃ t, t < e.now ∧ e.seen t 0 ∧ e.seen t x) :
      ∃ t, t < f.now ∧ f.seen t 0 ∧ f.seen t x := by
    obtain ⟨t,lt,pair⟩ := h
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact ⟨1,by omega,firstDay ▸ pair⟩
    · exact ⟨0,by omega,secondDay ▸ pair⟩
  have same : a.details = b.details := by
    funext x
    apply propext
    rw [a.detailsIff,b.detailsIff,and_iff_right left,and_iff_right right]
    exact ⟨swap a b rfl rfl rfl rfl x,swap b a rfl rfl rfl rfl x⟩
  refine Prod.ext same ?_
  change a.revives = b.revives
  funext g pair
  apply propext
  rw [a.association,b.association,same]
  constructor
  · rintro ⟨x,t,h,d,lt,hit⟩
    change t < 2 at lt
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact ⟨x,1,h,d,(by decide : 1 < 2),hit⟩
    · exact ⟨x,0,h,d,(by decide : 0 < 2),hit⟩
  · rintro ⟨x,t,h,d,lt,hit⟩
    change t < 2 at lt
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact ⟨x,1,h,d,(by decide : 1 < 2),hit⟩
    · exact ⟨x,0,h,d,(by decide : 0 < 2),hit⟩

theorem undated :
    a.first 0 ∧ b.first 0 ∧ content a = content b ∧
    ¬ ∃ read : ((Nat → Prop) × ((Nat → Prop) → Choice × PartIII.Affect → Prop)) →
      Nat → Prop, read (content a) = a.seen 0 ∧ read (content b) = b.seen 0 := by
  refine ⟨first (Nat.zero_le _),first (Or.inl rfl),sameRecall,?_⟩
  rintro ⟨read,left,right⟩
  have eq := left.symm.trans ((congrArg read sameRecall).trans right)
  have here : a.seen 0 1 := Nat.le_refl _
  rw [eq] at here
  exact (by decide : ¬ (1 = 0 ∨ 1 = 2)) here

open Classical in
/-- Day zero has all k details. Performance j omits just detail j.
The final reminder presents only the piece (feature zero). -/
noncomputable def series (k : Nat) : Reprise good Nat where
  seen j x := x ≤ k ∧ (x = 0 ∨ j ≤ k ∧ x ≠ j)
  excluded _ _ := True
  item := 0
  credited _ x := x = 0
  state _ := (true,false)
  now := k+1
  picture g := (if ∃ x, g x ∧ (x ≤ k ∧ (x = 0 ∨ 0 ≤ k ∧ x ≠ 0)) then !false else false,true)
  different _ eq := Bool.false_ne_true (congrArg Prod.snd eq.symm)
  blocked _ _ := False

theorem performances (k j : Nat) : (series k).delighted j :=
  ⟨⟨Nat.zero_le _,Or.inl rfl⟩,rfl,Nat.zero_lt_one⟩

theorem sharp (k : Nat) :
    let e := series k
    e.first 0 ∧ e.remembers ∧
    (∃ xs : List Nat, xs.length = k ∧ e.available 0 xs ∧
      (e.usingCues xs).exactly e (e.seen 0)) ∧
    ∀ xs : List Nat, e.available 0 xs → (e.usingCues xs).intends e (e.seen 0) →
      k ≤ xs.length := by
  intro e
  have zero : e.first 0 :=
    ⟨Nat.succ_pos k,performances k 0,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  have mem : e.remembers :=
    II.memoryReport (cue := 0) zero.1 ⟨zero.2.1.1,zero.2.1.1⟩ (.contact (performances k (k+1)).1)
  have law : ∀ j, e.first j → ∀ g, (∀ x, g x → e.seen j x) → e.replay g := by
    intro j firstDay
    have eq := sameDate firstDay zero
    subst j
    exact oneChange e zero mem rfl false (fun _ _ => iff_of_false id Bool.false_ne_true)
      (fun _ => rfl)
  obtain ⟨j,past,_,_,_,_,⟨xs,bound,seen,aim⟩,_⟩ := recalledScene e ⟨0,zero.1,zero.2.1⟩ mem law
    (fun _ _ _ _ _ _ _ => id)
  have date := sameDate past zero
  subst j
  have lower (ys : List Nat) (known : e.available 0 ys)
      (attempt : (e.usingCues ys).intends e (e.seen 0)) : k ≤ ys.length := by
    have sub : List.range' 1 k ⊆ ys := by
      intro x h
      obtain ⟨i,lt,which⟩ := List.mem_range'.mp h
      have pos : 0 < x := by omega
      have time : x < k+1 := by omega
      apply Classical.byContradiction
      intro missed
      obtain ⟨_,u,_,_,all⟩ := attempt
      have result := all x ⟨⟨time,performances k x⟩,fun y member =>
        ⟨(known y member).1.1,Or.inr ⟨Nat.le_of_lt_succ time,fun same => missed (same ▸ member)⟩⟩⟩
      have fails : e.seen x x := result x ⟨Nat.le_of_lt_succ time,Or.inr ⟨Nat.zero_le _,Nat.ne_of_gt pos⟩⟩
      exact (fails.2.resolve_left (Nat.ne_of_gt pos)).2 rfl
    simpa using (List.nodup_range' (s := 1) (n := k)).length_le_of_subset sub
  refine ⟨zero,mem,⟨xs,Nat.le_antisymm (by simpa [e,series] using bound)
    (lower xs seen aim),seen,?_⟩,lower⟩
  obtain ⟨effort,u,op,possible,all⟩ := aim
  refine ⟨effort,u,op,possible,fun d ok => funext fun x => propext ⟨?_,all d ok x⟩⟩
  exact fun hit => ⟨hit.1,(Classical.em _).imp_right fun h => ⟨Nat.zero_le _,h⟩⟩

end Ethica.Proofs.III.RepriseTests
