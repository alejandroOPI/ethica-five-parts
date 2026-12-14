import Ethica.Proofs.Aptitude
import Ethica.Proofs.SelfLoveTests
import Ethica.Proofs.OppositionTests

namespace Ethica.Proofs.V.AptitudeTests

open I I.Witness III.StrivingTests InsightTests FormalTests ReferenceTests

def two : II.Mind ideas := { reader 4 (by decide) rfl with
  event := fun x a => if x = 4 then a = 3 ∨ a = 5 else a = 2
  sees := fun y => y = ideas.idea 3 ∨ y = ideas.idea 5
  localize := by
    intro a event _
    change (if (4 : Nat) = 4 then a = 3 ∨ a = 5 else a = 2) at event
    rw [ite_eq_left rfl] at event
    rcases event with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  occurrence := fun _ _ _ => Or.inr rfl
  discriminate := fun x other =>
    ⟨2,by change x ≠ 4 at other; rw [ite_eq_right other],by change ¬ (9 = 12 ∨ 9 = 18); decide⟩ }

def casesOf (s : TestCase) := if s.1 then two else reader 1 Nat.one_ne_zero rfl

def biographies (s : TestCase) : Biography (casesOf s) :=
  account _ (fun _ => Nat.succ_ne_zero _) 3 (by decide)

def effects (s : TestCase) (a : Nat) := s.1 = true ∧ (a = 3 ∨ a = 5)

def session : II.Experience two TestCase where
  here := (true,false)
  live s _ := s.1 = true
  occurs := effects
  signal s y := effects s (ideas.object y)
  actual _ := ⟨And.right,fun yes => ⟨rfl,yes⟩⟩
  own := by
    intro a event
    change a = 3 ∨ a = 5 at event
    rcases event with rfl | rfl
    · exact Or.inr ⟨by decide,Or.inl rfl⟩
    · exact Or.inr ⟨by decide,Or.inr (Or.inl rfl)⟩
  source _ _ _ yes _ := yes.1
  report _ a := by rw [ideas.faithful]

theorem agrees : II.Correspondence session :=
  ⟨fun _ x live => ⟨ideas.idea x,live,ideas.faithful x,congrArg ideas.idea (ideas.faithful x)⟩,
    fun _ _ => id⟩

theorem localView : II.Supervenes session :=
  fun _ _ same => funext fun y => congrFun same (ideas.object y)

theorem removable : II.Removable session two.body := by
  intro s
  refine ⟨(false,false),Bool.false_ne_true,fun a => ⟨fun hit => (Bool.false_ne_true hit.1).elim,?_⟩⟩
  exact fun hit => (hit.2 (session.own a hit.1.2)).elim

theorem priorUnknown : ¬ III.knows III.blank session.here (fun s => session.live s two.mind) :=
  fun know => Bool.false_ne_true (know (false,false) rfl)

def effect (u : Claim) := if u.2.isSome then u.1+1 else u.1

def events (j : Fin 2) := 3 + 2*j.val

theorem liveRoute :
    rehearses play casesOf session effect 4 5 0 ∧
    greatestPart play casesOf session id III.blank broad 5 0 ∧
    ¬ rehearses play casesOf session effect 4 3 0 := by
  have distinct : ∀ j k, events j = events k → j = k := by
    unfold events
    intro j k eq
    omega
  have occurs (j) : two.event two.body (events j) := by
    change events j = 3 ∨ events j = 5
    unfold events
    omega
  have detects (a) (event : two.event two.body a) (_ : two.sees (ideas.idea a))
      (free : ideas.idea a ∉ [ideas.idea 3]) :
      ∃ k, IV.working living two.body 4 k ∧ ∀ s, session.occurs s a ↔ trial play casesOf effect a k s := by
    change a = 3 ∨ a = 5 at event
    rcases event with rfl | rfl
    · exact (free List.mem_cons_self).elim
    refine ⟨4,⟨rfl,rfl⟩,?_⟩
    rintro ⟨_|_,x⟩
    all_goals
      unfold trial coreView formalContent effect casesOf
      simp [play,two,reader,ideas,presentation,session,effects,II.Mind.mind]
  obtain ⟨a,g,event,free,r,act,love⟩ :=
    p39 play casesOf biographies session id III.blank effect embodied
      SelfLoveTests.alternatives ⟨agrees,localView,removable,(fun _ _ eq =>
        congrArg (II.Reflection session) eq),(fun _ _ _ => rfl),priorUnknown⟩
      IV.OppositionTests.complete rfl rfl (fun _ _ => id)
      rfl 4 events [ideas.idea 3] ⟨distinct,occurs,by decide,detects⟩
  rw [only r.1.1.1] at act love
  change a = 3 ∨ a = 5 at event
  rcases event with rfl | rfl
  · exact (free List.mem_cons_self).elim
  refine ⟨act,love,?_⟩
  rintro ⟨u,_,_,_,v,_,_,second,_⟩
  have fixed : available living two.body (trial play casesOf effect 3) (living.step 4 u)
      (true,false) =
      available living two.body (trial play casesOf effect 3) (living.step 4 u) (false,false) := by
    funext k
    exact propext ⟨fun h => ((by decide : 5 ≠ 3) h.2).elim,
      fun h => ((by decide : 2 ≠ 3) h.2).elim⟩
  have reads := (IV.executable _ _).mp ((IV.exerciseIff _ _).mp second)
  have wrong := Eq.mp (reads _ _ fixed) (fun _ => ⟨rfl,Or.inl rfl⟩) rfl
  exact Bool.false_ne_true wrong.1

noncomputable def central := vivid session id III.blank 5 0 (review ideas)

def first (d : Nat) := d == 0 || d == 1
def second (d : Nat) := d == 1 || d == 2

/-- The same two rivals can tie a chief affection individually,
outnumber it jointly, or leave it with a strict majority. -/
theorem outnumbered :
    chief central ∧
    visits first [0,1,2] < visits central [0,1,2] ∧
    visits second [0,1,2] < visits central [0,1,2] ∧
    visits central [0,1,2] < visits first [0,1,2] + visits second [0,1,2] ∧
    visits first [1] = visits central [1] ∧
    visits second [1] = visits central [1] ∧
    visits first [0,3,2] + visits second [0,3,2] < visits central [0,3,2] := by
  obtain ⟨_,_,top,_⟩ := liveRoute.2.1
  have every : central = (fun _ => true) := funext ((chiefIff _).mp top)
  refine ⟨top,?_,?_,?_,?_,?_,(majorityIff central first second top _).mpr ?_⟩
  all_goals try rw [every]
  all_goals decide

def fixed (_ : TestCase) := two

def fixedLife (s : TestCase) : Biography (fixed s) :=
  account _ (fun _ => Nat.succ_ne_zero _) 3 (by decide)

/-- Keep every report, every reference to God and every revival.
Let the same bodily powers now occur both with and without the
event. No content learned in the episode can qualify. -/
theorem accidental :
    chief central ∧ love session id III.blank (II.Reflection session) (study two) 5 0 ∧
    ¬ greatestPart play fixed session id III.blank broad 5 0 ∧
    ¬ rehearses play fixed session effect 4 5 0 := by
  obtain ⟨_,_,top,_⟩ := liveRoute.2.1
  have renewed := (vividIff _ _ _ _ _ _ _).mp ((chiefIff central).mp top 3)
  refine ⟨top,((renewalIff _ _ _ _ _ _ _).mp renewed).1,?_,?_⟩
  · rintro ⟨q,credit,_,lasting⟩
    obtain ⟨here,read⟩ := (enduringIff play fixed fixedLife embodied basic
      SelfLoveTests.alternatives _ _).mp lasting
    exact credit.1.2 fun s _ => Eq.mp (read session.here s rfl) here
  · intro plan
    have read := rehearsalReads play fixed session effect plan
    have wrong : session.occurs (false,false) 5 :=
      Eq.mp (read (true,false) (false,false) rfl) ⟨rfl,Or.inr rfl⟩
    exact Bool.false_ne_true wrong.1

theorem exhausted :
    (∀ j, ideas.idea (events j) ∈ [ideas.idea 3,ideas.idea 5]) ∧
    ¬ [ideas.idea 3,ideas.idea 5].length < 2 := by
  refine ⟨fun j => ?_,by decide⟩
  have cases : events j = 3 ∨ events j = 5 := by unfold events; omega
  rcases cases with eq | eq <;> simp [eq]

end Ethica.Proofs.V.AptitudeTests
