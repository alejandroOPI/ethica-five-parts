import Ethica.Proofs.TopicTests
import Ethica.Proofs.Blessedness
import Ethica.Proofs.SelfLoveTests

namespace Ethica.Proofs.V.BlessednessTests

open I I.Witness PartIV III.StrivingTests IV.ReasonTests FormalTests InsightTests
  ReferenceTests SelfLoveTests

abbrev here : TestCase := (true,false)
abbrev Report := Option Nat → Claim

def blind (_ : TestCase) := minds here

def urge (s : TestCase) : Impulse := ⟨s.1,1⟩
def opposite (_ : Report) : Impulse := ⟨false,1⟩
def fixed (_ : TestCase) : Impulse := ⟨true,1⟩

abbrev before := coreView play blind
abbrev after := coreView play minds

theorem reads : PartII.Determines after left := by
  intro u v same
  have eq : (minds u).body = (minds v).body := by
    rw [← (II.bodyReport _ ground).1,← (II.bodyReport (minds v) ground).1]
    exact congrArg Prod.fst (congrFun same none)
  rcases u with ⟨_|_,m⟩ <;> rcases v with ⟨_|_,n⟩ <;>
    simp [minds,reader,left] at eq ⊢

theorem gained :
    blessed play minds broad 0 here first ∧ ¬ blessed play blind broad 0 here first ∧
    IV.extendsPower (blessed play blind broad 0 here) (blessed play minds broad 0 here) := by
  rw [(p42 play minds embodied basic alternatives here).1,
    (p42 play blind embodied basic alternatives here).1]
  have yes : virtue play minds here first :=
    (virtueIff play minds embodied _ _).mpr
      ⟨rfl,fun _ _ eq => congrArg (fun x => x = true) (reads _ _ eq)⟩
  have no : ¬ virtue play blind here first := by
    intro own
    have clear := ((virtueIff play blind embodied _ _).mp own).2
    exact Bool.false_ne_true (Eq.mp (clear here (false,false) rfl) rfl)
  refine ⟨yes,no,fun q own => ?_,first,yes,no⟩
  obtain ⟨actual,knows⟩ := (virtueIff play blind embodied _ _).mp own
  exact (virtueIff play minds embodied _ _).mpr ⟨actual,fun _ _ _ => knows _ _ rfl⟩

/-- A nonconstant active judgment still belongs to both powers
in V.42, even though each actual prescription has two names. -/
theorem taggedLove :
    ¬ III.Distinguishes tagged ∧ separatesActual tagged ∧
    blessed tagged minds broad 0 here = virtue tagged minds here ∧
    blessed tagged minds broad 0 here first ∧ ¬ blessed tagged blind broad 0 here first := by
  have sep : separatesActual tagged := by
    intro x y same
    have eq : x = y := congrArg Prod.fst (congrFun same none)
    rw [eq]
  have pair : contrast tagged broad := by
    obtain ⟨a,x,y,h,k,u,v,diff⟩ := distinctModes
    exact ⟨a,x,y,h,k,u,v,fun eq => diff (congrArg Prod.fst eq)⟩
  have now := (p42 tagged minds embodied basic (pair.responses tagged sep) here).1
  refine ⟨indistinguishable.2.1,sep,now,?_⟩
  rw [now,(p42 tagged blind embodied basic (pair.responses tagged sep) here).1,
    virtueIff tagged minds embodied,virtueIff tagged blind embodied]
  exact ⟨⟨rfl,fun _ _ same => congrArg (fun x => x = true) (reads _ _ same)⟩,
    fun yes => Bool.false_ne_true (Eq.mp (yes.2 here (false,false) rfl) rfl)⟩

open TopicTests
open IV.VirtueKnowledgeTests (training)

/-- Hold the dynamics, mind and biography fixed. In the original
production each attribute admits only one mode. In the broad
production 1 and 2 both express attribute 0 and answer differently. -/
theorem attributeBoundary :
    ¬ separatesActual alone ∧
    blessed alone minds broad 0 here = virtue alone minds here ∧
    blessed alone minds broad 0 here first ∧
    ¬ blessed alone minds production 0 here first := by
  have b : III.Embodiment training order broad :=
    { IV.VirtueKnowledgeTests.embodied with
      real := fun _ _ _ => trivial
      manifests := fun _ _ y _ _ effect => ⟨y,effect⟩ }
  have pair : responseContrast alone broad :=
    ⟨0,1,2,fun h => Nat.one_ne_zero (only h),fun h => (by decide : (2 : Nat) ≠ 0) (only h),
      Or.inr rfl,Or.inl rfl,fun eq => by cases congrFun eq none⟩
  have eq := (p42 alone minds b basic pair here).1
  refine ⟨restricted.1,eq,?_,?_⟩
  · rw [eq,virtueIff alone minds b]
    refine ⟨rfl,?_⟩
    intro u v same
    have hit := congrFun same none
    unfold coreView formalContent at hit
    rw [(II.bodyReport _ ground).1,(II.bodyReport (minds v) ground).1] at hit
    rcases u with ⟨_|_,u⟩ <;> rcases v with ⟨_|_,v⟩ <;> first | rfl | cases hit
  · rintro ⟨k,act,_⟩
    obtain ⟨a,x,y,mx,my,ex,ey,diff⟩ :=
      (contrastOfAct alone IV.VirtueKnowledgeTests.embodied basic act
        (show ¬ first (false,false) from Bool.false_ne_true)).2
    have mode (z) (m : ¬ Substance frame z) (e : production.express z a) : z = a+1 :=
      Or.resolve_left e (fun zero => m (zero.symm ▸ sub))
    exact diff (congrArg (fun z => alone.response (alone.essence z))
      ((mode x mx ex).trans (mode y my ey).symm))

/-- The two body profiles from V.31 already suffice for the
nonconstant case. The constant truth still has no bodily topic. -/
theorem twoProfiles :
    (∀ q, virtue play minds here q → (∃ u, ¬ q u) →
      blessedOn play minds (bodyInquiry minds) broad 0 here q) ∧
    blessedOn play minds (bodyInquiry minds) broad 0 here ≠ virtue play minds here := by
  refine ⟨(bodilyCoverage play minds embodied basic here).mpr ?_,fun eq => ?_⟩
  · rintro ⟨_|_,t⟩ ⟨_|_,u⟩ st su <;> first | rfl | exact (st rfl).elim | exact (su rfl).elim
  · have same := (bodilyIdentity play minds embodied basic here).mp eq (false,false)
    exact Bool.false_ne_true (reads _ _ same).symm

/-- Choose even bodies that the V.31 reader recognizes as extended.
They all express the same attribute under the existing production. -/
def readers (s : Nat) := reader (6*s+4) (by omega) (by omega)

theorem fixedTopicGap :
    Nonempty (Aspects broad (bodyInquiry readers)) ∧
    ∃ q, virtue play readers 0 q ∧ ¬ q 2 ∧
      blessed play readers broad 0 0 q ∧
      ¬ blessedOn play readers (bodyInquiry readers) broad 0 0 q := by
  have aspects : Aspects broad (bodyInquiry readers) := by
    refine ⟨fun _ => 1,?_,?_⟩
    · intro _ s sub
      have eq : 6*s+4 = 0 := only sub
      omega
    · intro _ s
      exact Or.inl (show (6*s+4) % 2 = 0 by omega)
  have diff {s t} (ne : s ≠ t) : coreView play readers s ≠ coreView play readers t := by
    intro same
    have eq : (readers s).body = (readers t).body := by
      rw [← (II.bodyReport _ ground).1,← (II.bodyReport (readers t) ground).1]
      exact congrArg Prod.fst (congrFun same none)
    change 6*s+4 = 6*t+4 at eq
    omega
  obtain ⟨q,own,miss,gap⟩ := bodilyObstruction play readers embodied basic 0 1 2
    (diff (by decide)) (diff (by decide)) (diff (by decide))
  rw [(p42 play readers embodied basic alternatives 0).1]
  exact ⟨⟨aspects⟩,q,own,miss,own,gap⟩

theorem acquisition :
    contentment old seen here ∧
    ∃ q, III.learned old seen here q ∧
      blessedOn play minds subject broad 0 here q ∧ virtue play minds here q :=
  fromIntuition play minds records embodied basic subject (distinctActual.onTopics play subject) aspects studies old here
    (fun _ _ _ => rfl) () ⟨(false,false),rfl,(by decide : 2 ≠ 4)⟩

theorem narrow :
    let topic := fun (_ : Unit) (_ : TestCase) => (2 : Nat)
    Nonempty (Aspects broad topic) ∧ virtue play minds here first ∧
    ¬ blessedOn play minds topic broad 0 here first ∧
    ∃ k : Inquiry broad TestCase, let one := fun _ : Unit => k.select
      first = creditedInsight play one 0 () here ∧
      contentment III.blank (expression play one 0) here ∧
      III.learned III.blank (expression play one 0) here first ∧
      III.judged (expression play one 0) here first := by
  intro topic
  have result := p42 play minds embodied basic alternatives here
  have own := gained.1
  rw [result.1] at own
  have a : Aspects broad topic := ⟨fun _ => 1,fun _ _ h =>
    (by decide : 2 ≠ 0) (only h),fun _ _ => Or.inl (by simp [topic])⟩
  refine ⟨⟨a⟩,own,?_,result.2.2.1 first gained.1 ⟨(false,false),Bool.false_ne_true⟩⟩
  rintro ⟨k,divine,_⟩
  have eq := (divineActIff play topic embodied ideas basic k here _).mp divine
  have yes : creditedInsight play topic 0 k here (false,false) := ⟨Or.inl rfl,rfl⟩
  exact Bool.false_ne_true (Eq.mpr (congrFun eq (false,false)) yes)

theorem response :
    ¬ canCheck before urge 1 ∧ canCheck after urge 1 ∧ ¬ canCheck after urge 0 ∧
    ∃ j : II.Judgment TestCase Report Prop, j.signal = after ∧ III.Active j ∧
      (∀ t, succeeds j.signal urge (counter j.interpret true 1) t) ∧
      (∀ t, ¬ succeeds j.signal urge (counter j.interpret true 0) t) := by
  have felt (t) : 0 < (urge t).force := Nat.zero_lt_one
  have enough (t) : (urge t).force ≤ 1 := Nat.le_refl _
  have prior := (p42 play blind embodied basic alternatives here).2.2.2.1
  have later := (p42 play minds embodied basic alternatives here).2.2.2.1
  obtain ⟨j,signal,_,active,_,yes,no⟩ :=
    directs play minds embodied basic (s := here) felt enough gained.1
  exact ⟨fun can => gained.2.1 (((prior urge 1 felt).1.mp can).1),
    (later urge 1 felt).1.mpr ⟨gained.1,enough⟩,
    fun can => Nat.not_succ_le_zero 0 (((later urge 0 felt).1.mp can).2 here),
    j,signal,active,yes,no⟩

def uncertain : II.Judgment TestCase Report Bool where
  signal := before
  reality := left
  interpret _ := false
  supported _ := ⟨(false,false),rfl,rfl⟩

def settledForecast : II.Judgment TestCase Report Bool where
  signal := after
  reality := left
  interpret view := decide ((view none).1 = 1)
  supported t := by
    refine ⟨t,rfl,?_⟩
    have body : (after t none).1 = (minds t).body := (II.bodyReport (minds t) ground).1
    rw [body]
    rcases t with ⟨_|_,u⟩ <;> rfl

theorem greater :
    IV.adds before after ∧ IV.extendsPower (manageable before) (manageable after) ∧
    IV.extendsPower (fears (F := Unit) settledForecast here) (fears uncertain here) := by
  obtain ⟨adds,control,less⟩ := (p42 play minds embodied basic alternatives
    here).2.2.2.2 blind gained.2.2
  have doubt : II.CanDoubt uncertain here :=
    ⟨true,⟨here,rfl,rfl⟩,Ne.symm Bool.false_ne_true⟩
  have clear : II.ClearAt settledForecast here := fun _ eq => reads _ _ eq
  exact ⟨adds,control,(less () uncertain settledForecast rfl rfl rfl).2.mpr ⟨doubt,clear⟩⟩

/-- A successful trial can be a lucky guess. Observing success
in that trial adds evidence precisely because the very same
action would fail in another indistinguishable case. -/
theorem lucky :
    succeeds before urge opposite here ∧ ¬ canCheck before urge 1 ∧
    III.growth before (feedback before urge opposite) here ∧
    ¬ III.growth before (feedback before fixed opposite) here := by
  have works (t) : succeeds before fixed opposite t :=
    (IV.opposingImpulses _ _ Nat.zero_lt_one).1.mpr ⟨Bool.false_ne_true,Nat.le_refl _⟩
  have hit : succeeds before urge opposite here := works here
  have miss : ¬ succeeds before urge opposite (false,false) :=
    fun success => ((IV.opposingImpulses _ _ Nat.zero_lt_one).1.mp success).1 rfl
  exact ⟨hit,response.1,(feedbackIff _ _ _ _).mpr
    ⟨(false,false),rfl,fun eq => miss (Eq.mp eq hit)⟩,
    (noReward before fixed opposite works here).1⟩

def withhold (_ : Report) : Impulse := ⟨false,0⟩

/-- Two rules for later instruction. One gives the lesson in
either case. The other gives it only after a successful check. -/
noncomputable def lessonAfter (policy : Report → Impulse) (s : TestCase) := by
  classical
  exact if succeeds before fixed policy s then minds s else blind s

theorem paidLesson :
    (∀ s, succeeds before fixed opposite s) ∧
    (∀ s, ¬ succeeds before fixed withhold s) ∧
    PartII.Determines (award before fixed opposite left) after ∧
    ¬ PartII.Determines before left ∧
    lessonAfter opposite = minds ∧ lessonAfter withhold = blind ∧
    blessed play (lessonAfter opposite) broad 0 here first ∧
    ¬ blessed play (lessonAfter withhold) broad 0 here first ∧
    blessed play minds broad 0 here first := by
  have works (s) : succeeds before fixed opposite s :=
    (IV.opposingImpulses _ _ Nat.zero_lt_one).1.mpr ⟨Bool.false_ne_true,Nat.le_refl _⟩
  have fails (s) : ¬ succeeds before fixed withhold s :=
    fun checks => Nat.lt_irrefl 0 (IV.truthWithoutForce _ _ Nat.zero_lt_one checks)
  have teach : lessonAfter opposite = minds := funext fun s => by simp [lessonAfter,works]
  have refuse : lessonAfter withhold = blind := funext fun s => by simp [lessonAfter,fails]
  have given : PartII.Determines (award before fixed opposite left) after := by
    intro s t eq
    have bit := congrArg Prod.snd eq
    simp only [award,ite_eq_left (works _),Option.some.injEq] at bit
    rcases s with ⟨x,u⟩
    rcases t with ⟨y,v⟩
    change x = y at bit
    subst y
    rfl
  have different := (p42 play blind embodied basic alternatives here).2.2.2.1
    fixed 1 (fun _ => Nat.zero_lt_one)
  have added := (different.2 opposite works).2.2 left minds given
    ⟨first,gained.1,gained.2.1⟩
  rw [teach,refuse]
  exact ⟨works,fails,given,added,rfl,rfl,gained.1,gained.2.1,gained.1⟩

/-- Even a mind which really checks one urge need not have
the means of answering a different question. -/
theorem limited :
    canCheck before fixed 1 ∧ ¬ canCheck before urge 1 ∧
    ¬ blessed play blind broad 0 here first :=
  ⟨⟨opposite,fun _ => Nat.le_refl _,paidLesson.1⟩,response.1,gained.2.1⟩

end Ethica.Proofs.V.BlessednessTests
