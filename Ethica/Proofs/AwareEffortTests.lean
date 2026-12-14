import Ethica.Proofs.AwareEffort
import Ethica.Proofs.UniversalKnowledgeTests
import Ethica.Proofs.ExternalDestructionTests

namespace Ethica.Proofs.III.AwareEffortTests

open I II PartII AwareEffort ActualEssence OriginOfAction
open DurationKnowledgeTests ExternalDurationTests ExternalDestructionTests
open ConstitutiveAnswerTests (observer)
open ConsequentIdeasTests (d ev registered hit)
open UniversalKnowledgeTests (display)

/-- Add feedback from the first idea 15 to its supplier 16.
Keep the actual destructive encounter at 3 and the observer
and event used to test II.47. -/
def loop : Scope frame Nat :=
  { marked with via := fun y x => marked.via y x ∨ (y = 15 ∧ x = 16) }

def pair (z : Nat) := z = 15 ∨ z = 16

def out : Output Nat Nat Prop :=
  fun x k _ => if x = 15 then some (if k = 2 then 14 else 16) else none

private theorem lift {z u : Nat} (link : Link marked z u) : Link loop z u :=
  ⟨link.1,link.2.1,.inl link.2.2.1,link.2.2.2⟩

private theorem feedback : feeds loop 15 16 :=
  ⟨⟨by decide,fun s => (by decide : 15 ≠ (0 : Nat)) (Witness.only s),
    .inr ⟨rfl,rfl⟩,.inr ⟨by decide,.inr (.inl rfl)⟩⟩,
   .edge (lift ⟨by decide,fun s => (by decide : 16 ≠ (0 : Nat)) (Witness.only s),
    ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩)⟩

theorem laws : Laws loop profile world out 15 pair where
  dates := by
    refine ⟨ExternalDestructionTests.dated.absolute,?_⟩
    rintro _ _ (edge|⟨rfl,rfl⟩)
    · exact ExternalDestructionTests.dated.transmits _ _ edge
    · exact fun _ _ yes => Or.inr (yes.resolve_left (by decide))
  live := by
    intro v n z mode here
    rcases markedLive v n _ mode here with direct|⟨u,edge,active⟩
    · exact .inl direct
    · exact .inr ⟨u,lift edge,active⟩
  attack := by
    have keeps {z : Nat} (edge : Link loop z 3) : Link marked z 3 :=
      ⟨edge.1,edge.2.1,edge.2.2.1.resolve_right (fun bad => by cases bad.2),edge.2.2.2⟩
    constructor
    rintro _ _ ⟨rfl,rfl⟩
    refine ⟨start,0,1,1,by decide,mode,present,.inr ⟨rfl,rfl⟩,
      lift ⟨by decide,fun sub => (by decide : (2 : Nat) ≠ 0) (Witness.only sub),
        ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩,?_,?_,?_⟩
    · exact fun _ eq early hit _ edge => cut _ eq early hit _ (keeps edge)
    · exact fun v z edge => renewsHere v z (keeps edge)
    · rintro _ _ (rfl|⟨rfl,rfl⟩) v <;> simp [loop,marked]
  supply := by
    rintro _ (rfl|rfl)
    · exact ⟨16,.inr rfl,lift ⟨by decide,fun s => (by decide : 16 ≠ (0 : Nat)) (Witness.only s),
        ⟨by decide,rfl⟩,.inr ⟨by decide,.inl rfl⟩⟩⟩
    · exact ⟨15,.inl rfl,feedback.1⟩
  needed := by
    rintro group sub ⟨z,hz⟩ supplied
    rcases sub _ hz with rfl|rfl
    · exact hz
    obtain ⟨u,hu,edge⟩ := supplied 16 hz
    exact (Or.resolve_right (sub _ hu) edge.1) ▸ hu
  own := .inl rfl
  register := by
    intro y edge
    rcases edge.2.2.1 with ⟨_,eq⟩|⟨_,rfl⟩
    · change 15 = (if y ≤ 2 then 3-y else y+1) at eq
      have hy : y = 14 := by split at eq <;> omega
      subst y
      exact ⟨2,fun _ => rfl⟩
    · exact ⟨0,fun _ => rfl⟩
  mode := ⟨fun sub => (by decide : 15 ≠ (0 : Nat)) (Witness.only sub),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩
  step := by
    intro w _ z edge _
    have eq : z = 16 := (edge.2.2.1.resolve_right (fun bad => by cases bad.2)).2
    subst z
    exact fun _ n _ _ _ _ _ =>
      ⟨(true,n+1),rfl,rfl,.inr ⟨rfl,Nat.zero_le _⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩
  earlier := by
    intro v n k le last
    obtain ⟨on,limit⟩ := last.resolve_left (by decide)
    exact .inr ⟨on,Nat.le_trans le limit⟩

theorem sync (v : W) : loop.present 15 v 0 ↔ frame.holds v 15 := by
  change 15 = 0 ∨ v.1 = true ∧ 0 ≤ v.2 ↔ 15 = 0 ∨ v.1 = true
  simp

theorem today : route loop out 15 16 0 := ⟨feedback,fun _ => rfl⟩
theorem tomorrow : route loop out 15 16 1 := ⟨feedback,fun _ => rfl⟩

private theorem read (x k : Nat) (v : W) :
    value history mechanism x k v = clock.present x v k :=
  (readIff ground operation _ _ _ _).mp ⟨_,(actIff _ _ _).mpr rfl,rfl⟩

private theorem zero (x : Nat) : clear observer history mechanism x 0 := by
  intro v eq
  rw [read,read]
  have same : true = v.1 := congrArg Prod.fst eq
  simp [clock,observer,viewer,same.symm]

private theorem one (x : Nat) (ne : x ≠ 0) : ¬ clear observer history mechanism x 1 := by
  intro all
  have eq := all (true,1) rfl
  rw [read,read] at eq
  simp [clock,ne,observer,viewer] at eq

def same (u v : W) := display.atLevel 1 u = display.atLevel 1 v

theorem selfKnown : SelfAccess.knowsSelf ideas 4 (display.atLevel 1) start :=
  (III.p9 (body := 4) (q := loop) display ground operation laws.returning
    (fun v _ => (sync v).mpr) ev (fun _ _ on => .inr (on.resolve_left (by decide)))).2.1

/-- One mind, two tests of its returning contribution. The
passive exercise is known to occur, but its value is unsettled.
Even the entire profile of returning effects is then unsettled. -/
theorem mixed :
    First observer.toActivity 15 ∧ Form.witness d display 4 0 ∧
    conscious loop profile history mechanism out 15 (display.atLevel 1) start ∧
    action observer history mechanism 15 0 ∧ passion observer history mechanism 15 1 ∧
    Knows same (indefinite loop profile history mechanism out 15 16 0) start ∧
    Knows same (indefinite loop profile history mechanism out 15 16 1) start ∧
    (∃ z, Knows same (fun v => striving loop history mechanism out 15 v 16 0 z) start) ∧
    (¬ ∃ z, Knows same (fun v => striving loop history mechanism out 15 v 16 1 z) start) ∧
    ¬ Profiles.Settled (display.atLevel 1) (striving loop history mechanism out 15) start := by
  have path : Path frame.cause (ideas.idea 4) (ideas.idea 3) :=
    .edge (.inr ⟨by decide,.inr (.inr ⟨rfl,rfl⟩)⟩)
  have dates : ReflectiveOrder.CompleteAt (d.during 0) 3 :=
    fun _ same _ => Or.inr (congrArg Prod.fst same).symm
  have own : IdeaEvents.agrees ideas 4 := by
    intro v
    change 15 = 0 ∨ v.1 = true ↔ 4 = 0 ∨ v.1 = true
    simp
  obtain ⟨first,seen,aware,all⟩ :=
    III.p9WithReflection (body := 4) (q := loop) d display ground operation laws.returning (fun v _ => (sync v).mpr)
      ev registered rfl hit.1 path dates (fun v _ => (own v).mpr)
  obtain ⟨present0,answer0,act,_⟩ := all 16 0 today
  obtain ⟨present1,answer1,_,pass⟩ := all 16 1 tomorrow
  have unknown := mt answer1.mp (one 15 (by decide))
  refine ⟨first,seen,aware,act.mpr ?_,pass.mpr ⟨16,1,⟨by decide,rfl,rfl⟩,one 16 (by decide)⟩,
    present0,present1,answer0.mpr (zero 15),unknown,?_⟩
  · intro x k used
    have eq : k = 0 := used.2.2
    exact eq.symm ▸ zero x
  · intro settled
    obtain ⟨a,_,_,_,mark⟩ := (present1 _ rfl).1.2.2
    apply unknown
    refine ⟨mechanism.test a 1,fun v eq => ?_⟩
    change striving loop history mechanism out 15 v 16 1 (mechanism.test a 1)
    rw [← settled v eq]
    exact mark

/-- Not even one extra date can preserve the *actual* returning
responses of the starting history. III.8 preserves the two natures,
a strictly weaker demand in this model. -/
theorem change :
    indefinite loop profile history mechanism out 15 16 1 start ∧
    ¬ ∃ v, loop.present 15 v 1 ∧
      striving loop history mechanism out 15 start = striving loop history mechanism out 15 v := by
  refine ⟨onRoute ground operation laws.returning tomorrow ((sync start).mpr (selfKnown start rfl)),?_⟩
  rintro ⟨v,existsAt,eq⟩
  have act : Readout history mechanism v 15 1 True := by
    apply (readIff ground operation _ _ _ _).mpr
    rw [read]
    exact eq_true existsAt
  have mark : striving loop history mechanism out 15 v 16 1 True := ⟨15,rfl,feedback,rfl,act⟩
  rw [← eq] at mark
  obtain ⟨_,rfl,_,_,before⟩ := mark
  have impossible := (readIff ground operation _ _ _ _).mp before
  rw [read] at impossible
  simp [clock,start] at impossible

open Classical in
noncomputable def selective : Output Nat Nat Prop :=
  fun x k answer => if k = 0 ∨ k = 2 ∨ answer then out x k answer else none

private theorem lower {x y : Nat} (edge : Link loop x y) (below : x ≤ 14) : y ≤ 14 := by
  rcases edge.2.2.1 with ⟨_,eq⟩|⟨rfl,rfl⟩
  · change x = (if y ≤ 2 then 3-y else y+1) at eq
    split at eq <;> omega
  · omega

private theorem downstream {x y : Nat} (path : Path (Link loop) x y) (below : x ≤ 14) :
    y ≤ 14 := by
  induction path with
  | edge link => exact lower link below
  | step link _ ih => exact ih (lower link below)

/-- Keep the same mind, the same operation and the registration
of all standing links. Now the positive answer alone contributes
at test one. All unconditional returning tests are known in detail,
yet they leave out a difference in the returning profile. -/
theorem conditional :
    Laws loop profile world selective 15 pair ∧
    conscious loop profile history mechanism selective 15 (display.atLevel 1) start ∧
    (¬ conscious loop profile history mechanism selective 15 (fun _ => ()) start) ∧
    (∀ y k, route loop selective 15 y k →
      ∃ z, Knows same (fun v => striving loop history mechanism selective 15 v y k z) start) ∧
    ¬ Profiles.Settled (display.atLevel 1) (striving loop history mechanism selective 15) start := by
  have law : Laws loop profile world selective 15 pair := by
    refine { laws with register := ?_ }
    intro y edge
    obtain ⟨k,key⟩ := laws.register y edge
    have answer := key True
    by_cases second : k = 2
    · subst k
      exact ⟨2,fun _ => by simpa [selective,out] using answer⟩
    · exact ⟨0,fun _ => by simpa [selective,out,second] using answer⟩
  have self := selfKnown
  refine ⟨law,(selfIff (i := ideas) (body := 4) ground operation law.returning sync _ _).mpr self,
    ?_,?_,?_⟩
  · intro aware
    have wrong := (selfIff (i := ideas) (body := 4) ground operation law.returning sync _ _).mp
      aware (false,0) rfl
    exact Bool.false_ne_true (wrong.resolve_left (by decide))
  · intro y k via
    apply (answerIff ground operation display via).mpr
    have fixed := via.2 False
    by_cases day : k = 0
    · subst k
      exact zero 15
    by_cases side : k = 2
    · subst k
      have eq : 14 = y := Option.some.inj (by simpa [selective,out] using fixed)
      subst y
      have bad := downstream via.1.2 (by decide)
      omega
    · simp [selective,day,side] at fixed
  · intro settled
    have diff := (profileIff ground operation _ _).mp settled (true,1)
      ((display.same _ _ _).mpr rfl) 16 1 feedback
    rw [read,read] at diff
    simp [selective,out,clock,start] at diff

/-- Index the very same supply network one date later.
The mental and bodily observations remain unchanged. -/
def shifted : Scope frame Nat :=
  { loop with present := fun z v n => loop.present z v (n+1) }

theorem laterLaws : ReturnLaws shifted profile out 15 pair where
  dates := ⟨fun _ _ _ _ impossible => False.elim impossible,
    fun y x via v n => laws.dates.transmits y x via v (n+1)⟩
  supply := laws.supply
  lossOfSupply := laws.returning.lossOfSupply
  register := laws.returning.register
  step := by
    intro _ _ z _ edge _ _ n _ _ _ _ _
    have eq : z = 16 := (edge.2.2.1.resolve_right (fun bad => by cases bad.2)).2
    subst z
    exact ⟨(true,n+2),rfl,rfl,
      .inr ⟨rfl,Nat.succ_le_succ (Nat.zero_le (n+1))⟩,.inr ⟨rfl,Nat.le_refl _⟩⟩
  interval := fun v n k le _ => laws.earlier v (n+1) (k+1) (Nat.succ_le_succ le)

/-- The reflection leaves reserves zero and one indistinguishable.
At reserve one the exercise actually occurs. The subject knows it
exists, yet cannot know even that the exercise has begun. -/
theorem lateStart :
    SelfAccess.knowsSelf ideas 4 (display.atLevel 1) (true,1) ∧
    indefinite shifted profile history mechanism out 15 16 0 (true,1) ∧
    same (true,1) start ∧ ¬ shifted.present 15 start 0 ∧
    ¬ conscious shifted profile history mechanism out 15 (display.atLevel 1) (true,1) := by
  have self := selfKnown
  have off : ¬ shifted.present 15 start 0 := by simp [shifted,loop,marked,start]
  have active : shifted.present 15 (true,1) 0 := .inr ⟨rfl,Nat.le_refl _⟩
  have via : route shifted out 15 16 0 := today
  exact ⟨fun v eq => self v eq,onRoute ground operation laterLaws via active,rfl,off,
    fun knows => off ((consciousIff ground operation laterLaws _ _).mp knows start rfl)⟩

end Ethica.Proofs.III.AwareEffortTests
