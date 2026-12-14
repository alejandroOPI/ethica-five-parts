import Ethica.Proofs.OriginOfAction
import Ethica.Proofs.ConsequentIdeasTests
import Ethica.Proofs.PartKnowledgeTests

namespace Ethica.Proofs.III.OriginOfActionTests

open I II OriginOfAction DurationKnowledgeTests ConstitutiveAnswerTests
open EncounterJudgment ConsequentIdeas
open ConsequentIdeasTests (ev rational)

abbrev Test := Bool
def dated (w : World) (x : Nat) (k : Test) :=
  active x ∧ w.1 = true ∧ (k = false ∨ 0 < w.2)

noncomputable def story : History frame World Act :=
  { history with
    acts := fun w x a => a = dated w x
    precedes := fun w => EventOrder frame (fun x _ => x) (fun x a => a = dated w x) }

/-- In both versions, the second answer records survival tomorrow.
In the mixed version today is reported if *either* date is recorded.
This obeys the same law on all histories, since being present
tomorrow requires being present today. -/
def rule (mix : Bool) : Mechanism frame Act Bool Prop where
  test a k := a k
  enabled _ _ := True
  uses u v := active v.1 ∧ u.1 = v.1+3 ∧
    (u.2 = v.2 ∨ (mix = true ∧ v.2 = false ∧ u.2 = true))
  causal _ _ edge := Or.inr ⟨Nat.ne_of_gt edge.1.1,Or.inr (Or.inr ⟨edge.1.2,edge.2.1⟩)⟩
  answer _ x k states := active x ∧ (states (x+3) k True ∨
    (mix = true ∧ k = false ∧ states (x+3) true True))
  localAnswer := by
    intro g x k u v same
    apply propext
    apply and_congr_right
    intro act
    exact or_congr (same _ _ ⟨act,rfl,Or.inl rfl⟩ _)
      (and_congr_right fun eq => and_congr_right fun day =>
        same _ _ ⟨act,rfl,Or.inr ⟨eq,day,rfl⟩⟩ _)

theorem governed (mix : Bool) : Operation powers story (rule mix) where
  law := by
    intro w x a
    have read (k) : Readout story (rule mix) w (x+3) k True ↔ dated w (x+3) k := by
      change (∃ b : Act, b = dated w (x+3) ∧ b k = True) ↔ _
      simp
    have fixed (k) : dated w x k =
        (rule mix).answer (story.source w) x k (Readout story (rule mix) w) := by
      change _ = (active x ∧ (Readout story (rule mix) w (x+3) k True ∨
        (mix = true ∧ k = false ∧ Readout story (rule mix) w (x+3) true True)))
      rw [read,read]
      apply propext
      constructor
      · rintro ⟨act,live⟩
        exact ⟨act,.inl ⟨⟨by omega,by have := act.2; omega⟩,live⟩⟩
      · rintro ⟨act,⟨_,live⟩|⟨_,day,_,on,_⟩⟩
        · exact ⟨act,live⟩
        · exact ⟨act,on,.inl day⟩
    exact ⟨fun eq => ⟨trivial,fun k => (congrFun (show a = dated w x from eq) k).trans
      (fixed k)⟩,fun fit => funext fun k => (fit.2 k).trans (fixed k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => (rule mix).answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

theorem actual (mix : Bool) (x : Nat) (k : Bool) (w : World) :
    OriginOfAction.value story (rule mix) x k w = dated w x k :=
  ((((governed mix).law w x (dated w x)).mp rfl).2 k).symm

def eligible (x : Nat) := 3 < x ∧ x % 3 = 0

theorem visiblePower (mix k : Bool) :
    ReadsPower powers (fun z => observer.sees z ∧ eligible z)
      (OriginOfAction.probe (rule mix) (story.source observer.now) k) := by
  intro g rt u v left right eq a power
  have test (row) (x) (mem : eligible x) :
      OriginOfAction.probe (rule mix) (story.source observer.now) k row (x-3)
        (k,True,True) ↔ row x := by
    have lt := mem.1
    have mod := mem.2
    have yes : active (x-3) := ⟨by omega,by omega⟩
    have back : x-3+3 = x := by omega
    cases k <;> simp [OriginOfAction.probe,rule,yes,back]
  have agree (x) (mem : eligible x) : u x ↔ v x :=
    (test _ x mem).symm.trans ((eq _ _).trans (test _ x mem))
  exact ⟨fun ⟨x,yes,via⟩ => ⟨x,(agree _ (left x yes).2).mp yes,via⟩,
    fun ⟨x,yes,via⟩ => ⟨x,(agree _ (right x yes).2).mpr yes,via⟩⟩

theorem held : observer.sees 12 :=
  II.p12 observer ground ev.reg 4 rfl 3 ⟨rfl,rfl⟩

theorem access (v : World) (agree : book.agrees observer.now v (· = false)) :
    OriginOfAction.view observer observer.now = OriginOfAction.view observer v := by
  have matchEntry := agree false rfl
  change 3 = (if v.1 = true ∧ v.2 ≠ 2 then 3 else 8) at matchEntry
  split at matchEntry
  · rename_i mem
    exact Prod.ext mem.1.symm rfl
  · contradiction

theorem today (mix : Bool) :
    Reason observer (OriginOfAction.value story (rule mix) 12 false) := by
  have eq : OriginOfAction.value story (rule mix) 12 false = fun w => clock.present 15 w 0 := by
    funext w
    rw [actual]
    simp [clock,dated,active]
  rw [eq]
  exact rational

theorem mistaken (mix : Bool) :
    book.mistaken (alone false) (· = 12) false
      (OriginOfAction.value story (rule mix) 12 true) observer.now := by
  have yes : OriginOfAction.value story (rule mix) 12 true (true,1) := by rw [actual]; unfold dated active; decide
  refine ⟨⟨rfl,?_⟩,by rw [actual]; unfold dated active; decide⟩
  rintro ⟨ks,valid,deny⟩
  apply deny (true,1) _ yes
  intro l mem
  rw [valid _ mem]
  rfl

private theorem problem (mix : Bool) :
    ¬ clear observer story (rule mix) 12 true ∧ passion observer story (rule mix) 9 true := by
  apply byMistake ground (governed mix) fit (fun _ eq => eq) access (image := false)
    rfl rfl _ id (mistaken mix)
  · exact ⟨⟨by decide,rfl⟩,rfl,.inl rfl⟩
  · exact fun sub => (by decide : (12 : Nat) ≠ 0) (Witness.only sub)

private theorem copies (mix k : Bool) : produces (rule mix) (story.source observer.now) 12 k 9 k := by
  refine ⟨True,True,?_⟩
  cases k <;> simp [OriginOfAction.probe,rule,active]

/-- One perceived idea gives both an activity through reason and
a passion through an unopposed error. These concern different
questions. At least one consequence in each direction follows
from I.36 on this very mechanism. -/
theorem divided :
    action observer story (rule false) 9 false ∧
    passion observer story (rule false) 9 true ∧
    (∃ y j, produces (rule false) (story.source observer.now) 12 false y j ∧
      action observer story (rule false) y j) ∧
    (∃ y j, produces (rule false) (story.source observer.now) 12 true y j ∧
      passion observer story (rule false) y j) := by
  have other : rest observer story (rule false) 12 false 9 false := by
    rintro z k ⟨_,eq,day|⟨bad,_⟩⟩ ne
    · exact (ne (Prod.ext eq day)).elim
    · cases bad
  have work := byReason ground (governed false) fit (fun _ eq => eq) access (today false)
    (uses (copies false false)) other
  have each (k) := III.p1 ground (governed false) observer held
    (show eligible 12 from ⟨by decide,rfl⟩) (visiblePower false k)
  exact ⟨work.2.1,(problem false).2,
    (each false).2.1.mpr ⟨(today false).settled,9,false,copies false false,other⟩,
    (each true).2.2.1 (problem false).1⟩

/-- All output values agree on all histories in the two mechanisms.
Today's answer stays clear, but the extra input prevents explanation
through the mind alone. No consequence of the first key alone is
now an action. -/
theorem masking :
    (∀ x k w, OriginOfAction.value story (rule false) x k w =
      OriginOfAction.value story (rule true) x k w) ∧
    clear observer story (rule true) 12 false ∧
    clear observer story (rule true) 9 false ∧
    produces (rule true) (story.source observer.now) 12 true 9 false ∧
    passion observer story (rule true) 9 false ∧
    ¬ ∃ y j, produces (rule true) (story.source observer.now) 12 false y j ∧
      action observer story (rule true) y j := by
  have eq (x k w) := (actual false x k w).trans (actual true x k w).symm
  have known : clear observer story (rule true) 9 false := by
    intro v same
    rw [← eq,← eq]
    exact congrArg Prod.fst (divided.1 v same)
  have made : produces (rule true) (story.source observer.now) 12 true 9 false := by
    refine ⟨True,True,?_⟩
    simp [OriginOfAction.probe,rule,active]
  have missing := (problem true).1
  refine ⟨eq,(today true).settled,known,made,
    (origins ground (governed true) _ _ _).2.mpr ⟨_,_,uses made,missing⟩,?_⟩
  intro any
  obtain ⟨_,y,j,out,others⟩ := (III.p1 ground (governed true) observer held
    (show eligible 12 from ⟨by decide,rfl⟩) (visiblePower true false)).2.1.mp any
  obtain ⟨act,source,_⟩ := uses out
  have edge : (rule true).uses (12,true) (y,j) :=
    ⟨act,source,by cases j; exact .inr ⟨rfl,rfl,rfl⟩; exact .inl rfl⟩
  exact missing (others _ _ edge (by decide))

theorem regress :
    ∃ v, OriginOfAction.view observer observer.now = OriginOfAction.view observer v ∧
      ∃ chain : Nat → Nat × Bool, (rule true).uses (chain 0) (9,false) ∧
        ∀ n, (rule true).uses (chain (n+1)) (chain n) ∧
          Varies story (rule true) observer.now v (chain n) ∧
          ((chain n).1 = 15 → ¬ visible (chain n).2) := by
  apply hiddenCauses ground (governed true) _ masking.2.2.2.2.1
  intro z first v same k key a
  rw [(firstIdea _ observer.a3 observer.focus _).mp first,show k = false from key,
    readIff ground (governed true),readIff ground (governed true),actual,actual]
  change (dated (true,0) 15 false = a) ↔ (dated v 15 false = a)
  simp [dated,show v.1 = true from (congrArg Prod.fst same).symm]

end Ethica.Proofs.III.OriginOfActionTests

namespace Ethica.Proofs.III.OriginOfActionTests

open I II PartKnowledgeTests PartII IdeaParts
open IdeaPartTests (parts)

def formation : History frame W Prop where
  initial := (true,true)
  source _ := 0
  divine _ := by
    obtain ⟨g,rt⟩ := I.root ground
    exact onlyRoot rt.1.1.1 ▸ rt.1.1
  present _ _ := True
  acts _ _ a := a
  event x _ := x
  precedes _ := frame.cause

/-- Both component ideas figure in the explanation. Each
individual participation is invariant, even though the occupants
of the inner positions cannot all be identified. -/
def combined : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses u v := v.1 = 2 ∧ ∃ j, parts j = u.1
  causal := by
    rintro u v ⟨eq,j,left⟩
    rw [eq,← left]
    exact assembly.cause j
  answer _ y _ states := y = 2 → ∀ j, states (parts j) () True
  localAnswer _ _ _ u v eq := propext ⟨
    fun all atBody j => (eq _ _ ⟨atBody,j,rfl⟩ _).mp (all atBody j),
    fun all atBody j => (eq _ _ ⟨atBody,j,rfl⟩ _).mpr (all atBody j)⟩

private theorem forms : Operation production formation combined where
  law := by
    intro w x a
    have all : combined.answer 0 x () (Readout formation combined w) :=
      fun _ _ => ⟨True,trivial,rfl⟩
    exact ⟨fun yes => ⟨trivial,fun _ => propext (iff_of_true yes all)⟩,
      fun fit => Eq.mpr (fit.2 ()) all⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨combined.answer g x () u,fun _ => rfl⟩
  separate _ _ same := same ()
  manifest _ _ _ := trivial

theorem composite :
    First (observer false).toActivity 32 ∧
    Composite production ideas (true,true) 32 parts ∧
    OriginOfAction.action (observer false) formation combined 2 () ∧
    PartKnowledge.Missing ((observer false).view 32) individual (true,true) := by
  have own : ∀ x k, combined.uses (x,k) (2,()) →
      Path (IdeaOrder frame ideas) (ideas.idea x) (ideas.idea 2) := by
    rintro x k ⟨_,j,eq⟩
    change parts j = x at eq
    subst x
    exact (assembly.strict ground.cognition ideas j).1
  obtain ⟨first,whole,active,_⟩ := III.p3Strict ground forms (evidence false) assembly
    agreement childBuild agree (atWholeOfAnalysis (analysis _)) own
  refine ⟨first,whole,active.mpr ?_,hidden⟩
  intro x k edge member v same
  have fixed (w) : OriginOfAction.value formation combined x k w = True :=
    (OriginOfAction.readIff ground forms _ _ _ _).mp ⟨True,trivial,rfl⟩
  exact (fixed _).trans (fixed _).symm

end Ethica.Proofs.III.OriginOfActionTests
