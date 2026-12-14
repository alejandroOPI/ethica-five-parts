import Ethica.Proofs.EssentialInputs
import Ethica.Proofs.OriginOfActionTests
import Ethica.Proofs.BodilyDeterminationTests

namespace Ethica.Proofs.III.EssentialInputsTests

open I II OriginOfAction OriginOfActionTests BodilyDetermination EssentialInputs
open DurationKnowledgeTests
open ConstitutiveAnswerTests (Act World observer)
open BodilyDeterminationTests (source machine)

/-- Keep the unmixed answers, but declare the same extra edge as
in the mixed law. The local law tolerates this overstatement. -/
def padded : Mechanism frame Act Bool Prop :=
  { rule false with
    uses := (rule true).uses
    causal := (rule true).causal
    localAnswer := by
      intro g x k u v agree
      apply (rule false).localAnswer
      rintro y j ⟨on,pos,same|⟨bad,_⟩⟩
      · exact agree _ _ ⟨on,pos,.inl same⟩
      · cases bad }

theorem running : Operation powers story padded :=
  { governed false with law := (governed false).law }

private theorem finitePairs {m : Mechanism frame Act Bool Prop}
    (bounds : ∀ s e, m.uses s e → s.1 = e.1+3) : supports m (sensitive m) := by
  apply sufficient
  apply ofFinite
  intro e
  refine ⟨[(e.1+3,false),(e.1+3,true)],?_⟩
  rintro ⟨x,k⟩ use
  have eq : x = e.1+3 := bounds _ _ use
  cases k <;> simp [eq]

theorem minimal : supports padded (sensitive padded) :=
  finitePairs (fun _ _ edge => edge.2.1)

private theorem hidden : ¬ clear observer story (rule true) 12 true ∧
    ¬ clear observer story padded 12 true := by
  have no (mix) : ¬ clear observer story (rule mix) 12 true := by
    intro yes
    have eq := (actual mix 12 true (true,0)).symm.trans
      ((yes (true,1) rfl).trans (actual mix 12 true (true,1)))
    exact (by unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide :
      ¬ OriginOfActionTests.dated (true,0) 12 true)
        (Eq.mpr eq (by unfold OriginOfActionTests.dated ConstitutiveAnswerTests.active; decide))
  exact ⟨no true,no false⟩

/-- Identical histories and answers. An inaccessible test is listed
but the actual law ignores it on *every* assignment. Reducing the
list removes this spurious passion, retaining the first input. -/
theorem gratuitous :
    padded.uses (12,true) (9,false) ∧
    ¬ sensitive padded (12,true) (9,false) ∧
    sensitive padded (12,false) (9,false) ∧
    passion observer story padded 9 false ∧
    action observer story (canonical source minimal) 9 false ∧
    (∀ x k, value story (canonical source minimal) x k = value story padded x k) ∧
    Operation powers story (canonical source minimal) := by
  have extra : padded.uses (12,true) (9,false) := ⟨⟨by decide,rfl⟩,rfl,.inr ⟨rfl,rfl,rfl⟩⟩
  have exactEdges (x k) (edge : sensitive padded (x,k) (9,false)) :
      x = 12 ∧ k = false := by
    have enough : supports padded (rule false).uses := declared (rule false)
    obtain ⟨_,eq,day|⟨bad,_⟩⟩ := indispensable.mp edge _ enough
    · exact ⟨eq,day⟩
    · cases bad
  have hit : produces padded 0 12 false 9 false := by
    refine ⟨True,True,?_⟩
    simp [OriginOfAction.probe,padded,rule,ConstitutiveAnswerTests.active]
  have keep := preserved ground running source minimal
  refine ⟨extra,fun edge => (by decide : true ≠ false) (exactEdges _ _ edge).2,
    detected source hit,(origins ground running observer _ _).2.mpr ⟨_,_,extra,hidden.2⟩,
    (classification ground running source minimal observer _ _).1.mpr ?_,keep.2,keep.1⟩
  intro x k edge
  obtain ⟨rfl,rfl⟩ := exactEdges _ _ edge
  exact (today false).settled

/-- The extra row in the genuinely mixed mechanism can affect
the test in isolation. Although all recorded answers coincide with
the padded case, reducing the law retains the passion. -/
theorem retained :
    (∀ x k, value story (rule true) x k = value story padded x k) ∧
    sensitive (rule true) (12,true) (9,false) ∧
    ∃ ok : supports (rule true) (sensitive (rule true)),
      passion observer story (canonical source ok) 9 false := by
  have hit : produces (rule true) 0 12 true 9 false := by
    refine ⟨True,True,?_⟩
    simp [OriginOfAction.probe,rule,ConstitutiveAnswerTests.active]
  have ok : supports (rule true) (sensitive (rule true)) :=
    finitePairs (fun _ _ edge => edge.2.1)
  have use := detected source hit
  exact ⟨fun x k => funext fun w => (masking.1 x k w).symm,use,ok,
    (classification ground (governed true) source ok observer _ _).2.mpr ⟨_,_,use,hidden.1⟩⟩

/-- III.2 excludes even one responsive bodily key at the mind
and the converse, though the frame itself allows cross-attribute
causal edges. -/
theorem sameAspect :
    (∀ x, modes powers ideas.extension x → ¬ sensitive (machine false) (x,()) (15,())) ∧
    (∀ x, modes powers ideas.thought x → ¬ sensitive (machine false) (x,()) (4,())) := by
  have ok : supports (machine false) (sensitive (machine false)) := by
    apply sufficient
    apply ofFinite
    intro e
    refine ⟨[(BodilyDeterminationTests.previous false e.1,())],?_⟩
    rintro ⟨s,⟨⟩⟩ edge
    exact List.mem_singleton.mpr (Prod.ext edge.2 rfl)
  obtain ⟨_,_,_,body,mind,_⟩ := BodilyDeterminationTests.observerCase
  exact ⟨fun x ext edge => body ((changesIff ok _ _).mpr ⟨x,(),(),ext,edge⟩),
    fun x thought edge => mind ((changesIff ok _ _).mpr ⟨x,(),(),thought,edge⟩)⟩

section Infinite

open ConstitutiveAnswerTests (active)

/-- A thought receives the full sequence of answers of the next
thought. It returns yes exactly if yes occurs arbitrarily late. -/
def tailLaw : Mechanism frame (Nat → Prop) Nat Prop where
  test a k := a k
  enabled _ _ := True
  uses s e := active e.1 ∧ s.1 = e.1+3
  causal _ _ edge := Or.inr ⟨Nat.ne_of_gt edge.1.1,Or.inr (Or.inr ⟨edge.1.2,edge.2⟩)⟩
  answer _ x _ u := active x ∧ ∀ n : Nat, ∃ k, n < k ∧ u (x+3) k True
  localAnswer _ _ _ _ _ same :=
    propext (and_congr_right fun on => forall_congr' fun _ =>
      exists_congr fun _ => and_congr_right fun _ => same _ _ ⟨on,rfl⟩ _)

def signal (w : World) (x : Nat) (_ : Nat) := active x ∧ w.2 = 0

def sequence : History frame World (Nat → Prop) where
  initial := (true,0)
  source _ := 0
  divine _ := source.1.1
  present _ _ := True
  acts w x a := a = signal w x
  event x _ := x
  precedes w := EventOrder frame (fun x _ => x) (fun x a => a = signal w x)

theorem tailRuns : Operation powers sequence tailLaw where
  law := by
    intro w x a
    have test (k) : Readout sequence tailLaw w (x+3) k True ↔ active (x+3) ∧ w.2 = 0 := by
      change (∃ b, b = signal w (x+3) ∧ b k = True) ↔ _
      simp [signal]
    have eq (k) : signal w x k = tailLaw.answer 0 x k (Readout sequence tailLaw w) := by
      apply propext
      constructor
      · rintro ⟨on,yes⟩
        have later : active (x+3) := ⟨by omega,by have := on.2; omega⟩
        exact ⟨on,fun n => ⟨n+1,by omega,(test _).mpr ⟨later,yes⟩⟩⟩
      · rintro ⟨on,all⟩
        obtain ⟨k,_,mem⟩ := all 0
        exact ⟨on,((test k).mp mem).2⟩
    exact ⟨fun yes => ⟨trivial,fun k => (congrFun (show a = signal w x from yes) k).trans
      (eq k)⟩,fun fit => funext fun k => (fit.2 k).trans (eq k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => tailLaw.answer g x k u,fun _ => rfl⟩
  separate _ _ := funext
  manifest _ _ _ := trivial

private theorem oneEdit (s e : Nat × Nat) : ¬ sensitive tailLaw s e := by
  have keep (u v : Nat → Nat → Prop → Prop) (same : ∀ x k, (x,k) ≠ s → u x k = v x k)
      (yes : tailLaw.answer 0 e.1 e.2 u) : tailLaw.answer 0 e.1 e.2 v := by
    refine ⟨yes.1,fun n => ?_⟩
    obtain ⟨k,late,mem⟩ := yes.2 (n+s.2)
    have ne : (e.1+3,k) ≠ s := fun eq => (by omega : s.2 ≠ k) (congrArg Prod.snd eq.symm)
    exact ⟨k,by omega,by rwa [← same _ _ ne]⟩
  rintro ⟨_,_,u,v,same,diff⟩
  exact diff (propext ⟨keep u v same,keep v u (fun x k ne => (same x k ne).symm)⟩)

/-- The group intervention of III.2 occurs even between realized
histories with the same first view. No single key can affect any
answer, and there is no least sufficient input relation. -/
theorem infinite :
    changes tailLaw (· = 12) 9 ∧
    ¬ clear observer sequence tailLaw 9 0 ∧ passion observer sequence tailLaw 9 0 ∧
    (∀ s e, ¬ sensitive tailLaw s e) ∧ ¬ witnessed tailLaw ∧
    ¬ ∃ links, supports tailLaw links ∧ ∀ other, supports tailLaw other →
      ∀ s e, links s e → other s e := by
  have eq (w : World) : value sequence tailLaw 9 0 w = signal w 9 0 :=
    (((tailRuns.law w 9 (signal w 9)).mp rfl).2 0).symm
  have diff : value sequence tailLaw 9 0 observer.now ≠ value sequence tailLaw 9 0 (true,1) := by
    rw [eq,eq]
    exact fun same => Nat.one_ne_zero (Eq.mp same ⟨⟨by decide,rfl⟩,rfl⟩).2
  have hit : changes tailLaw (· = 12) 9 := by
    refine ⟨0,source,0,Readout sequence tailLaw observer.now,Readout sequence tailLaw (true,1),
      fun _ _ edge no => (no edge.2).elim,diff⟩
  have fail : ¬ supports tailLaw (sensitive tailLaw) := by
    intro ok
    obtain ⟨_,_,_,_,one⟩ := (changesIff ok _ _).mp hit
    exact oneEdit _ _ one
  exact ⟨hit,fun yes => diff (yes (true,1) rfl),
    ⟨(true,1),rfl,fun same => diff (congrArg Prod.fst same)⟩,oneEdit,
    fun finite => fail (sufficient finite),fun least => fail (leastIff.mpr least)⟩

end Infinite
end Ethica.Proofs.III.EssentialInputsTests
