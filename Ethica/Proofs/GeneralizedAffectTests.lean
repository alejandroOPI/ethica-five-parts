import Ethica.Proofs.GeneralizedAffect
import Ethica.Proofs.ResemblingAffectTests

namespace Ethica.Proofs.III.GeneralizedAffectTests

open I II PartII IdeaEvents BodilyDispositions Coactivation Imagery
  PowerVariation HelpfulImage RecalledAffect AccidentalAffect ResemblingAffect
  AccidentalAffectTests ResemblingAffectTests GeneralizedAffect

/-- The sign is carried by 2 and 9. Vary whether 9 is a member.
Either interpretation is supported since 2 is a genuine member. -/
def group (member : Bool) : Judgment Nat Bool Bool where
  signal y := decide (y = 2 ∨ y = 9)
  reality y := decide (y = 2 ∨ (member = true ∧ y = 9))
  interpret := id
  supported y := by
    by_cases yes : y = 2 ∨ y = 9
    · exact ⟨2,by simp [yes],by simp [yes]⟩
    · exact ⟨1,by simp [yes],by simp [yes]⟩

private theorem read (z : Nat) (token : z = 4 ∨ z = 8) :
    calibrated ideas reading ink 2 z := by
  intro k
  have seen : reading.notices (ideas.idea z) false := by
    rcases token with rfl|rfl
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr rfl⟩
  exact ⟨fun mark => ⟨false,seen,mark.1,rfl⟩,
    fun ⟨_,_,key,_⟩ => ⟨key,.inl ⟨rfl,token⟩⟩⟩

def history (b m : Bool) : Learning d account (panel b) (topic b) (group m) 2 Bool Nat where
  archive := archive
  marks := ink
  excludes := excludes
  q := reading
  label := Bool.not
  base := 0
  t := 1
  z := 4
  met := ⟨rfl,.inl rfl⟩
  other := ⟨rfl,.inr rfl⟩
  hit := touch 1 (.inl rfl)
  read := read 4 (.inl rfl)
  only := fun _ ⟨_,_,_,eq⟩ => eq
  felt := learned b

theorem visitor (b m : Bool) : (history b m).Test 2 2 4 :=
  ⟨mem 2 (by decide),link 2 (.inl rfl),react 2 b,⟨4,3,first b⟩,read 4 (.inl rfl),
    iff_of_true (.inl ⟨rfl,.inl rfl⟩) rfl,clear _ _,connection (.inl ⟨rfl,rfl⟩),
    show 2 ≠ 1 by decide⟩

theorem another (b m : Bool) : (history b m).Test 9 5 8 :=
  ⟨mem 5 (by decide),link 5 (.inr rfl),react 5 b,⟨4,6,second b⟩,read 8 (.inr rfl),
    iff_of_true (.inl ⟨rfl,.inr rfl⟩) rfl,clear _ _,connection (.inr ⟨rfl,rfl⟩),
    show 5 ≠ 1 by decide⟩

/-- The two trials for the named group are genuine contacts with
different individuals. The same sign is tested on both of them. -/
theorem everyone (b : Bool) :
    (history b true).Response 2 2 4 ∧
    ∀ y, (group true).reality y = true →
      ∃ n e, 2 ≤ n ∧ (history b true).Response y n e := by
  obtain ⟨yes,all,_⟩ := III.p46 (history b true) ground reg (by decide)
    (visitor b true) (by
      intro y ne inside
      have eq : y = 9 := by simpa [group,ne] using inside
      subst y
      exact ⟨5,8,by decide,another b true⟩)
    (by intro y _ _; simp [Accurate,group])
  exact ⟨yes,all⟩

/-- A supported misclassification directs the attachment at a person
in the observer's own group. The change of membership is invisible
to the cue, and even here direct attribution fails. -/
theorem mistaken (b : Bool) :
    (group false).reality 9 = (group false).reality 1 ∧
    ¬ Accurate (group false) 9 ∧
    (history b false).Response 2 2 4 ∧ (history b false).Response 9 5 8 :=
  ⟨rfl,by simp [Accurate,group],(history b false).named ground reg (visitor b false) rfl,
    (history b false).named ground reg (another b false) rfl⟩

/-- Even with a true classification, a live contact and the original
stranger recalled, the trial without coupling has neither transition.
There is no attachment to 9 under any attribution filter on that test. -/
theorem inert (b : Bool) :
    (history b true).Response 2 2 4 ∧ Accurate (group true) 9 ∧
    contact d.event account d.date 6 1 9 8 ∧ used ideas reading 2 8 false ∧
    Image d account ink excludes 1 6 2 ∧ ¬ coupled d 1 archive ink 6 2 ∧
    ∀ accept, ¬ (context d account (panel b) 0 6 (topic b).effect accept).attachment 9 b () := by
  have store := mem 6 (by decide)
  have marks := ((history b true).copiedIff (y := 9) rfl store (read 8 (.inr rfl))
    (another b true).name (fun _ _ _ left right => left.2.trans right.2.symm)).mpr rfl
  have trigger : Image d account ink excludes 1 6 2 :=
    byContact d ground reg store ⟨rfl,.inl rfl⟩ (second b).alone marks (clear _ _)
  refine ⟨(everyone b).1,rfl,(second b).alone,⟨.inl ⟨rfl,.inr rfl⟩,2,rfl,rfl⟩,trigger,?_,?_⟩
  · intro link
    have other := companion d ground reg store ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩ link (clear _ _) trigger
    obtain ⟨z,ev,mark⟩ := RecalledAffect.carrier d ground reg store ⟨rfl,.inr rfl⟩ other (k := 3) rfl
    have eq := five mark
    subst z
    exact (off 6 (by decide)) ev.event.2.2
  · intro accept love
    have same := (unchanged d ground (need b) (power 0 b) (power 6 b)
      (fixedOff b 0 6 (off _ (by decide)) (off _ (by decide)))).2
    have change := ((V.Context.attachmentIff _ _ _ _).mp love).1
    cases b <;> simp only [V.Context.feeling,context,new,Bool.false_eq_true,↓reduceIte] at change
    all_goals rw [same] at change; exact change.2 change.1

end Ethica.Proofs.III.GeneralizedAffectTests
