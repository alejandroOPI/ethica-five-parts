import Ethica.Proofs.OpposedTransition
import Ethica.Proofs.SoughtReliefTests
import Ethica.Proofs.ImitationTests

namespace Ethica.Proofs.III.OpposedTransitionTests

open I II PartII Imagery Coactivation PowerVariation HelpfulImage
open HelpfulImageTests HinderingImageTests SupportForImagesTests
open RecallRelief RecallReliefTests SoughtRelief SoughtReliefTests
open SharedTransition OpposedTransition

/-- Three possible pictures of the other person's available
movements. Compare the actual sets of movements at each threshold. -/
def pictured (s : Fin 3) (x : Nat) := x < s.val

private theorem count (s : Fin 3) : Capacity (pictured s) s.val := by
  apply (listCapacity _ _).mp
  exact ⟨Fin.val,fun _ _ eq => Fin.ext eq,fun x =>
    ⟨fun ok => ⟨⟨x,ok⟩,rfl⟩,fun ⟨j,eq⟩ => eq ▸ j.isLt⟩⟩

private theorem both : detects [1,2] pictured := by
  rintro a b ⟨k,on,off⟩
  have low := mt (fitsIffCount (count a) k).mpr off
  have high := (fitsIffCount (count b) k).mp on
  exact ⟨k,by simp; omega,off,on⟩

theorem activeKey {cue k : Nat} (active : memory.active 3 cue k) : k = 4 := by
  obtain ⟨j,_,kept⟩ := active
  obtain ⟨_,⟨y,old,key⟩,_⟩ := (memory.retainedIff j k 3).mp kept
  exact (show y = k from key).symm.trans old.2

/-- Read the occurrence of 6 in the presence of pattern 4. The
sign does not test whether 4 supplies anything to 6. -/
def indication (w : World) (z x : Nat) := z = 6 ∧ x = 2 ∧ frame.holds w 4

theorem reliable (w z x) (mark : indication w z x) : ¬ frame.holds w x := by
  obtain ⟨_,rfl,here⟩ := mark
  simp [frame,live,pattern] at here ⊢
  grind

abbrev reliefSign := indication (next true)

theorem coupling (cue) (_ : Request scope history rule send keys 11 (d.date 3) cue)
    (k) (on : memory.active 3 cue k) : carries (run true) 1 code 4 k :=
  ⟨6,prior.1,activeKey on,.inl rfl⟩

theorem supported :
    outlet (run true) 3 6 2 memory code reliefSign := by
  intro cue y imaged _
  obtain ⟨k,key⟩ := memory.nonempty y
  refine ⟨k,key,?_⟩
  have eq := activeKey (imaged k key)
  subst k
  intro z ev mark
  rcases mark.2 with rfl|rfl
  · exact ⟨⟨rfl,rfl,.inl rfl⟩,rfl⟩
  · exact (by decide : Scene.recall ≠ Scene.fatigue) ev.2.2 |>.elim

abbrev inhibited := thinking (day 3) account panel
abbrev restored (b : Bool) := thinking (atTime (run b) 4) account panel

def read (s : Fin 3) (k : Nat) := if k ≤ s.val then 3 else 4

abbrev seen (n) := presents (run true) 1 (ImaginedAffection.signature ideas)
  reliefSign 1 3 n 2

theorem present : seen 3 := by
  obtain ⟨le,hit,watch,here,inc,ord,nonempty,marks,_⟩ := appears
  refine ⟨le,hit,watch,here,inc,ord,nonempty,marks,?_⟩
  rintro ⟨z,ev,_,rfl,_⟩
  have bad : Scene.idle = Scene.encounter ∨ Scene.idle = Scene.recall := ev.2.2.2
  cases bad <;> contradiction

theorem absent : ¬ seen 4 :=
  defeated (run true) ground (registered true) ⟨6,prior.1,rfl,rfl,.inl rfl⟩

theorem priorHatred : (feeling (run true) (day 2) account panel 3).hate 2 () :=
  (contrasts true).1

theorem controls : control (day 3) (day 2) account panel 4 :=
  matchedPanel fun _ => id

theorem wideLoss : HinderingImage.Constraint (run true) (day 2) account panel 3 2 6 4 :=
  restraintOfHatred ground (registered true) priorHatred need (power 2) (power 3)
    ⟨.inr rfl,baseline.2⟩ controls (tight 3 (by decide))

/-- The rule for 5 actually runs at both dates. The comparison
cannot be reduced to an empty initial repertoire. -/
theorem survivor :
    inhibited 15 ∧ restored true 15 ∧ retainedRules (run true) account panel 3 := by
  have both (n) (live5 : frame.holds (d.date n) 5) : thinking (day n) account panel 15 :=
    (correspondence ground need (power n) _).mpr
      ⟨5,⟨.inl rfl,(),member need (.inl rfl) live5⟩,rfl⟩
  refine ⟨both 3 ⟨rfl,by decide⟩,both 2 ⟨rfl,by decide⟩,?_⟩
  rintro _ (rfl|rfl) on
  · exact ⟨_,Rule.plain,by rintro _ rfl; exact ⟨⟨rfl,rfl,by decide⟩,⟨rfl,rfl,by decide⟩⟩⟩
  exact (wideLoss.2.1.2 ⟨.inr rfl,(),member need (.inr rfl) on⟩).elim

private theorem reports (s : Fin 3) : Graded seen 3 4 [1,2] (pictured s) (read s) := by
  have off := absent
  constructor
  · intro k _
    unfold read
    split <;> simp
  intro k _
  rw [fitsIffCount (count s)]
  by_cases yes : k ≤ s.val
  · simp [read,yes,present]
  simp [read,yes,off]

/-- The exercised rule lost on trial 3 can operate again with
4 as supplier. The cue is the very one reached in III.13. -/
theorem full :
    (feeling (run true) (day 2) account panel 3).hate 2 () ∧
    tries ∧ veto (run true) 1 reliefSign 4 2 ∧
    (feeling (run true) (day 3) account panel 4).joy () ∧
    ∃ c : Channel Nat, c.yes = restored true ∧ c.no = inhibited ∧ c.token = 16 ∧
      Inverts Fin.val (fun s : Fin 3 => c.reverseResponse [1,2] s.val) ∧
      ∀ s, exercised (fun l => thinking (atTime (run true) l) account panel)
        16 [1,2] (read s) = c.reverseResponse [1,2] s.val := by
  obtain ⟨_,_,stop,_,glad,_,c,yes,no,token,calibrate⟩ :=
    III.p23 (d := run true) (n := 3) (before := day 2) (u := 4) (a := 6)
      (x := 2) (e := 3) (j := 1) (news := reliefSign)
      ground (registered true) need wideLoss present priorHatred
      (power 3) (power 2) controls survivor.2.2 (contrasts true).2.1 coupling supported [1,2]
  obtain ⟨_,_,accurate,samples⟩ := calibrate count
  exact ⟨priorHatred,(contrasts true).2.1,stop,glad,c,yes,no,token,accurate.mpr both,fun s => samples _ _ (reports s)⟩

noncomputable def response : Channel Nat := full.2.2.2.2.choose

/-- The same response to a fall from two movements to one and
a fall from two to none if the observer tests only for two. -/
theorem coarse :
    response.token = 16 ∧
    response.reverseResponse [2] 2 < response.reverseResponse [2] 1 ∧
    response.reverseResponse [2] 1 = response.reverseResponse [2] 0 ∧
    ¬ Inverts Fin.val (fun s : Fin 3 => response.reverseResponse [2] s.val) ∧
    response.reverseResponse [1,2] 1 < response.reverseResponse [1,2] 0 := by
  have fullTest : Inverts Fin.val (fun s : Fin 3 => response.reverseResponse [1,2] s.val) :=
    full.2.2.2.2.choose_spec.2.2.2.1
  refine ⟨full.2.2.2.2.choose_spec.2.2.1,?_,?_,?_,(fullTest.1 0 1).mpr (by decide)⟩
  · exact (response.reverseOrder _ _ _).mpr ⟨2,by simp,by decide,by decide⟩
  · rw [(response.counts _ _).2,(response.counts _ _).2]
    decide
  · intro inv
    have bad : response.reverseResponse [2] 1 < response.reverseResponse [2] 0 :=
      (inv.1 0 1).mpr (by decide)
    rw [(response.counts _ _).2,(response.counts _ _).2] at bad
    exact (by decide : ¬ slots 1 0 1 [2] < slots 1 0 0 [2]) bad

/-- A remembered sign can exclude the object without restoring
the supplier. No distinction between the trials can then be made
by this exercise, even by a person who notices every difference. -/
theorem noRelease :
    (feeling (run false) (day 2) account panel 3).hate 2 () ∧
    tries ∧ veto (run false) 1 (news (next false)) 4 2 ∧
    ¬ (feeling (run false) (day 3) account panel 4).joy () ∧
    (feeling (run false) (day 3) account panel 4).sadness () ∧
    (∀ sign, ¬ outlet (run false) 3 6 2 memory code sign) ∧
    ¬ ∃ c : Channel Nat, c.yes = restored false ∧ c.no = inhibited ∧ c.token = 16 := by
  obtain ⟨hate,asks,stop,iff,fall⟩ := contrasts false
  have missing : ¬ frame.holds (next false) 6 := by
    change ¬ live (true,.fatigue) 6
    simp [live]
  refine ⟨hate,asks,stop,mt iff.mp Bool.false_ne_true,fall rfl,?_,?_⟩
  · intro sign idea
    have other (cue) (_ : Request scope history rule send keys 11 (d.date 3) cue)
        (k) (on : memory.active 3 cue k) : carries (run false) 1 code 4 k :=
      ⟨7,vetoed.2.2.1,activeKey on,.inr rfl⟩
    exact missing (release (d := run false) (n := 3) asks other idea).2.2.2
  rintro ⟨c,yes,_,token⟩
  have act := c.active.1
  rw [yes,token] at act
  obtain ⟨_,_,hit⟩ := act
  exact missing ((run false).fidelity 4 6 (occurs hit))

/-- Repeating a question keeps every previously detected
difference. The two one-step falls cease to look equal. -/
theorem unequal :
    Inverts Fin.val (fun s : Fin 3 => response.reverseResponse [1,1,2] s.val) ∧
    response.reverseResponse [1,1,2] 1 - response.reverseResponse [1,1,2] 2 <
      response.reverseResponse [1,1,2] 0 - response.reverseResponse [1,1,2] 1 ∧
    ¬ Uniform [1,1,2] 2 := by
  have lt : response.reverseResponse [1,1,2] 1 - response.reverseResponse [1,1,2] 2 <
      response.reverseResponse [1,1,2] 0 - response.reverseResponse [1,1,2] 1 := by
    simp only [(response.counts _ _).2]
    decide
  refine ⟨(fidelity response _ count).mpr ?_,lt,?_⟩
  · intro a b rise
    obtain ⟨k,mem,off,on⟩ := both a b rise
    exact ⟨k,.tail _ mem,off,on⟩
  intro same
  have bad := ((allStarts response _ _).mpr same 1 2 0 1 (by decide)
    (by decide) (by decide) (by decide)).mp lt
  omega

/-- Apply both responses to one and the same loss in the
pictured person. The imitation channel here is uninhibited. -/
theorem divided :
    let other := ImitationTests.sample false
    let start := other.depicted.number (fun _ => False)
    let finish := other.depicted.number other.shown
    response.reverseResponse [start] start < response.reverseResponse [start] finish ∧
      0 < other.response.pain := by
  intro other start finish
  have hurt : 0 < other.observed.pain := by
    rw [show other.observed = _ from ImitationTests.sampleObserved false]
    exact Nat.zero_lt_one
  obtain ⟨_,down,_,pain⟩ := other.depicted.direction other.shown
  have less : finish < start := down.mp (pain.mp hurt)
  have up := (response.reverseOrder [start] finish start).mpr
    ⟨start,List.mem_singleton_self _,less,Nat.le_refl _⟩
  exact ⟨up,(OpposedTransition.conflict response [start] other).1 up⟩

end Ethica.Proofs.III.OpposedTransitionTests
