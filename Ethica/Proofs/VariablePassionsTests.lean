import Ethica.Proofs.VariablePassions
import Ethica.Proofs.DifferentResponsesTests

namespace Ethica.Proofs.IV.VariablePassionsTests

open I II III PartII PartIII BodilyDispositions FellowFeeling DifferentResponses
open III.DifferentResponsesTests VariablePassions
open II.DispositionTests (frame ideas account Trial date inputs acts ground)
open II.ImageTrials (setting eventIff d)

noncomputable section

/-- Only the two diagonal settings occur on the calendar.
In the other settings 1 can cease contributing. A background
rule then suffices for any occurrence still present. -/
def switched : CausalAccount frame where
  rule e req := account.rule e req ∨ (e ≠ 0 ∧ req = (· = 0))
  exerts w y e := acts w y e ∧ (y = 1 → ∃ s, w = date s ∧ s.1 = s.2)
  produces := by
    rintro e req (given|⟨_,rfl⟩) z key
    · exact account.produces _ _ given _ key
    exact .inl key
  external := by
    rintro e req (given|⟨ne,rfl⟩) z key
    · exact account.external _ _ given _ key
    exact fun eq => ne (eq.symm.trans key)
  present := fun w y e hit => account.present w y e hit.1
  covers := by
    intro w e live
    by_cases eq : e = 0
    · subst e
      exact ⟨inputs 0,.inl rfl,fun _ bad => (by unfold inputs at bad; omega)⟩
    refine ⟨_,.inr ⟨eq,rfl⟩,?_⟩
    rintro _ (rfl : _ = 0)
    exact ⟨live,by simp⟩
  sufficient := by
    rintro e req (given|⟨_,rfl⟩) w hit
    · exact account.sufficient _ _ given w (fun z key => (hit _ key).1)
    exact (hit 0 rfl).1

theorem unchanged (n z e) : switched.exerts (d.date n) z e ↔ account.exerts (d.date n) z e :=
  ⟨And.left,fun hit => ⟨hit,fun _ => ⟨setting n,rfl,by cases n <;> rfl⟩⟩⟩

theorem hitIff (n b x e : Nat) (ne : b ≠ 0) :
    contact events switched d.date n b x e ↔ contact events account d.date n b x e := by
  constructor
  · rintro ⟨event,diff,req,(law|⟨_,rfl⟩),body,cue,all⟩
    · exact ⟨event,diff,req,law,body,cue,fun z key => (all z key).1⟩
    exact (ne body).elim
  rintro ⟨event,diff,req,law,body,cue,all⟩
  exact ⟨event,diff,req,.inl law,body,cue,fun z key => (unchanged _ _ _).mpr (all z key)⟩

theorem transfer {o : Observer ideas (Option Trial)} {s : Trials o Nat}
    (same : s.date = d.date) (exactView : ∀ w, o.view (ideas.idea o.subject) w = w)
    (reg : s.Registered account o.subject) :
    s.Registered switched o.subject := by
  have step (n z e) : switched.exerts (s.date n) z e ↔ account.exerts (s.date n) z e :=
    same.symm ▸ unchanged n z e
  refine ⟨fun n => ⟨(reg.laws n).dated,?_,?_⟩,reg.felt,reg.vary⟩
  · intro x e who event
    obtain ⟨req,law,key,active⟩ := (reg.laws n).active _ _ who event
    exact ⟨req,.inl law,key,fun y yes => (step _ _ _).mpr (active y yes)⟩
  intro x e who event y active w eq
  change o.view (ideas.idea o.subject) (s.date n) = o.view (ideas.idea o.subject) w at eq
  rw [exactView,exactView] at eq
  change switched.exerts (s.date n) y e at active
  exact eq ▸ active

theorem standingIff (n e) :
    IdeaEvents.input switched (d.date n) 10 e ↔ IdeaEvents.input account (d.date n) 10 e := by
  constructor
  · rintro ⟨req,(law|⟨_,rfl⟩),key,active⟩
    · exact ⟨req,law,key,fun _ hz => (active _ hz).1⟩
    cases key
  rintro ⟨req,law,key,active⟩
  exact ⟨req,.inl law,key,fun _ hz => (unchanged _ _ _).mpr (active _ hz)⟩

theorem series : Series first switched 1 10 1 := by
  have eq (n e) : BodilyDispositions.received events switched d.date n 3 e ↔ BodilyDispositions.received events account d.date n 3 e :=
    exists_congr fun x => hitIff n 3 x e (by decide)
  refine ⟨?_,?_,fun t e hit => (hitIff _ _ _ _ (by decide : (3 : Nat) ≠ 0)).mpr
    (DifferentResponsesTests.varied.common t e ((eq t e).mp hit)),?_⟩
  · obtain ⟨family,all,inj⟩ := DifferentResponsesTests.varied.many
    exact ⟨family,fun j => by
      obtain ⟨n,hit⟩ := all j
      exact ⟨n,(eq _ _).mpr hit⟩,inj⟩
  · rintro ⟨family,all,inj⟩
    exact DifferentResponsesTests.varied.bound ⟨family,fun j => (eq _ _).mp (all j),inj⟩
  exact fun n e hit present => (eq _ _).mpr
    (DifferentResponsesTests.varied.confined n e ((eq _ _).mp hit) ((standingIff _ _).mp present))

theorem changeFirst (s : Trial) : switched.exerts (date s) 3 = (fun _ => True) := by
  funext e
  exact eq_true ⟨⟨.inr ⟨s,rfl,.inl (by decide)⟩,by simp⟩,by simp⟩

theorem silent (s : Trial) (ne : s.1 ≠ s.2) (e : Nat) :
    ¬ switched.exerts (date s) 1 e := by
  rintro ⟨_,restr⟩
  obtain ⟨u,eq,same⟩ := restr rfl
  have ident : s = u := Option.some.inj eq
  exact ne (ident.symm ▸ same)

theorem unused (e : Nat) (missing : ¬ DispositionTests.inputs e 10) (s : Trial) :
    ¬ ready switched 10 e (date s) := by
  rintro ⟨⟨_,(eq|⟨_,rfl⟩),key⟩,_⟩
  · exact missing ((show _ = DispositionTests.inputs e from eq) ▸ key)
  cases key

theorem checks (n e : Nat) (hit : contact events switched d.date n 3 1 e) :
    witnessed first switched 10 1 n e := by
  have eq := (eventIff n e).mp hit.1
  cases n
  · have six : e = 6 := eq
    subst e
    have on := (standingIff 0 6).mpr prepared.1
    refine ⟨fun _ => on,date (true,false),Prod.ext ?_ ?_,silent _ (by decide) _⟩
    · exact (changeFirst (setting 0)).trans (changeFirst _).symm
    apply propext
    obtain ⟨req,rule,used,active⟩ := on
    have also : switched.exerts (date (true,false)) 10 6 :=
      ⟨⟨.inr ⟨_,rfl,.inr (.inr (.inr rfl))⟩,by simp⟩,by simp⟩
    exact iff_of_true ⟨⟨_,rule,used⟩,active _ used⟩ ⟨⟨_,rule,used⟩,also⟩
  rename_i t
  have nine : e = 9 := eq
  subst e
  have off := unused 9 (by unfold DispositionTests.inputs; decide)
  refine ⟨fun yes => (off (setting _) yes).elim,date (false,true),Prod.ext ?_ ?_,
    silent _ (by decide) _⟩
  · exact (changeFirst (setting (t+1))).trans (changeFirst _).symm
  exact propext (iff_of_false (off (setting (t+1))) (off _))

theorem listenerCheck : witnessed second switched 10 1 0 4 := by
  have off := unused 4 (by unfold DispositionTests.inputs; decide)
  refine ⟨fun yes => (off (setting 0) yes).elim,date (false,true),Prod.ext ?_ ?_,
    silent _ (by decide) _⟩
  · funext e
    change switched.exerts (date (false,false)) 2 e = switched.exerts (date (false,true)) 2 e
    simp [switched,acts,DispositionTests.live,DispositionTests.state,date]
  exact propext (iff_of_false (off (setting 0)) (off _))

theorem twoContrasts :
    let p := book true
    (reply p first switched 10 1 0 6).hate 1 () ∧
    passive p switched 3 10 1 6 (first.date 0) ∧
    (reply p second switched 10 1 0 4).love 1 () ∧
    passive p switched 2 10 1 4 (second.date 0) ∧
    initial p switched 10 6 (first.date 0) ≠ initial p switched 10 4 (second.date 0) ∧
    ∃ t b, 0 < t ∧ contact events switched d.date t 3 1 b ∧
      (reply p first switched 10 1 t b).love 1 () ∧ passive p switched 3 10 1 b (first.date t) ∧
      initial p switched 10 6 (first.date 0) ≠ initial p switched 10 b (first.date t) :=
  IV.p33 opposed ground
    (transfer (s := first) rfl (fun _ => rfl) one)
    (transfer (s := second) rfl (fun _ => rfl) two)
    (by decide) rfl series
    ((hitIff _ _ _ _ (by decide : (3 : Nat) ≠ 0)).mpr
      (firstHit 0 6 ((eventIff _ _).mpr rfl)))
    ((hitIff _ _ _ _ (by decide : (2 : Nat) ≠ 0)).mpr (secondHit 0 4 rfl))
    ((standingIff _ _).mpr prepared.1) (mt (standingIff _ _).mp prepared.2)
    checks listenerCheck

/-- The bodily contrast gives IV.32's failure of agreement for
these self-descriptions, but the first observer can distinguish
all histories. We cannot infer ignorance of the cause. -/
theorem exactView :
    ¬ PassiveAgreement.agree (VariablePassions.state switched 3 10 6)
      (VariablePassions.state switched 2 10 4) (first.date 0) (second.date 0)
      (VariablePassions.test (book true) switched 10 1 6)
      (VariablePassions.test (book true) switched 10 1 4) ∧
    Profiles.Settled (OriginOfAction.view ImageTrials.observer)
      (VariablePassions.test (book true) switched 10 1 6) (first.date 0) :=
  ⟨VariablePassions.comparison twoContrasts.2.1 _ _ _,fun _ eq => congrArg _ eq⟩

/-- Restore the old account, with the same contributions at
every sampled date. Whenever recipient 3 is ready, contributor 1
is also ready. The first hatred survives, the passivity test fails. -/
theorem closed :
    (reply (book true) first account 10 1 0 6).hate 1 () ∧
    ¬ passive (book true) account 3 10 1 6 (first.date 0) := by
  have yes : account.exerts (first.date 0) 1 6 :=
    ⟨DispositionTests.alive _,by simp⟩
  refine ⟨opposite.2.2.1,fun pass => ?_⟩
  obtain ⟨u,eq,off⟩ := (passiveIff opposed yes).mp pass
  have same : account.exerts (first.date 0) 3 = account.exerts u 3 := congrArg Prod.fst eq
  have live : account.exerts u 3 6 :=
    Eq.mp (congrFun same 6) ⟨.inr ⟨_,rfl,.inl (by decide)⟩,by simp⟩
  obtain ⟨s,rfl,_⟩ := live.1.resolve_left (by decide)
  exact off ⟨DispositionTests.alive s,by simp⟩

end
end Ethica.Proofs.IV.VariablePassionsTests
