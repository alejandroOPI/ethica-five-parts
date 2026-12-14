import Ethica.Proofs.ExtremeRevision
import Ethica.Proofs.GuidedLife
import Ethica.Proofs.OriginCounts
import Ethica.Proofs.Certainty

namespace Ethica.Proofs.IV

open I II III PartIII PartIV II.ConsequentIdeas III.ActualEssence III.AwareEffort
open III.OriginCounts (tally)
open III.OriginOfAction SelfPreservation GuidedLife OwnLaws

variable {X A W O F T N Act K B : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act K Prop}
  {q : Scope f Nat} {out : Output X K Prop} {j : Judgment W B Nat}
  {x : X} {k : K} {xs : List K} {self : W → T} {facts : W → F}

namespace WeakestMind

/-- Count positive returns in the sense of IV.20. Use a list
without repetitions to count distinct exercises. -/
def rated (j : Judgment W B Nat) (q : Scope f Nat) (t : History f W Act)
    (m : Mechanism f Act K Prop) (out : Output X K Prop) (x : X) (xs : List K) :=
  ∀ v, j.reality v = tally (effort q t m out x v) xs

/-- Preserve possible *totals*. The appraisal need not determine
the practical view, or even which questions have positive answers. -/
def compatible (o : Observer i O) (j : Judgment W B Nat) :=
  ∀ n, SelfError.possible j o.now n → ∃ v, view o o.now = view o v ∧ j.reality v = n

theorem follows (evidence : ∀ v, j.signal o.now = j.signal v → view o o.now = view o v) :
    compatible o j := by
  rintro _ ⟨v,same,rfl⟩
  exact ⟨v,evidence v same.symm,rfl⟩

theorem count (P : K → Prop) (xs : List K) :
    tally P xs ≤ xs.length ∧
    (tally P xs = xs.length ↔ ∀ k ∈ xs, P k) ∧
    (tally P xs = 0 ↔ ∀ k ∈ xs, ¬ P k) := by
  induction xs with
  | nil => simp [tally]
  | cons k xs ih =>
    rw [List.forall_mem_cons,List.forall_mem_cons,← ih.2.1,← ih.2.2]
    by_cases on : P k <;> simp [tally,on] <;> omega

private theorem gap (P Q L : K → Prop) (xs : List K)
    (diff : ∀ k ∈ xs, ¬ (P k ↔ Q k) → L k) :
    error (tally P xs) (tally Q xs) ≤ tally L xs := by
  induction xs with
  | nil => simp [tally,error]
  | cons k xs ih =>
    have later := ih (fun y hy => diff y (.tail _ hy))
    have here := diff k (.head _)
    unfold error at later ⊢
    by_cases a : P k <;> by_cases b : Q k <;> by_cases c : L k <;>
      simp [a,b,c,tally] at here ⊢ <;> omega

theorem answer (h : Ground f) (op : Operation p t m) (back : returnsOn q out x k)
    (w : W) : effort q t m out x w k ↔ value t m x k w = True :=
  (output back).trans (readIff h op w x k True)

/-- Every unit of discrepancy costs at least one passive exercise.
There can be more, including offsetting mistakes. -/
theorem lowerAt {n : Nat} (h : Ground f) (op : Operation p t m)
    (scale : rated j q t m out x xs) (matchTotals : compatible o j)
    (back : ∀ k ∈ xs, returnsOn q out x k) (supported : SelfError.possible j o.now n) :
    error n (j.reality o.now) ≤
      tally (passion o t m x) xs := by
  obtain ⟨v,same,eq⟩ := matchTotals _ supported
  rw [← eq,scale v,scale o.now]
  apply gap
  intro k test diff
  refine ⟨v,same,fun equal => diff ?_⟩
  rw [answer h op (back _ test),answer h op (back _ test),show value t m x k o.now = value t m x k v from congrArg Prod.fst equal]

theorem lower (h : Ground f) (op : Operation p t m)
    (scale : rated j q t m out x xs) (matchTotals : compatible o j)
    (back : ∀ k ∈ xs, returnsOn q out x k) :
    error (SelfError.estimate j o.now) (j.reality o.now) ≤
      tally (passion o t m x) xs :=
  lowerAt h op scale matchTotals back (SelfError.facts j o.now).2

open ExtremeRevision in
/-- On the stepwise reading of IV.55 the final rating need
not be the initial report. Even starting from the truth,
reaching the opposite end suffices to make every test passive. -/
theorem stepwise (h : Ground f) (op : Operation p t m)
    (scale : rated j q t m out x xs) (matchTotals : compatible o j)
    (back : ∀ k ∈ xs, returnsOn q out x k)
    {fuel : Nat} {pride : Bool} (start : j.reality o.now = level xs.length pride 0)
    (reached : steps j o.now xs.length fuel pride = xs.length) :
    tally (passion o t m x) xs = xs.length := by
  have blind := criterion.mpr ((extremeRevision j o.now xs.length fuel pride start).mp reached).2
  have found := blind (level xs.length pride xs.length)
    (by cases pride <;> simp [level])
  have bound := lowerAt h op scale matchTotals back found
  rw [start] at bound
  apply Nat.le_antisymm (count _ _).1
  cases pride <;> simpa [level,error] using bound

/-- IV.55's full ignorance suffices even if the interpretation
itself is lucky. Only the two endpoints are used. -/
theorem alternatives (blind : ExtremeRevision.ignorant j o.now xs.length)
    (scale : rated j q t m out x xs) (matchTotals : compatible o j) :
    ∃ u v, view o o.now = view o u ∧ view o o.now = view o v ∧
      ∀ k ∈ xs, ¬ effort q t m out x u k ∧ effort q t m out x v k := by
  obtain ⟨u,left,off⟩ := matchTotals _ (blind 0 (Nat.zero_le _))
  obtain ⟨v,right,on⟩ := matchTotals _ (blind _ (Nat.le_refl _))
  rw [scale] at off on
  exact ⟨u,v,left,right,fun k test =>
    ⟨(count _ _).2.2.mp off k test,(count _ _).2.1.mp on k test⟩⟩

/-- The first step of IV.56. An unresolved total means
ignorance of the exercise of the foundation. IV.22 identifies
the powers themselves when affirmative inputs are controlled.
That identification requires live histories. -/
theorem foundation {nature : X → W → N} {world : World X} {members : X → Prop}
    (h : Ground f) (op : Operation p t m) (law : Laws q nature world out x members)
    (back : ∀ k, returnsOn q out x k)
    (control : ∀ v, q.present x v 0 → ∀ k, effort q t m out x v k →
      SelfPreservation.controls q t m x self v k)
    (live : ∀ v, view o o.now = view o v → q.present x v 0)
    (scale : rated j q t m out x xs) (matchTotals : compatible o j)
    (bad : SelfError.estimate j o.now ≠ j.reality o.now) :
    ¬ Profiles.Settled (view o) (striving q t m out x) o.now ∧
    ¬ Profiles.Settled (view o) (own q t m x self) o.now := by
  obtain ⟨v,same,eq⟩ := matchTotals _ (SelfError.facts j o.now).2
  have differs : effort q t m out x o.now ≠ effort q t m out x v := by
    intro equal
    apply bad
    rw [← eq,scale,scale,equal]
  have off := mt (FirstVirtue.recover h op law back (live _ rfl) (live _ same)).mpr differs
  obtain ⟨base,_⟩ := p22 h op law back self control (live _ rfl)
  refine ⟨fun fixed => off (fixed v same),fun fixed => ?_⟩
  have other : FirstVirtue.same q x (own q t m x self) o.now v := ⟨live _ same,fixed _ same⟩
  rw [base] at other
  exact off other.2

/-- The local IV.24 test in the direction needed. It suffices
for the same self-description to cover the rational inputs.
No premise that the mind already knows its own power is used. -/
theorem reflects (h : Ground f) (op : Operation p t m) (d : Form.Display o)
    (reason : Reason o facts) (enough : covers t m self facts o.now x k)
    (virtue : byNature t m self o.now x k) (n : Nat) :
    d.knowsAgain (fun w => account t m x k o.now = account t m x k w) n o.now := by
  have guided := (inputsIff h op).mpr (transfer h op enough ((criterion h op).mp virtue))
  exact (Certainty.reflectionIff d (fun _ => account t m x k o.now)
    (account t m x k) n _).mpr ⟨rfl,understanding h op reason guided⟩

end WeakestMind

open WeakestMind

/-- IV.56 and its corollary for the measured exercises. Full
error is already enough. There is no assumption of intermediate
estimates, or of a monotone response of any particular key. -/
theorem weakestMind (h : Ground f) (op : Operation p t m) (d : Form.Display o)
    (scale : rated j q t m out (i.idea o.subject) xs)
    (matchTotals : compatible o j)
    (maximum : error (SelfError.estimate j o.now) (j.reality o.now) = xs.length)
    (back : ∀ k ∈ xs, returnsOn q out (i.idea o.subject) k)
    (reason : Reason o facts)
    (enough : ∀ k ∈ xs, covers t m self facts o.now (i.idea o.subject) k) :
    let x := i.idea o.subject
    tally (passion o t m x) xs = xs.length ∧
    tally (byNature t m self o.now x) xs = 0 ∧
    ∀ k ∈ xs, passion o t m x k ∧ ¬ guides facts t m x k o.now ∧
      ¬ byNature t m self o.now x k ∧
      (∃ z l, m.uses (z,l) (x,k) ∧ ¬ clear o t m z l) ∧
      ∀ n, ¬ d.knowsAgain (fun w => account t m x k o.now = account t m x k w) n o.now := by
  intro x
  have bound := lower h op scale matchTotals back
  rw [maximum] at bound
  have full := Nat.le_antisymm (count _ _).1 bound
  have each := (count _ _).2.1.mp full
  have no (k) (test : k ∈ xs) : ¬ action o t m x k := by
    obtain ⟨v,same,diff⟩ := each k test
    exact fun act => diff (act v same)
  have unknown (k) (test : k ∈ xs) (n : Nat) :
      ¬ d.knowsAgain (fun w => account t m x k o.now = account t m x k w) n o.now :=
    fun yes => no k test ((Certainty.reflectionIff d (fun _ => account t m x k o.now)
      (account t m x k) n _).mp yes).2
  have none (k) (test : k ∈ xs) : ¬ byNature t m self o.now x k :=
    fun virtue => unknown k test 0 (reflects h op d reason (enough k test) virtue 0)
  exact ⟨full,(count _ _).2.2.mpr none,fun k test => ⟨each k test,
    fun guided => no k test (understanding h op reason guided),none k test,
    (origins h op o x k).2.mp (each k test),unknown k test⟩⟩

end Ethica.Proofs.IV
