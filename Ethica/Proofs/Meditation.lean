import Ethica.Proofs.Flight
import Ethica.Proofs.ReasonEnd
import Ethica.Proofs.OriginCounts

namespace Ethica.Proofs.IV

open I II III PartIII III.OriginOfAction III.ActualEssence III.AwareEffort
open II.ConsequentIdeas SelfPreservation ReasonEnd
open III.OriginCounts (tally)

variable {X A W O F T N Act K B : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act K Prop}
  {q : Scope f Nat} {nature : X → W → N} {world : World X}
  {out : Output X K Prop} {members : X → Prop} {facts : W → F} {self : W → T}
  {panel : K → Prop} {verdict : Prop → (K → Prop) → Prop} {e d : Prop}
  {z : X} {ks : List K}

namespace Meditation

/-- An affirmative exercise lost upon omitting a particular
contributor. The test is on the law at the current inputs. -/
def relies (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K Prop)
    (z : X) (k : K) :=
  value t m (i.idea o.subject) k o.now ∧ ¬ without t m (i.idea o.subject) o.now z k

/-- Which claims does a practical exercise warrant? Require
truth wherever its present causal explanation is unchanged.
This extensive test makes no claim about psychological salience. -/
def warrants (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K Prop)
    (k : K) (claim : W → Prop) :=
  ∀ v, account t m (i.idea o.subject) k o.now = account t m (i.idea o.subject) k v → claim v

noncomputable def score (o : Observer i O) (t : History f W Act) (m : Mechanism f Act K Prop)
    (z : X) (ks : List K) (claim : W → Prop) :=
  tally (fun k => relies o t m z k ∧ warrants o t m k claim) ks

theorem positive {claim : W → Prop} :
    0 < score o t m z ks claim ↔ ∃ k ∈ ks, relies o t m z k ∧ warrants o t m k claim := by
  unfold score
  induction ks with
  | nil => simp [tally]
  | cons k ks ih =>
    classical
    by_cases yes : relies o t m z k ∧ warrants o t m k claim
    · exact ⟨fun _ => ⟨k,.head _,yes⟩,fun _ => by simp [tally,yes]; omega⟩
    rw [tally,ite_eq_right yes,Nat.zero_add,ih]
    exact ⟨fun ⟨j,mem,hit⟩ => ⟨j,.tail _ mem,hit⟩,by
      rintro ⟨j,mem,hit⟩
      exact ⟨j,(List.mem_cons.mp mem).resolve_left (fun eq => yes (eq ▸ hit)),hit⟩⟩

def alive (q : Scope f Nat) (x : X) (w : W) := q.present x w 0
def mortal (q : Scope f Nat) (x : X) (w : W) := ∃ n, Loss q x w 0 n

/-- Identify the quantifier change. Every particular deadline
can fail the test while mortality itself passes it. -/
theorem boundary {x : X} (life : ∀ k ∈ ks, relies o t m z k → warrants o t m k (alive q x)) :
    (∀ n, score o t m z ks (fun v => Loss q x v 0 n) = 0 ↔
      ∀ k ∈ ks, relies o t m z k → ∃ v, account t m (i.idea o.subject) k o.now =
        account t m (i.idea o.subject) k v ∧ q.present x v n) ∧
    (score o t m z ks (mortal q x) = 0 ↔
      ∀ k ∈ ks, relies o t m z k → ∃ v, account t m (i.idea o.subject) k o.now =
        account t m (i.idea o.subject) k v ∧ ∀ n, q.present x v n) := by
  constructor
  · intro n
    constructor
    · intro zero k mem act
      apply Classical.byContradiction
      intro no
      exact (Nat.ne_of_gt (positive.mpr ⟨k,mem,act,fun v same =>
        ⟨life k mem act v same,fun hit => no ⟨v,same,hit⟩⟩⟩)) zero
    intro openEnd
    apply Nat.eq_zero_of_not_pos
    intro pos
    obtain ⟨k,mem,act,claim⟩ := positive.mp pos
    obtain ⟨v,same,hit⟩ := openEnd k mem act
    exact (claim v same).2 hit
  constructor
  · intro zero k mem act
    apply Classical.byContradiction
    intro no
    apply Nat.ne_of_gt _ zero
    refine positive.mpr ⟨k,mem,act,fun v same => ?_⟩
    exact Classical.byContradiction fun none => no ⟨v,same,fun n =>
      Classical.byContradiction fun off => none ⟨n,life k mem act v same,off⟩⟩
  intro openEnd
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨k,mem,act,claim⟩ := positive.mp pos
  obtain ⟨v,same,hit⟩ := openEnd k mem act
  obtain ⟨n,_,no⟩ := claim v same
  exact no (hit n)

/-- IV.63, on the same information as the rational action.
The expected harm can vary without any change in the explanation
of *any* tested exercise. This excludes guidance by the resolved
stakes, while allowing fear to accompany the action. -/
theorem risk {Y C : Type} {c : Scene Y} {j : Judgment W B Bool}
    {past : III.Omen.History C Bool} {n : Nat} {cue : C → Prop} {date : Int}
    (episode : Flight.fear c j past n cue date o.now) (restore : c.restores)
    (signal : ∀ v, j.signal o.now = j.signal v → view o o.now = view o v)
    (reason : Reason o facts) (tests : Panel o q t m out self facts panel) :
    ¬ III.activeAffect (Flight.full c j) j.signal o.now (Flight.fear c j past n cue date) ∧
    ∃ u v, j.signal u = j.signal o.now ∧ j.signal v = j.signal o.now ∧
      Flight.stake c j u < Flight.stake c j v ∧
      ∀ k, panel k → account t m (i.idea o.subject) k u = account t m (i.idea o.subject) k v := by
  obtain ⟨u,v,left,right,lt⟩ := Flight.split _ _ _ _ _ _ episode
    (Flight.response _ _ _ _ _ _ episode restore).2.1
  refine ⟨(Flight.prior _ _ _ _ _ _ episode restore (Flight.full c j)
    (fun _ _ _ _ eq => congrArg Prod.snd eq)).2,u,v,left,right,lt,fun k test => ?_⟩
  have known := (GuidedLife.infer reason (tests.rule _ test)).settled
  exact (known u (signal u left.symm)).symm.trans (known v (signal v right.symm))

end Meditation
open Meditation

/-- IV.67 on what the rational exercises in a practical comparison
warrant. A favourable verdict lost by removing a supplier, and
unchanged when only the ulterior purpose changes, gives the
positive exercise. III.8 supplies arbitrarily long alternatives.
To use them in deliberation, require the present evidence to
retain their horizons. -/
theorem meditation (h : Ground f) (op : Operation p t m)
    (law : Laws q nature world out (i.idea o.subject) members)
    (here : q.present (i.idea o.subject) o.now 0) (reason : Reason o facts)
    (tests : Panel o q t m out self facts panel)
    (sample : ∀ k, k ∈ ks ↔ panel k)
    (more : ReasonEnd.monotone panel verdict)
    (yes : verdict e (fun k => value t m (i.idea o.subject) k o.now))
    (no : ¬ verdict d (without t m (i.idea o.subject) o.now z))
    (control : verdict d (fun k => value t m (i.idea o.subject) k o.now))
    (dated : ∀ v n, q.present (i.idea o.subject) v n ↔ q.present o.subject v n)
    (live : ∀ k, panel k → ∀ v, value t m (i.idea o.subject) k v →
      q.present (i.idea o.subject) v 0)
    (retains : ∀ v, nature (i.idea o.subject) o.now = nature (i.idea o.subject) v →
      q.present (i.idea o.subject) v 0 → ∀ n, q.present (i.idea o.subject) v n →
        ∃ w, view o o.now = view o w ∧ q.present (i.idea o.subject) w n) :
    let x := i.idea o.subject
    (∃ k ∈ ks, relies o t m z k ∧ Reason o (account t m x k) ∧
      OwnLaws.byNature t m self o.now x k ∧ effort q t m out x o.now k ∧
      (∃ y, indefinite q nature t m out x y k o.now) ∧
      f.cause z x ∧ ∃ l, m.uses (z,l) (x,k) ∧ clear o t m z l) ∧
    0 < score o t m z ks (alive q o.subject) ∧
    ∀ n, score o t m z ks (fun v => Loss q o.subject v 0 n) = 0 := by
  intro x
  obtain ⟨every,k,hit,on,off,known,act,cause⟩ :=
    p26 h op law here reason tests more yes no (fun _ => control)
  obtain ⟨_,mine,_,lasting⟩ := every k hit on
  have life (j) (mem : j ∈ ks) (use : relies o t m z j) :
      warrants o t m j (alive q o.subject) := by
    intro v same
    exact (dated v 0).mp (live j ((sample j).mp mem) v (Eq.mp (congrArg Prod.fst same) use.1))
  have mem := (sample k).mpr hit
  refine ⟨⟨k,mem,⟨on,off⟩,known,mine,act,lasting,cause⟩,
    positive.mpr ⟨k,mem,⟨on,off⟩,life _ mem ⟨on,off⟩⟩,
    fun n => ((Meditation.boundary life).1 n).mpr ?_⟩
  obtain ⟨_,_,_,_,_,long⟩ := lasting
  obtain ⟨v,same,_,through⟩ := long n
  obtain ⟨w,seen,present⟩ := retains v same (through 0 (Nat.zero_le n)).2.1
    n (through n (Nat.le_refl _)).2.1
  exact fun j key _ => ⟨w,(GuidedLife.infer reason (tests.rule _ ((sample _).mp key))).settled
    w seen,(dated w n).mp present⟩

end Ethica.Proofs.IV
