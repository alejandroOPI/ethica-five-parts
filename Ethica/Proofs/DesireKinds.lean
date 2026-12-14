import Ethica.Proofs.AffectKinds
import Ethica.Proofs.StrivingAwareness

namespace Ethica.Proofs.III.Desire

open PartIII

variable {X S A W H Rule Move N B T P O K V : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : Life world S Move}

variable (d : Dynamics l o N) (x : X)

/-- Read the determination to act in Definitions of the Affects I
as the contribution made by a striving disposition in this setting.
A partner may be absent. The outcome after interference is separate. -/
def directed (setting : Option X) (a : Move) :=
  ∃ n, Striving d x n ∧ d.response n setting = a

def disposition := d.response (d.essence x)

theorem direction (b : Embodiment l o p) (c : Option X) (a : Move) :
    (directed d x c a ↔ disposition d x c = a) ∧
    (directed d x c a ↔ Exertion d x c a) := by
  have exactAct : directed d x c a ↔ disposition d x c = a := by
    constructor
    · rintro ⟨n,strive,act⟩
      exact (congrFun ((strivingMoves d b x (d.response n)).mp strive) c).symm.trans act
    · exact fun act => ⟨_,(strivingMoves d b x _).mpr rfl,act⟩
  exact ⟨exactAct,exactAct.trans (contribution d b x c a).symm⟩

theorem same (b : Embodiment l o p) (d' : Dynamics l o N) (y : X) (c k : Option X) :
    directed d x c = directed d' y k ↔ disposition d x c = disposition d' y k := by
  constructor
  · intro eq
    apply (direction d x b c _).1.mp
    rw [eq]
    exact (direction d' y b k _).1.mpr rfl
  · intro eq
    funext a
    exact propext (by rw [(direction d x b c a).1,(direction d' y b k a).1,eq])

/-- III.56. Even if feeling kinds match object kinds exactly,
an act can merge kinds twice. Distinct feelings may present the
same setting, or the subject can act alike in different settings.
Only the realized settings matter. -/
theorem objects (b : Embodiment l o p) {nature : B → T} {feeling : B → V}
    (fit : Matching nature feeling) (prompt : V → Option X) :
    Matching nature (fun z => directed d x (prompt (feeling z))) ↔
      PartII.Determines (fun z => prompt (feeling z)) feeling ∧
      ∀ i j, prompt (feeling i) ≠ prompt (feeling j) →
        disposition d x (prompt (feeling i)) ≠ disposition d x (prompt (feeling j)) := by
  constructor
  · intro matchAct
    constructor
    · intro i j eq
      exact (fit i j).mpr ((matchAct i j).mp (congrArg (directed d x) eq))
    · intro i j different eq
      have one := (matchAct i j).mp ((same d x b d x _ _).mpr eq)
      exact different (congrArg prompt ((fit i j).mpr one))
  · rintro ⟨kept,react⟩ i j
    constructor
    · intro eq
      exact (fit i j).mp (kept i j (Classical.byContradiction fun ne =>
        react i j ne ((same d x b d x _ _).mp eq)))
    · intro eq
      exact congrArg (fun w => directed d x (prompt w)) ((fit i j).mpr eq)

variable {i : II.Ideas f} {m : II.Mind i} (e : II.Experience m K) (state : K → S)

/-- III.9 yields awareness of the striving in each compatible case.
Knowing which act calls for more. Precisely the responses to possible
settings must coincide. The settings themselves can remain unknown. -/
theorem conscious (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) (affected : ∃ a, m.event m.body a)
    (j : II.Judgment K (X → Prop) V) (signal : j.signal = II.Reflection e)
    (setting : K → Option X) :
    Recognizes d e state j.signal (d.essence m.mind) ∧
    II.KnowsFrom j.signal e.here (fun t =>
      ∃ a, directed d m.mind (setting t) a ∧ l.alive m.mind (l.step (state t) a)) ∧
    ((∃ a, II.KnowsFrom j.signal e.here (fun t => directed d m.mind (setting t) a)) ↔
      ∀ t, j.signal e.here = j.signal t →
        disposition d m.mind (setting e.here) = disposition d m.mind (setting t)) := by
  have effort := ((awarenessMoves d e state b live c locality remove affected j signal).2.2.1 _).mpr rfl
  refine ⟨effort,?_,?_⟩
  · intro t eq
    have act := (direction d m.mind b (setting t) _).1.mpr rfl
    have safe := ((direction d m.mind b _ _).2.mp act).2
    have active := ((continuesProfile d b _ _ _).mp (effort t eq)).1
    exact ⟨_,act,safe.2 _ active⟩
  · constructor
    · rintro ⟨a,known⟩ t eq
      exact ((direction d m.mind b _ _).1.mp (known _ rfl)).trans
        ((direction d m.mind b _ _).1.mp (known _ eq)).symm
    · exact fun all => ⟨_,fun t eq => (direction d m.mind b _ _).1.mpr (all t eq).symm⟩

/-- The observed part of the disposition. Indexing by the offered
setting preserves which act belongs to which occasion. -/
def sampled (available : Option X → Prop) :=
  fun c : {c // available c} => directed d x c.val

/-- Change how the law is applied to a partner, leaving the order,
its action laws, the life test and all safeguards intact. -/
def redirect (r : Option X → Option X) : Dynamics l o N where
  essence := d.essence
  response n c := d.response n (r c)
  perform rule c := d.perform rule (r c)
  nature g y divine := funext fun c => congrFun (d.nature g y divine) (r c)
  internal w y rule acts c := d.internal w y rule acts (r c)

/-- III.57 in the domain of dispositions. Given one genuine
difference of response, no proper range of encounters suffices
uniformly across interpretations of the same action laws. -/
theorem coverage (b : Embodiment l o p) (available : Option X → Prop)
    (varied : ∃ u v, disposition d x u ≠ disposition d x v) :
    Matching (fun other : Dynamics l o N => disposition other x)
      (fun other => sampled other x available) ↔ ∀ c, available c := by
  constructor
  · intro complete k
    apply Classical.byContradiction
    intro missing
    classical
    obtain ⟨u,v,ne⟩ := varied
    let left := redirect d (fun _ => u)
    let right := redirect d (fun c => if c = k then v else u)
    have agree : sampled left x available = sampled right x available := by
      funext c
      apply (same left x b right x _ _).mpr
      have diff : c.val ≠ k := fun eq => missing (eq ▸ c.property)
      simp only [left,right,redirect,disposition,ite_eq_right diff]
    have eq := congrFun ((complete left right).mp agree) k
    apply ne
    simpa only [left,right,redirect,disposition,ite_true] using eq
  · intro all left right
    constructor
    · intro agree
      funext c
      exact (same left x b right x c c).mp (congrFun agree ⟨c,all c⟩)
    · intro agree
      funext c
      exact (same left x b right x c.val c.val).mpr (congrFun agree _)

/-- For a known finite family, one can do better. Each new subject
can agree on the existing tests with at most one earlier kind. One
additional setting suffices to separate that kind if necessary. -/
theorem finiteTests (b : Embodiment l o p) (family : B → Dynamics l o N)
    (subject : B → X) (group : List B) (nonempty : group ≠ []) :
    ∃ tests : List (Option X), tests.length < group.length ∧
      ∀ u ∈ group, ∀ v ∈ group,
        sampled (family u) (subject u) (· ∈ tests) =
        sampled (family v) (subject v) (· ∈ tests) ↔
        disposition (family u) (subject u) = disposition (family v) (subject v) := by
  let profile := fun i => disposition (family i) (subject i)
  let equal := fun (cs : List (Option X)) (i j : B) =>
    ∀ c ∈ cs, profile i c = profile j c
  have enough : ∃ cs : List (Option X), cs.length < group.length ∧
      ∀ i ∈ group, ∀ j ∈ group, equal cs i j → profile i = profile j := by
    induction group with
    | nil => contradiction
    | cons x rest ih =>
      by_cases blank : rest = []
      · subst rest
        exact ⟨[],Nat.zero_lt_one,by simp⟩
      obtain ⟨cs,short,sep⟩ := ih blank
      have add : ∃ ts : List (Option X), ts.length ≤ cs.length + 1 ∧ cs ⊆ ts ∧
          ∀ j ∈ rest, equal ts x j → profile x = profile j := by
        by_cases shared : ∃ y ∈ rest, equal cs x y
        · obtain ⟨y,old,agrees⟩ := shared
          have one (j) (inList : j ∈ rest) (also : equal cs x j) : profile y = profile j :=
            sep y old j inList (fun c mem => (agrees c mem).symm.trans (also c mem))
          by_cases all : profile x = profile y
          · exact ⟨cs,Nat.le_succ _,fun _ h => h,fun j mem also => all.trans (one j mem also)⟩
          have diff : ∃ c, profile x c ≠ profile y c := Classical.byContradiction fun no =>
            all (funext fun c => Classical.byContradiction fun eq => no ⟨c,eq⟩)
          obtain ⟨c,miss⟩ := diff
          refine ⟨c :: cs,Nat.le_refl _,fun _ h => List.mem_cons_of_mem _ h,?_⟩
          intro j mem both
          have earlier := one j mem (fun k h => both k (List.mem_cons_of_mem _ h))
          exact (miss ((both c (by simp)).trans (congrFun earlier.symm c))).elim
        · exact ⟨cs,Nat.le_succ _,fun _ h => h,fun j mem yes => (shared ⟨j,mem,yes⟩).elim⟩
      obtain ⟨ts,len,keeps,first⟩ := add
      refine ⟨ts,by simp; omega,?_⟩
      intro i mem j inside agree
      rcases List.mem_cons.mp mem with rfl|old <;> rcases List.mem_cons.mp inside with rfl|other
      · rfl
      · exact first _ other agree
      · exact (first _ old (fun c h => (agree c h).symm)).symm
      · exact sep _ old _ other (fun c h => agree c (keeps h))
  obtain ⟨cs,size,works⟩ := enough
  refine ⟨cs,size,?_⟩
  intro u h v k
  constructor
  · intro agree
    exact works u h v k (fun c mem =>
      (same _ _ b _ _ c c).mp (congrFun agree ⟨c,mem⟩))
  · intro eq
    funext c
    exact (same _ _ b _ _ c.val c.val).mpr (congrFun eq _)

end Ethica.Proofs.III.Desire
