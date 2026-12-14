import Ethica.Proofs.SelfLove
import Ethica.Proofs.Renewal
import Ethica.Proofs.Agreement

namespace Ethica.Proofs.V

open PartIII

variable {X A W H Rule T Move N S O D : Type} {f : I.Frame X A W} {i : II.Ideas f}
  {world : World X} {l : III.Life world T Move} {o : I.Order f H Rule}
  {p : I.Production f} (d : III.Dynamics l o N) (mind : S → II.Mind i)
  (story : ∀ s, Biography (mind s))

/-- A content of love, independently of any particular renewal.
Require an actual realization in each history to avoid vacuity. -/
def enduring (p : I.Production f) (g : X) (s : S) (q : S → Prop) :=
  ∃ k : Inquiry p S, q = creditedInsight d Inquiry.select g k s ∧
    (∀ w, realizedView d mind w (coreView d mind)) ∧
    ∀ w view, realizedView d mind w view → intellectualLove d Inquiry.select g view k s

include story in
/-- With binary inquiries available, a positive report can be the
content of enduring love exactly when a difference in the answer
requires a difference in the powers of the body. -/
theorem enduringIff (b : III.Embodiment l o p)
    {g : X} (r : I.Root f g) (pair : responseContrast d p) (s : S) (q : S → Prop) :
    enduring d mind p g s q ↔ q s ∧ PartII.Determines (coreView d mind) q := by
  classical
  constructor
  · rintro ⟨k,rfl,real,always⟩
    exact (III.judgedIff _ _ _).mp ((possessionIff _ _ _).mp
      (always o.initial _ (real o.initial)))
  · rintro ⟨yes,reads⟩
    obtain ⟨k,eq,localTest,stable⟩ := binaryInquiry d b.ground r pair s q yes
    let one := fun _ : Unit => k.select
    let attrs : Aspects p one := ⟨fun _ => k.aspect,fun _ => k.mode,fun _ => k.expresses⟩
    have studies (j) : representedLaw d mind story one g (fun _ _ => True) j := by
      apply (intuitionIff d mind story one b localTest attrs r (commonAbsence _ _ b.ground.cognition) j).2.mpr
      apply (explanationIff _ _ (d.essence g)).mpr
      exact fun u v same => congrArg d.essence (stable u v (reads u v same))
    obtain ⟨real,always⟩ := p33 d one mind story b localTest attrs r studies
    exact ⟨k,eq,real,fun w view rule => (always w view rule).1 () s⟩

theorem survivesList {n : Nat} (ideas : Fin n → X)
    (distinct : ∀ a b, ideas a = ideas b → a = b)
    (blocked : List X) (room : blocked.length < n) :
    ∃ j, ideas j ∉ blocked := by
  apply Classical.byContradiction
  intro lost
  have diff : ((List.finRange n).map ideas).Nodup :=
    List.Pairwise.map ideas (fun a b ne eq => ne (distinct a b eq)) (List.nodup_finRange n)
  have subset : (List.finRange n).map ideas ⊆ blocked := by
    intro y mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact Classical.byContradiction fun no => lost ⟨j,no⟩
  have bound := diff.length_le_of_subset subset
  simp only [List.length_map,List.length_finRange] at bound
  exact Nat.not_lt_of_ge bound room

variable {m : II.Mind i} (e : II.Experience m S) (profile : S → D) (old : S → O)

/-- The very judgment learned in reflection is also a standing
intellectual act. Its affect is recalled with maximal frequency
in the practice of considering the causes of each presentation. -/
def greatestPart (p : I.Production f) (a g : X) :=
  ∃ q, credited e profile old (II.Reflection e) (study m) a g q ∧
    chief (vivid e profile old a g (review i)) ∧ enduring d mind p g e.here q

/-- The same experience mediates the new profile and the strictly poorer earlier view. -/
structure ReflectiveAccess : Prop where
  c : II.Correspondence e
  locality : II.Supervenes e
  remove : II.Removable e m.body
  observes : PartII.Determines profile (II.Reflection e)
  keeps : PartII.Determines (II.Reflection e) old
  unsettled : ¬ III.knows old e.here (fun s => e.live s m.mind)

include story in
theorem commonContent (b : III.Embodiment l o p)
    (pair : responseContrast d p)
    (access : ReflectiveAccess e profile old)
    {a : X} (event : m.event m.body a)
    (reads : PartII.Determines (coreView d mind) (fun t => e.occurs t a)) :
    ∃ g, I.Root f g ∧ greatestPart d mind e profile old p a g := by
  obtain ⟨c,locality,remove,observes,keeps,unsettled⟩ := access
  obtain ⟨g,r,felt,chiefLove⟩ := p16 e profile old b.ground p c locality remove
    observes keeps unsettled event
  obtain ⟨_,_,_,_,_,ref⟩ := felt
  have actual := (e.actual _).mpr event
  have known : III.knows (II.Reflection e) e.here (fun t => e.occurs t a) :=
    fun t same => Eq.mp (III.reflectedEvent e a _ t same) actual
  have new : ¬ III.knows old e.here (fun t => e.occurs t a) := by
    intro prior
    apply unsettled
    exact fun t same => ((II.unitedPresence e b.ground c).1.2.2 t).mpr
      (e.source _ _ _ (prior t same) (e.own a event))
  exact ⟨g,r,_,⟨⟨known,new⟩,fun _ _ eq => III.reflectedEvent e a _ _ (observes _ _ eq),
    fun _ => id,ref⟩,chiefLove,
    (enduringIff d mind story b r pair e.here _).mpr ⟨actual,reads⟩⟩

variable (effect : Move → X)

/-- In a standardized trial the same partner is presented to
each possible body. A dated accident need not pass this test. -/
def trial (a k : X) (s : S) :=
  effect (coreView d mind s (some k)) = a

def rehearses (t : T) (a g : X) :=
  enact l m.body (trial d mind effect a) i effect
    (fun z s => z = i.idea a → e.occurs s a) t g [i.idea m.body,i.idea a]

theorem trialRead {a k : X} {t : T} (working : IV.working l m.body t k)
    (accurate : ∀ s, e.occurs s a ↔ trial d mind effect a k s) :
    IV.Run (available l m.body (trial d mind effect a) t) (fun s => e.occurs s a) := by
  apply (IV.executable _ _).mpr
  intro s u same
  change e.occurs s a = e.occurs u a
  rw [propext (accurate s),propext (accurate u)]
  exact propext ⟨fun yes => (Eq.mp (congrFun same k) ⟨working,yes⟩).2,
    fun yes => (Eq.mpr (congrFun same k) ⟨working,yes⟩).2⟩

/-- Inspect the actual second instruction. It must distinguish
the event even after the state change caused by the first. -/
theorem rehearsalReads {a g : X} {t : T} (plan : rehearses d mind e effect t a g) :
    PartII.Determines (coreView d mind) (fun s => e.occurs s a) := by
  obtain ⟨move,_,_,_,_,_,_,second,_⟩ := plan
  have reads := (IV.executable _ _).mp ((IV.exerciseIff _ _).mp second)
  intro s u same
  have inputs : available l m.body (trial d mind effect a) (l.step t move) s =
      available l m.body (trial d mind effect a) (l.step t move) u := by
    funext k
    unfold available trial
    rw [same]
  exact propext ⟨fun h => (Eq.mp (reads s u inputs) (fun _ => h)) rfl,
    fun h => (Eq.mpr (reads s u inputs) (fun _ => h)) rfl⟩

/-- Breadth, interference and the standard trial refer to the same list of bodily events. -/
structure WorkingRepertoire {t : T} {n : Nat} {events : Fin n → X} {blocked : List X} : Prop where
  varied : ∀ j k, events j = events k → j = k
  occurs : ∀ j, m.event m.body (events j)
  room : blocked.length < n
  tests : ∀ a, m.event m.body a → m.sees (i.idea a) → i.idea a ∉ blocked →
      ∃ k, IV.working l m.body t k ∧ ∀ s, e.occurs s a ↔ trial d mind effect a k s

include story in
/-- Compare breadth of aptitude with an explicit bound on
interference. Count unavailable ideas, not eternal constituents.
Each unblocked perception has a working test in a standard trial.
No ordering of the two successive instructions is postulated. -/
theorem p39 (b : III.Embodiment l o p)
    (pair : responseContrast d p)
    (access : ReflectiveAccess e profile old)
    (all : IV.exhaustive l)
    (same : (mind e.here).body = m.body) (self : world.internalTo m.body m.body)
    (source : ∀ x u, l.internal x u → l.source x u)
    (rest : effect (coreView d mind e.here none) = m.body)
    (t : T) {n : Nat} (events : Fin n → X) (blocked : List X)
    (range : WorkingRepertoire d mind e effect (t := t) (events := events) (blocked := blocked)) :
    ∃ a g, m.event m.body a ∧ i.idea a ∉ blocked ∧ I.Root f g ∧
      rehearses d mind e effect t a g ∧ greatestPart d mind e profile old p a g := by
  obtain ⟨varied,occurs,room,tests⟩ := range
  obtain ⟨_,ideas,seen,image,diff⟩ :=
    IV.largerRepertoire m b.ground room events varied occurs id (fun _ => Nat.lt_succ_self _)
  obtain ⟨j,free⟩ := survivesList ideas diff blocked room
  have noticed := seen j
  rw [image j] at free noticed
  let a := events j
  have event : m.event m.body a := occurs j
  obtain ⟨k,working,correct⟩ := tests a event noticed free
  have start := trialRead d mind e effect working correct
  obtain ⟨g,r,causes⟩ := I.p18 b.ground p
  have means (ctx y) (hit : effect (coreView d mind e.here ctx) = y) :
      supplied l m.body i effect (i.idea y) := by
    obtain ⟨_,_,_,_,origin⟩ := formalSource d b.ground b.real (mind e.here)
    obtain ⟨act,law,agrees⟩ := origin.2.2.2 o.initial
    refine ⟨_,m.body,congrArg i.idea hit,source _ _ ?_,m.body,self,self⟩
    unfold coreView
    rw [← agrees act law,← same]
    exact d.internal _ _ _ law ctx
  have route : rehearses d mind e effect t a g := by
    refine (p10 l m.body (trial d mind effect a) i effect
      (fun z s => z = i.idea a → e.occurs s a) b.ground.cognition all b.lift
      [i.idea m.body,i.idea a] ?_ g t ?_).1.mpr ?_
    · intro z mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact means none _ rest
      · exact means (some k) _ ((correct _).mp ((e.actual a).mpr event))
    · intro z _
      apply (IV.executable _ _).mpr
      intro s u eq
      simp only [(IV.executable _ _).mp start s u eq]
    · simp only [List.map_cons,List.map_nil,i.faithful,ordered]
      exact ⟨.edge (causes _).1,.edge (e.own _ event),trivial⟩
  obtain ⟨z,rz,lasting⟩ := commonContent d mind story e profile old b pair access
    event (rehearsalReads d mind e effect route)
  rw [r.1.2 z rz.1.1.1] at lasting
  exact ⟨a,g,event,free,r,route,lasting⟩

/-- Count concurrent occupations separately. With two competing
affections the strict-majority reading has an exact extra cost. -/
theorem majorityIff (main first second : X → Bool) (top : chief main) (days : List X) :
    visits first days + visits second days < visits main days ↔
    visits (fun x => first x && second x) days <
      visits (fun x => !first x && !second x) days := by
  have balance :
      visits first days + visits second days +
        visits (fun x => !first x && !second x) days =
      visits main days + visits (fun x => first x && second x) days := by
    unfold visits
    induction days with
    | nil => rfl
    | cons x xs ih =>
      cases h : first x <;> cases k : second x <;>
        simp only [List.filter_cons,h,k,(chiefIff _).mp top x] <;> simp <;> omega
  omega

end Ethica.Proofs.V
