import Ethica.Proofs.FormalExercise
import Ethica.Proofs.ObservedChains

namespace Ethica.Proofs.III.ParallelAnswers

open I II I.Unobserved OriginOfAction EffortOrigins EncounterOrigins

variable {X A W O Act K D : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act} {m : Mechanism f Act K D}
  {edges : X × K → X × K → Prop} {area : X → Prop} {seen : X × K → Prop}
  {x : X} {k : K} {code : X → K → D → D}

/-- A portion of extension closed under the selected inputs. The
third field is an additional claim about the exercise of formal
causes in thought. II.7 by itself supplies the objective order. -/
structure Matched (i : Ideas f) (edges : X × K → X × K → Prop) (area : X → Prop) : Prop where
  extended : ∀ x, area x → i.aspect x = i.extension
  closed : ∀ a b, edges a b → area b.1 → area a.1
  formal : ∀ x, area x → ∀ k u j, edges (u,j) (i.idea x,k) ↔
    ∃ z, u = i.idea z ∧ edges (z,j) (x,k)

theorem orders (h : Ground f) (matched : Matched i m.uses area)
    (inside : area x) {z : X} {j : K} (edge : m.uses (z,j) (x,k)) :
    IdeaOrder f i (i.idea z) (i.idea x) ∧ f.cause (i.idea z) (i.idea x) ∧
    Form.bearer i (i.idea z) = Form.bearer i z :=
  ⟨II.p7Edge h.cognition i (m.causal _ _ edge),
   m.causal _ _ ((matched.formal x inside k _ _).mpr ⟨z,rfl,edge⟩),
   (Form.underlying (matched.extended z (matched.closed _ _ edge inside)) 1).trans
    (Form.underlying (matched.extended z (matched.closed _ _ edge inside)) 0).symm⟩

/-- A comparison of laws on arbitrary assignments, independent of
which histories realize those assignments. Codes may differ by input. -/
def sameRule (i : Ideas f) (m : Mechanism f Act K D) (area : X → Prop)
    (code : X → K → D → D) :=
  ∀ g x, area x → ∀ k (u v : X → K → D),
    (∀ z j, m.uses (z,j) (x,k) → v (i.idea z) j = code z j (u z j)) →
    m.answer g (i.idea x) k (fun z j d => v z j = d) =
      code x k (m.answer g x k (fun z j d => u z j = d))

def agrees (i : Ideas f) (t : History f W Act) (m : Mechanism f Act K D)
    (code : X → K → D → D) (w : W) (a : X × K) :=
  value t m (i.idea a.1) a.2 w = code a.1 a.2 (value t m a.1 a.2 w)

/-- Every indefinite chain *starting at an input* meets an
observation. Agreement at the output alone cannot discharge this. -/
def guards (edges : X × K → X × K → Prop) (seen : X × K → Prop) (x : X) (k : K) :=
  ∀ a, edges a (x,k) → ¬ escapes edges seen a

theorem step (h : Ground f) (op : Operation p t m)
    (law : sameRule i m area code) {w : W} {a : X × K} (inside : area a.1)
    (prior : ∀ b, m.uses b a → agrees i t m code w b) : agrees i t m code w a := by
  let actual := fun z j => value t m z j w
  have eq : (fun z j d => actual z j = d) = Readout t m w :=
    funext fun z => funext fun j => funext fun d => propext (readIff h op w z j d).symm
  have applyLaw := law (t.source w) _ inside a.2 actual actual (fun z j used => prior _ used)
  rw [eq] at applyLaw
  exact applyLaw

/-- A mismatch has a predecessor in extension, hence an infinite
chain of mismatches missing every common observation. -/
theorem drift (h : Ground f) (op : Operation p t m) (matched : Matched i m.uses area)
    (law : sameRule i m area code) {w : W}
    (read : ∀ a, area a.1 → seen a → agrees i t m code w a)
    {a : X × K} (inside : area a.1) (diff : ¬ agrees i t m code w a) :
    escapes m.uses seen a := by
  classical
  let Bad := {u : X × K // area u.1 ∧ ¬ agrees i t m code w u}
  have earlier (u : Bad) : ∃ v : Bad, m.uses v.val u.val := by
    apply Classical.byContradiction
    intro none
    apply u.property.2
    apply step h op law u.property.1
    intro v edge
    apply Classical.byContradiction
    intro no
    exact none ⟨⟨v,matched.closed _ _ edge u.property.1,no⟩,edge⟩
  let chain : Nat → Bad :=
    Nat.rec (motive := fun _ => Bad) ⟨a,inside,diff⟩ (fun _ u => Classical.choose (earlier u))
  exact ⟨fun n => (chain n).val,rfl,fun n => ⟨Classical.choose_spec (earlier (chain n)),
    fun hit => (chain n).property.2 (read _ (chain n).property.1 hit)⟩⟩

/-- Derive both the distinction of answers used in the encounter
and the input comparison used in III.9. The marked answers can remain
hidden from the observer. -/
theorem transfer (h : Ground f) (op : Operation p t m) (matched : Matched i m.uses area)
    (law : sameRule i m area code) (faithful : ∀ z j, Function.Injective (code z j))
    (read : ∀ w a, area a.1 → seen a → agrees i t m code w a)
    (inside : area x) (cover : guards m.uses seen x k) :
    (∀ w, agrees i t m code w (x,k)) ∧ Paired i t m x k := by
  have inputs (w) (b) (edge : m.uses b (x,k)) : agrees i t m code w b := by
    apply Classical.byContradiction
    exact fun no => cover b edge (drift h op matched law (read w) (matched.closed _ _ edge inside) no)
  refine ⟨fun w => step h op law inside (inputs w),matched.formal x inside k,?_⟩
  intro z j edge w v
  have left := inputs w _ edge
  have right := inputs v _ edge
  unfold agrees at left right
  rw [left,right]
  exact (faithful _ _).eq_iff

/-- Keep the observer and permitted inputs fixed. The law, act
type and solution may vary. -/
def uniform (p : Production f) (o : Observer i O) (edges : X × K → X × K → Prop)
    (area : X → Prop) (seen : X × K → Prop) (x : X) (k : K) :=
  ∀ {B E : Type} (u : History f W B) (l : Mechanism f B K E) (recoding : X → K → E → E),
    l.uses = edges → Operation p u l → sameRule i l area recoding →
    (∀ z j, Function.Injective (recoding z j)) →
    (∀ w a, area a.1 → seen a → agrees i u l recoding w a) →
    (action o u l (i.idea x) k ↔ action o u l x k)

section Counterexample

/-- Stop at an observed input in either order and outside the two
selected domains. A physical and a mental input have the same test. -/
private def stop (i : Ideas f) (area : X → Prop) (seen : X × K → Prop) (a : X × K) :=
  ¬ ∃ z, area z ∧ (a.1 = z ∨ a.1 = i.idea z) ∧ ¬ seen (z,a.2)

private theorem physical (matched : Matched i edges area) (inside : area x) :
    stop i area seen (x,k) ↔ seen (x,k) := by
  constructor
  · intro done
    exact Classical.byContradiction fun miss => done ⟨x,inside,.inl rfl,miss⟩
  · rintro hit ⟨z,_,eq|eq,no⟩
    · exact no (eq ▸ hit)
    · exact Form.notIdea (matched.extended x inside) z eq

private theorem mental (matched : Matched i edges area) (inside : area x) :
    stop i area seen (i.idea x,k) ↔ seen (x,k) := by
  constructor
  · intro done
    exact Classical.byContradiction fun miss => done ⟨x,inside,.inr rfl,miss⟩
  · rintro hit ⟨z,mem,eq|eq,no⟩
    · exact Form.notIdea (matched.extended z mem) x eq.symm
    · have same : x = z := by simpa only [i.faithful] using congrArg i.object eq
      exact no (same ▸ hit)

private theorem identical (matched : Matched i edges area)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1) :
    sameRule i (propagate edges (stop i area seen) causal) area (fun _ _ => id) := by
  intro g x inside k u v equal
  apply propext
  simp only [propagate,mental matched inside,physical matched inside,id]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨⟨y,j⟩,used,yes⟩
    obtain ⟨z,rfl,edge⟩ := (matched.formal x inside k y j).mp used
    exact ⟨(z,j),edge,(equal _ _ edge).symm.trans yes⟩
  · rintro ⟨⟨z,j⟩,edge,yes⟩
    exact ⟨(i.idea z,j),(matched.formal x inside k _ _).mpr ⟨z,rfl,edge⟩,
      (equal _ _ edge).trans yes⟩

/-- Use I.33's escaping solution on the physical side and the
constant solution in thought. Every formal input is paired and
the laws agree on all assignments. Only the solutions differ. -/
theorem independent (h : Ground f) (p : Production f) (matched : Matched i edges area)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1) (inside : area x)
    {now v : W} (ne : now ≠ v)
    (miss : ¬ guards edges seen x k) :
    ∃ (t : History f W (K → Prop)) (m : Mechanism f (K → Prop) K Prop),
      m.uses = edges ∧ Operation p t m ∧ sameRule i m area (fun _ _ => id) ∧
      (∀ w a, area a.1 → seen a → agrees i t m (fun _ _ => id) w a) ∧
      (∀ z, area z → ∀ j w, value t m (i.idea z) j w = False) ∧
      (∀ z, ¬ area z → ∀ j w, value t m z j w = False) ∧
      (∀ a, area a.1 → escapes edges seen a →
        value t m a.1 a.2 now ≠ value t m a.1 a.2 v) ∧
      (∀ s, account t m (i.idea x) k now = account t m (i.idea x) k s) ∧
      account t m x k now ≠ account t m x k v := by
  classical
  have gap : ∃ a, edges a (x,k) ∧ escapes edges seen a := by
    apply Classical.byContradiction
    exact fun no => miss (fun a used free => no ⟨a,used,free⟩)
  obtain ⟨⟨y,j⟩,used,c,start,chain⟩ := gap
  let masked := fun a : X × K => ¬ area a.1 ∨ seen a
  have escaped (a : X × K) (ha : area a.1) (run : escapes edges seen a) :
      escapes edges masked a := by
    obtain ⟨path,rfl,steps⟩ := run
    have live (n) : area (path n).1 := by
      induction n with
      | zero => exact ha
      | succ n ih => exact matched.closed _ _ (steps n).1 ih
    exact ⟨path,rfl,fun n =>
      ⟨(steps n).1,fun bad => (steps n).2 (bad.resolve_left (fun no => no (live n)))⟩⟩
  obtain ⟨g,root⟩ := I.root h
  let index (w : W) := decide (w = v)
  let original := histories edges masked root
  let m := propagate edges (stop i area seen) causal
  let t : History f W (K → Prop) := {
    initial := now
    source := original.source ∘ index
    divine s := original.divine (index s)
    present := original.present ∘ index
    acts := original.acts ∘ index
    event := original.event
    precedes := original.precedes ∘ index }
  have silent (s z l) (off : ¬ area z) : ¬ Readout t m s z l True := by
    rw [show Readout t m s z l True ↔ bit edges masked (index s) z l from
      read edges masked causal root (index s) (z,l)]
    exact fun yes => hidden edges masked yes.2 (.inl off)
  have fits (s z) : I.Fits t m s z (bit edges masked (index s) z) := by
    intro l
    by_cases on : area z
    · have old := Unobserved.fits edges masked causal root (index s) z l
      change _ = (¬ stop i area seen (z,l) ∧ ∃ a, edges a (z,l) ∧ Readout t m s a.1 a.2 True)
      rw [physical matched on,← show masked (z,l) = seen (z,l) by simp [masked,on]]
      exact old
    · apply propext
      constructor
      · exact fun yes => (hidden edges masked yes.2 (.inl on)).elim
      · rintro ⟨allowed,⟨b,j'⟩,edge,yes⟩
        have active : ∃ u, area u ∧ (z = u ∨ z = i.idea u) ∧ ¬ seen (u,l) :=
          Classical.byContradiction allowed
        obtain ⟨u,mem,eq|eq,_⟩ := active
        · exact (on (eq.symm ▸ mem)).elim
        subst z
        obtain ⟨q,rfl,_⟩ := (matched.formal _ mem _ _ _).mp edge
        exact (silent s _ _ (fun ha => Form.notIdea (matched.extended _ ha) q rfl) yes).elim
  have op : Operation p t m := by
    have base := Unobserved.operation p edges (stop i area seen) causal root
    refine ⟨?_,base.realizes,base.represent,base.separate,fun _ _ _ => trivial⟩
    intro s z a
    change a = bit edges masked (index s) z ↔ _
    exact ⟨by rintro rfl; exact ⟨trivial,fits s z⟩,
      fun ok => funext fun l => (ok.2 l).trans (fits s z l).symm⟩
  have answer (s z l) : value t m z l s = bit edges masked (index s) z l :=
    (readIff h op _ _ _ _).mp ⟨_,rfl,rfl⟩
  have off (z) (_ : area z) (l s) : value t m (i.idea z) l s = False := by
    rw [answer]
    exact eq_false (fun yes => hidden edges masked yes.2
      (.inl fun ha => Form.notIdea (matched.extended _ ha) z rfl))
  have change (a : X × K) (ha : area a.1) (run : escapes edges seen a) :
      value t m a.1 a.2 now ≠ value t m a.1 a.2 v := by
    simp [answer,bit,index,ne,escaped a ha run]
  refine ⟨t,m,rfl,op,identical matched causal,?_,off,?_,change,?_,?_⟩
  · rintro w ⟨a,b⟩ ha hit
    change value t m (i.idea a) b w = value t m a b w
    rw [off a ha,answer]
    exact (eq_false (fun yes => hidden edges masked yes.2 (.inr hit))).symm
  · intro z outside l w
    rw [answer]
    exact eq_false (fun yes => hidden edges masked yes.2 (.inl outside))
  · intro w
    apply (accountIff h op).mpr
    intro b l edge d
    obtain ⟨z,rfl,prior⟩ := (matched.formal x inside k b l).mp edge
    have hz : area z := matched.closed _ _ prior inside
    rw [readIff h op,readIff h op,off z hz,off z hz]
  · intro eq
    have same := (accountIff h op).mp eq y j used (value t m y j v)
    rw [readIff h op,readIff h op] at same
    exact change (y,j) (matched.closed _ _ used inside) ⟨c,start,chain⟩ (same.mpr rfl)

end Counterexample

/-- Uniform transfer of activity costs exactly the observations
on chains above the output, except at an isolated view. -/
theorem uniformIff (h : Ground f) (p : Production f) (matched : Matched i edges area)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1) (inside : area x) :
    uniform p o edges area seen x k ↔
      guards edges seen x k ∨ ∀ v, view o o.now = view o v → o.now = v := by
  constructor
  · intro all
    by_cases cut : guards edges seen x k
    · exact .inl cut
    right
    intro v same
    apply Classical.byContradiction
    intro ne
    obtain ⟨t,m,eq,op,law,read,_,_,_,act,no⟩ :=
      independent h p matched causal inside ne cut
    exact no (((all t m _ eq op law (fun _ _ _ _ eq => eq) read).mp (fun s _ => act s)) v same)
  · rintro (cut|only) B E u l coding rfl op law faithful read
    · exact (pairedOrigins h op o (transfer h op matched law faithful read inside cut).2).1
    · exact iff_of_true (fun w same => congrArg _ (only w same))
        (fun w same => congrArg _ (only w same))

/-- Uniform agreement on which histories the answers distinguish. -/
def distinctions (p : Production f) (i : Ideas f) (edges : X × K → X × K → Prop)
    (area : X → Prop) (seen : X × K → Prop) (x : X) (k : K) :=
  ∀ {B E : Type} (u : History f W B) (l : Mechanism f B K E) (coding : X → K → E → E),
    l.uses = edges → Operation p u l → sameRule i l area coding →
    (∀ z j, Function.Injective (coding z j)) →
    (∀ s a, area a.1 → seen a → agrees i u l coding s a) →
    ∀ s t, value u l (i.idea x) k s = value u l (i.idea x) k t ↔
      value u l x k s = value u l x k t

/-- Agreement of answers alone allows observing the output itself.
This characterization keeps the graph and the set of worlds fixed. -/
theorem answersIff (h : Ground f) (p : Production f) (matched : Matched i edges area)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1) (inside : area x)
    {w v : W} (ne : w ≠ v) :
    ¬ escapes edges seen (x,k) ↔
    distinctions p i edges area seen x k := by
  constructor
  · rintro cut B E u l coding rfl op law faithful read s t
    have equal (a) : agrees i u l coding a (x,k) :=
      Classical.byContradiction fun no => cut (drift h op matched law (read a) inside no)
    have one := equal s
    have two := equal t
    unfold agrees at one two
    rw [one,two]
    exact (faithful _ _).eq_iff
  · intro all run
    obtain ⟨a,used,more⟩ := earlierEscape edges seen run
    have miss : ¬ guards edges seen x k := fun cut => cut _ used more
    obtain ⟨u,l,eq,op,law,read,off,_,change,_⟩ :=
      independent h p matched causal inside ne miss
    exact change _ inside run ((all u l _ eq op law (fun _ _ _ _ eq => eq) read _ _).mp
      ((off _ inside _ _).trans (off _ inside _ _).symm))

/-- When the output is not one of the marked pairs, the two uniform
guarantees have the same cost. This compares guarantees over *all*
laws. Agreement of answers for one law does not suffice. -/
theorem cost (h : Ground f) (p : Production f) (matched : Matched i edges area)
    (causal : ∀ a b, edges a b → f.cause a.1 b.1) (inside : area x)
    {v : W} (same : view o o.now = view o v) (ne : o.now ≠ v) :
    distinctions p i edges area seen x k ↔ seen (x,k) ∨ uniform p o edges area seen x k := by
  rw [← answersIff h p matched causal inside ne,uniformIff h p matched causal inside]
  constructor
  · intro cut
    by_cases hit : seen (x,k)
    · exact .inl hit
    refine .inr (.inl ?_)
    rintro a used ⟨path,rfl,chain⟩
    refine cut ⟨fun n => Nat.casesOn n (x,k) path,rfl,?_⟩
    rintro (_|n)
    · exact ⟨used,hit⟩
    · exact chain n
  · rintro (hit|guarded|only) miss
    · exact hidden edges seen miss hit
    · obtain ⟨a,edge,run⟩ := earlierEscape edges seen miss
      exact guarded a edge run
    · exact ne (only v same)

/-- A fixed experiment may admit many choices of the region,
coding and observations. This certificate is independent of the
observer and the encounter. -/
structure Comparison (i : Ideas f) (t : History f W Act) (m : Mechanism f Act K D) where
  region : X → Prop
  mark : X × K → Prop
  encode : X → K → D → D
  matched : Matched i m.uses region
  law : sameRule i m region encode
  faithful : ∀ z j, Function.Injective (encode z j)
  read : ∀ w a, region a.1 → mark a → agrees i t m encode w a

open II.IdeaParts

/-- A common cause of the two conclusions about the *mind*.
For the hidden response, the corresponding idea of the varying
bodily input is both an objective predecessor and a formal cause. -/
theorem mentalOrigins {J B C M F T U N : Type} {r : CausalAccount f}
    {pieces : J → X} {children : J → B → X} {d : Trials o Nat} {n : Nat} {y : X}
    {a : II.Profiles.Panel r x y C M} {c : C} {feature : W → X → F} {query : C → K}
    (h : Ground f) (op : Operation p t m)
    (ev : BodyEvidence o p r x N) (build : Formation r x pieces)
    (sub : ∀ u, Formation r (pieces u) (children u))
    (s : EncounterOrigins.Encounter d n a c feature T U) (link : Reading t m a c feature query)
    (compare : Comparison i t m) (inside : compare.region x)
    (cover : ∀ b, guards m.uses compare.mark x (query b)) :
    corresponding i t m x query ∧ action o t m (i.idea x) (query c) ∧
    ∃ b, b ≠ c ∧ query b ≠ query c ∧ passion o t m (i.idea x) (query b) ∧
      ∃ z j, m.uses (z,j) (x,query b) ∧ m.uses (i.idea z,j) (i.idea x,query b) ∧
        IdeaOrder f i (i.idea z) (i.idea x) ∧ f.cause (i.idea z) (i.idea x) ∧
        Form.bearer i (i.idea z) = Form.bearer i z ∧ ¬ clear o t m (i.idea z) j := by
  have pair b := transfer h op compare.matched compare.law compare.faithful compare.read
    inside (cover b)
  obtain ⟨active,v,b,ne,diff,same,_,_,pass,z,j,used,_,_,varies⟩ :=
    exercises h op ev build sub s link
  obtain ⟨objective,formal,bearer⟩ := orders h compare.matched inside used
  refine ⟨?_,(pairedOrigins h op o (pair c).2).1.mpr active,b,ne,diff,
    (pairedOrigins h op o (pair b).2).2.mpr pass,z,j,used,
    ((pair b).2.edges _ _).mpr ⟨_,rfl,used⟩,objective,formal,bearer,?_⟩
  · intro l w u
    have one := (pair l).1 w
    have two := (pair l).1 u
    unfold agrees at one two
    rw [one,two]
    exact (compare.faithful _ _).eq_iff
  · exact fun yes => varies (((pair b).2.compare z j used _ _).mp (yes v same))

end Ethica.Proofs.III.ParallelAnswers
