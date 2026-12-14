import Ethica.Proofs.Reflection
import Ethica.Proofs.Consequences

namespace Ethica.Proofs.III.ActiveChange

open PartII PartIII

variable {X A W T V O K U : Type} {f : I.Frame X A W} {i : II.Ideas f}
  {m : II.Mind i} {p : I.Production f}

section Decline

variable (r : Response f T V K) (x : X) (old : T → U) (view : T → O) (s : T)

/-- Read acting power through the effects of one held idea. A
distinction lost at s matters for these powers if at least one
consequence changes across the cases that are now confused. -/
def exposed := ∃ t, view s = view t ∧ old s ≠ old t ∧
  r.family x s ≠ r.family x t

/-- The loss is exactly a failure of a law for some particular
effect, witnessed at this trial against an earlier distinction. -/
theorem exposedIff :
    exposed r x old view s ↔
      ∃ y t, r.suffers view x y ∧ view s = view t ∧ old s ≠ old t ∧
        r.effect x y s ≠ r.effect x y t := by
  constructor
  · rintro ⟨t,same,diff,change⟩
    apply Classical.byContradiction
    intro no
    exact change ((r.together x s t).mpr fun y hit => Classical.byContradiction
      fun ne => no ⟨y,t,⟨hit,s,t,same,ne⟩,same,diff,ne⟩)
  · rintro ⟨y,t,hit,same,diff,ne⟩
    exact ⟨t,same,diff,fun eq => ne ((r.together x s t).mp eq y hit.1)⟩

/-- Local coverage by the *collection* of effects. Only trials
still confusable with the actual one need be distinguished. -/
def covers := ∀ t, view s = view t → r.family x s = r.family x t → old s = old t

theorem impairs (loss : growth view old s) (scope : covers r x old view s) :
    exposed r x old view s := by
  obtain ⟨q,was,gone⟩ := loss.2
  apply Classical.byContradiction
  intro no
  apply gone
  intro t same
  apply was t
  exact Classical.byContradiction fun ne => no ⟨t,same,ne,fun eq => ne (scope t same eq)⟩

/-- III.59 for the originating idea. Joint coverage forces some
passive effect. The stronger reading of I.A4 used in III.3 rules
out even one active consequence from this same idea. -/
theorem origin (h : I.Ground f) (prod : I.Production f) (mind : II.Mind i)
    (j : II.Judgment T O V) (visible : I.ReadsPower prod mind.sees r.probe)
    (held : mind.sees x) (content : j.reality = r.input x)
    (loss : growth j.signal old s) (scope : covers r x old j.signal s) :
    (∃ y, r.suffers j.signal x y) ∧ ¬ II.Adequate j ∧
      (r.readsNeeds x → ¬ ∃ y, r.acts j.signal x y) := by
  obtain ⟨y,_,passive,_⟩ := (exposedIff r x old _ s).mp (impairs _ _ _ _ _ loss scope)
  have result := isolatedOrigins h prod mind r j visible held content
  have no := result.1 ⟨y,passive⟩
  exact ⟨⟨y,passive⟩,no,fun each act => no ((result.2.1 each).mp act)⟩

theorem families (family : Family) (pain : family = .pain → growth view old s)
    (scope : covers r x old view s)
    (acts : ∀ y, r.produces x y → r.acts view x y) :
    family = .joy ∨ family = .desire := by
  cases family with
  | joy => exact Or.inl rfl
  | desire => exact Or.inr rfl
  | pain =>
    obtain ⟨y,_,passive,_⟩ := (exposedIff r x old view s).mp
      (impairs _ _ _ _ _ (pain rfl) scope)
    exact (r.exclusive (acts y passive.1) passive).elim

/-- A blocked exercise in III.55 can have a passive consequence
even when a different distinction is gained. Only the questions
needed by the plan have to be recoverable from the effects. -/
theorem blocked {B A' W' H S Rule Move N : Type} {world : World B}
    {g : I.Frame B A' W'} {o : I.Order g H Rule} {p' : I.Production g}
    {l : Life world S Move} (d : Dynamics l o N) (b : Embodiment l o p')
    (person : B) {u v : Image Move} (effort : Motivated d person v) (implies : v.entails u)
    (task : Move → T → Prop)
    (ready : ∀ a, AffirmPower.mentions a u → repertoire d (d.essence person) a →
      knows old s (task a))
    (failure : ¬ u.holds (fun a => knows view s (task a)))
    (answers : ∀ a, AffirmPower.mentions a u → repertoire d (d.essence person) a →
      ∀ t, view s = view t → r.family x s = r.family x t → task a s → task a t) :
    ∃ a y t, AffirmPower.mentions a u ∧ knows old s (task a) ∧ ¬ task a t ∧
      view s = view t ∧ r.suffers view x y ∧ r.effect x y s ≠ r.effect x y t := by
  obtain ⟨⟨a,available,used,prior,gone⟩,_⟩ :=
    lostDistinction d b person effort implies old view s task ready failure
  have missing : ∃ t, view s = view t ∧ ¬ task a t :=
    Classical.byContradiction fun none => gone fun t same =>
      Classical.byContradiction fun no => none ⟨t,same,no⟩
  obtain ⟨t,same,no⟩ := missing
  have diff : r.family x s ≠ r.family x t :=
    fun eq => no (answers a used available t same eq (prior s rfl))
  apply Classical.byContradiction
  intro none
  exact diff ((r.together x s t).mpr fun y hit => Classical.byContradiction
    fun ne => none ⟨a,y,t,used,prior,no,same,⟨hit,s,t,same,ne⟩,ne⟩)

end Decline

section Exercise

/-- A public test of a contribution records its presence and can ask
two questions about its content. Each answer reads only that source.
The tests are a constructed realization, not a claim that all effects
of reflection answer either question. -/
def record (data : T → V) (questions : Bool → T → Prop) :
    Response f T V (X × Option Bool) where
  input _ := data
  answer u y k := f.cause k.1 y ∧ ∃ v, u k.1 v ∧
    ∀ b, k.2 = some b → ∃ t, data t = v ∧ questions b t
  localInputs := by
    intro u v y same
    funext k
    by_cases hit : f.cause k.1 y
    · rw [same k.1 hit]
    · simp [hit]

variable (data : T → V) (questions : Bool → T → Prop)

theorem reads (prod : I.Production f) (mind : II.Mind i) (sample : T)
    (outgoing : ∀ x, ∃ y, f.cause x y) :
    I.ReadsPower prod mind.sees (record (f := f) data questions).probe := by
  intro _ _ u v _ _ agree a _
  have eq : u = v := by
    funext z
    obtain ⟨y,hit⟩ := outgoing z
    have check (w : X → Prop) :
        (record (f := f) data questions).probe w y (sample,z,none) ↔ w z :=
      ⟨fun h => by obtain ⟨_,_,⟨yes,_⟩,_⟩ := h; exact yes,
       fun yes => ⟨hit,_,⟨yes,rfl⟩,fun _ bad => by cases bad⟩⟩
    exact propext ((check u).symm.trans ((agree y _).trans (check v)))
  rw [eq]

theorem answers (known : ∀ b, Determines data (questions b)) {x y : X}
    (cause : f.cause x y) (t : T) (b : Bool) :
    (record (f := f) data questions).effect x y t (x,some b) ↔ questions b t := by
  constructor
  · rintro ⟨_,v,⟨_,same⟩,test⟩
    obtain ⟨z,eq,yes⟩ := test b rfl
    exact Eq.mp (known b z t (eq.trans same.symm)) yes
  · exact fun yes => ⟨cause,_,⟨rfl,rfl⟩,fun _ eq =>
      ⟨t,rfl,(Option.some.inj eq) ▸ yes⟩⟩

/-- The constructed response needs exactly the two answers.
Its being active does not require recovery of the entire input. -/
theorem lawIff (known : ∀ b, Determines data (questions b)) {x y : X}
    (made : (record (f := f) data questions).produces x y) (view : T → O) :
    (record (f := f) data questions).acts view x y ↔
      ∀ b, Determines view (questions b) := by
  let r := record (f := f) data questions
  have cause := I.producer r.localProbe made
  constructor
  · rintro ⟨_,law,works⟩ b s t same
    have eq : r.effect x y s = r.effect x y t :=
      (works s).symm.trans ((congrArg law same).trans (works t))
    rw [← answers _ _ known cause s b,← answers _ _ known cause t b,eq]
  · intro clear
    apply Classical.byContradiction
    intro no
    obtain ⟨_,s,t,same,diff⟩ := (r.partialIff view made).mpr no
    apply diff
    funext k
    obtain ⟨z,k⟩ := k
    apply propext
    by_cases hit : z = x
    · subst z
      cases k with
      | some b =>
        rw [answers _ _ known cause,answers _ _ known cause,clear b s t same]
      | none =>
        exact iff_of_true ⟨cause,_,⟨rfl,rfl⟩,fun _ eq => by cases eq⟩
          ⟨cause,_,⟨rfl,rfl⟩,fun _ eq => by cases eq⟩
    · exact iff_of_false (fun ⟨_,_,⟨eq,_⟩,_⟩ => hit eq) (fun ⟨_,_,⟨eq,_⟩,_⟩ => hit eq)

variable {H S Rule Move N : Type} {world : World X} {o : I.Order f H Rule}
  {l : Life world S Move} (e : II.Experience m T) (d : Dynamics l o N) (state : T → S)

/-- III.58 and III.1 together. The idea presenting the bodily event
has a consequence answering both affect questions through reflection.
Neither question can be answered by the earlier blank report. -/
theorem exercise (b : Embodiment l o p)
    (live : ∀ t, e.live t m.mind ↔ l.alive m.mind (state t))
    (c : II.Correspondence e) (locality : II.Supervenes e)
    (remove : II.Removable e m.body) {a : X} (event : m.event m.body a) :
    let joy := contemplativeJoy e d state blank
    let desire := prompted e d state a
    let r := record (f := f) (II.Reflection e) (fun flag => if flag then joy else desire)
    let x := i.idea a
    ∃ y, f.cause x y ∧ r.acts (II.Reflection e) x y ∧ r.suffers blank x y ∧
      (∀ t, r.effect x y t (x,some true) ↔ joy t) ∧
      (∀ t, r.effect x y t (x,some false) ↔ desire t) ∧ joy e.here ∧ desire e.here := by
  intro joy desire r x
  obtain ⟨⟨t,no,_⟩,j,_,u⟩ := reflectiveAction e d state b live c locality remove event
  have facts (flag : Bool) : Determines (II.Reflection e) (if flag then joy else desire) := by
    cases flag
    · exact ((judgedIff _ _ _).mp u.1).2
    · exact ((judgedIff _ _ _).mp j.1).2
  let own : II.Judgment T _ _ :=
    ⟨II.Reflection e,II.Reflection e,id,fun t => ⟨t,rfl,rfl⟩⟩
  have visible : I.ReadsPower p m.sees r.probe :=
    reads _ _ p m e.here (fun z => ((activeMoves d b).2 z).1)
  have held : m.sees x := (II.reflectionReport e b.ground event).1
  have first := isolatedEffects b.ground p m r own visible held rfl
  obtain ⟨y,made,link,_⟩ := first.1
  have act := (first.2.2.2 y made).1 (fun _ _ => id)
  have yes (s) : r.effect x y s (x,some true) ↔ joy s :=
    answers _ _ facts link s true
  refine ⟨y,link,act,⟨made,e.here,t,rfl,?_⟩,yes,fun s =>
    answers _ _ facts link s false,j.1.1,u.1.1⟩
  intro same
  exact no ((yes t).mp (Eq.mp (congrFun same _) ((yes e.here).mpr j.1.1)))

end Exercise
end Ethica.Proofs.III.ActiveChange
