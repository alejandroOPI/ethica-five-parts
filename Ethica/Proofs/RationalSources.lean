import Ethica.Proofs.GuidedLife

namespace Ethica.Proofs.IV.RationalSources

open I II III II.ConsequentIdeas III.OriginOfAction GuidedLife OwnLaws

variable {X A W O Act L D J F G T : Type} {f : Frame X A W} {i : Ideas f}
  {o : Observer i O} {p : Production f} {t : History f W Act}
  {m : Mechanism f Act L D} {x : X} {k : L} {self : W → T}

/-- Retain II.40's inference rule. The only leaves are from a
family of readings specified before the target is chosen. -/
inductive From (stock : J → W → F) : {G : Type} → (W → G) → Prop where
  | read (j : J) : From stock (stock j)
  | infer {R B C : Type} (facts : R → W → B) (combine : (R → B) → C)
      (premises : ∀ r, From stock (facts r)) :
      From stock (fun w => combine (fun r => facts r w))

def readings (stock : J → W → F) (w : W) (j : J) := stock j w

variable {stock : J → W → F} {target : W → G}

theorem origin (base : ∀ j, Reason o (stock j)) (proof : From stock target) :
    Reason o target := by
  induction proof with
  | read j => exact base j
  | infer facts combine _ ih => exact .infer facts combine ih

/-- No number of inferences can split two histories with identical
readings. Conversely any one decoder gives a legitimate inference. -/
theorem factor :
    From stock target ↔ ∃ decode : (J → F) → G, ∀ w, decode (readings stock w) = target w := by
  constructor
  · intro proof
    induction proof with
    | read j => exact ⟨fun packet => packet j,fun _ => rfl⟩
    | infer facts combine _ ih =>
      refine ⟨fun packet => combine (fun r => Classical.choose (ih r) packet),fun w => ?_⟩
      exact congrArg combine (funext fun r => Classical.choose_spec (ih r) w)
  rintro ⟨decode,rule⟩
  have same : (fun w => decode (fun j => stock j w)) = target := funext rule
  exact same ▸ (From.infer stock decode From.read)

theorem gathered (stock : J → W → F) : From stock (readings stock) :=
  From.infer stock id From.read

/-- Existence of any inference that guides this exercise can be
tested at the level of the initial evidence alone, without
quantifying over potential extra encounters. -/
theorem localTest (stock : J → W → F) (w : W) :
    (∃ (B : Type) (signal : W → B), From stock signal ∧ guides signal t m x k w) ↔
      guides (readings stock) t m x k w := by
  constructor
  · rintro ⟨_,signal,proof,enough⟩
    obtain ⟨decode,rule⟩ := factor.mp proof
    intro z l uses v eq
    exact enough z l uses v ((rule w).symm.trans ((congrArg decode eq).trans (rule v)))
  exact fun yes => ⟨_,_,gathered stock,yes⟩

theorem byLaw (h : Ground f) (op : Operation p t m)
    (base : ∀ j, Reason o (stock j))
    (left : covers t m (view o) self o.now x k)
    (right : covers t m self (readings stock) o.now x k) :
    byNature t m self o.now x k ↔
      ∃ (B : Type) (signal : W → B), From stock signal ∧ guides signal t m x k o.now :=
  (localIff h op (origin base (gathered stock)) left right).trans (localTest stock o.now).symm

/-- Inferring the account itself requires guidance at every
reading. It is stronger than finding an inference that guides
one current exercise. -/
theorem globalTest (h : Ground f) (op : Operation p t m) (stock : J → W → F) (here : W) :
    From stock (account t m x k) ↔ ∀ v, guides (readings stock) t m x k v := by
  rw [factor]
  change uniform (readings stock) t m x k ↔ _
  constructor
  · exact fun uniform v => ((uniformIff h op v).mp uniform).1
  exact fun all => (uniformIff h op here).mpr ⟨all here,fun v _ => all v⟩

end Ethica.Proofs.IV.RationalSources
