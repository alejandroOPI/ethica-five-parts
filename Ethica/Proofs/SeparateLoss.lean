import Ethica.Proofs.ContingentDesire

namespace Ethica.Proofs.IV.SeparateLoss

open I II III III.StrengthOfDesire III.StrengthOfDesire.Circuit
open III.DatedAffect EasierChecks WeakerDesire

variable {X A W O E : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop}
  {c : Circuit d r panel} (m : c.Means) {a u v t : Nat}

/-- An exercise can make a new request for this operation. The
only remaining question is whether any of its rules works. -/
def candidate (a : Nat) (x y : X) :=
  panel y ∧ ¬ body d r panel a y ∧ c.useful m y ∧ m.move (c.wire y) = x

theorem request (first : c.Trial a) (last : c.Trial t) (x : X) :
    c.wants m a t true x ↔ ∃ y, candidate m a x y ∧ available d r t y := by
  rw [c.wantsIff m first last]
  constructor
  · rintro ⟨y,⟨on,off⟩,use,eq⟩
    exact ⟨y,⟨on.1,off,use,eq⟩,(PossibleReturn.route c.need on.1).mp on⟩
  rintro ⟨y,⟨check,off,use,eq⟩,works⟩
  exact ⟨y,⟨(PossibleReturn.route c.need check).mpr works,off⟩,use,eq⟩

/-- Every supplier of a former request needs checking. Another
exercise may call for exactly the same operation. -/
def cut (a u t : Nat) :=
  ∀ x, c.wants m a u true x → ∀ y, candidate m a x y →
    ∀ req, r.rule y req → ∃ z, req z ∧ ¬ r.exerts (d.date t) z y

theorem cutIff (first : c.Trial a) (last : c.Trial t) :
    cut m a u t ↔ extinguished c m a u t := by
  constructor
  · intro all x old now
    obtain ⟨y,ok,req,law,works⟩ := (request m first last x).mp now
    obtain ⟨z,mem,off⟩ := all x old y ok req law
    exact off (works z mem)
  intro stop x old y ok req law
  apply Classical.byContradiction
  intro none
  exact stop x old ((request m first last x).mpr ⟨y,ok,req,law,
    fun z mem => Classical.byContradiction fun no => none ⟨z,mem,no⟩⟩)

variable (menu : E → Pleasure c)

/-- An operation can have different suppliers at acquisition and
after interference. Requiring the same exercise would be too strong. -/
theorem criterion (first : c.Trial a) (small : c.Trial u) (large : c.Trial v)
    (nested : Circuit.extendsPower d r panel true u v) :
    quenchesMore menu m a u v ↔
    ∃ e, cut m a u (menu e).result ∧
      ∃ x y z, candidate m a x y ∧ available d r v y ∧
        candidate m a x z ∧ available d r (menu e).result z := by
  rw [quenchIff menu m first small large nested]
  constructor
  · rintro ⟨e,stop,x,old,_,now⟩
    obtain ⟨y,yes,before⟩ := (request m first large x).mp old
    obtain ⟨z,ok,after⟩ := (request m first (menu e).final x).mp now
    exact ⟨e,(cutIff m first (menu e).final).mpr stop,x,y,z,yes,before,ok,after⟩
  rintro ⟨e,all,x,y,z,yes,before,ok,after⟩
  have stop := (cutIff m first (menu e).final).mp all
  have now := (request m first (menu e).final x).mpr ⟨z,ok,after⟩
  exact ⟨e,stop,x,(request m first large x).mpr ⟨y,yes,before⟩,fun old => stop x old now,now⟩

/-- A separating outcome has to lose some exercise of the smaller
repertoire AND allow one outside it. A chain of repertoires cannot
give strict ease of extinction, even with arbitrary rival plans. -/
theorem crossing (first : c.Trial a) (small : c.Trial u)
    (engaged : ∃ x, c.wants m a u true x)
    (strict : quenchesMore menu m a u v) :
    ∃ e, ¬ Circuit.extendsPower d r panel true u (menu e).result ∧
      ¬ Circuit.extendsPower d r panel true (menu e).result u := by
  obtain ⟨x,old⟩ := engaged
  obtain ⟨_,e,stop,no⟩ := strict
  refine ⟨e,fun up => stop x old (wanted m first small (menu e).final up x old),?_⟩
  intro down
  exact no fun y _ now => stop y (wanted m first (menu e).final small down y now) now

/-- In a two-exercise comparison, a single crossed outcome is
also sufficient when the two operations differ. This identifies
a physical condition on the attainable trials of the body. -/
theorem pair (first : c.Trial a) (small : c.Trial u) (large : c.Trial v)
    {x y : X} (tests : ∀ z, panel z → z = x ∨ z = y)
    (start : ∀ z, ¬ body d r panel a z) (one : ∀ z, body d r panel u z ↔ z = x)
    (two : ∀ z, body d r panel v z ↔ z = x ∨ z = y)
    (use : c.useful m x) (extra : c.useful m y)
    (apart : m.move (c.wire x) ≠ m.move (c.wire y)) :
    quenchesMore menu m a u v ↔
      ∃ e, ¬ available d r (menu e).result x ∧ available d r (menu e).result y := by
  have nested : Circuit.extendsPower d r panel true u v :=
    fun z on => (two z).mpr (.inl ((one z).mp on))
  have old := (one x).mpr rfl
  have added := (two y).mpr (.inr rfl)
  have want : c.wants m a u true (m.move (c.wire x)) := (c.wantsIff m first small _).mpr ⟨x,⟨old,start x⟩,use,rfl⟩
  constructor
  · intro strict
    obtain ⟨e,up,down⟩ := crossing m menu first small ⟨_,want⟩ strict
    refine ⟨e,fun works => up (fun z on => ((one z).mp on).symm ▸
      (PossibleReturn.route c.need old.1).mpr works),Classical.byContradiction ?_⟩
    intro off
    apply down
    intro z live
    rcases tests z live.1 with eq|eq
    · exact (one z).mpr eq
    exact (off ((PossibleReturn.route c.need added.1).mp (eq ▸ live))).elim
  rintro ⟨e,off,on⟩
  have gone : extinguished c m a u (menu e).result := by
    intro w prior now
    obtain ⟨j,⟨live,_⟩,_,rfl⟩ := (c.wantsIff m first small w).mp prior
    obtain rfl := (one j).mp live
    obtain ⟨z,⟨here,_⟩,_,eq⟩ := (c.wantsIff m first (menu e).final _).mp now
    rcases tests z here.1 with rfl|rfl
    · exact off ((PossibleReturn.route c.need here.1).mp here)
    exact apart eq.symm
  have kept : c.wants m a (menu e).result true (m.move (c.wire y)) := (c.wantsIff m first (menu e).final _).mpr
    ⟨y,⟨(PossibleReturn.route c.need added.1).mpr on,start y⟩,extra,rfl⟩
  exact (quenchIff menu m first small large nested).mpr
    ⟨e,gone,_,(c.wantsIff m first large _).mpr ⟨y,⟨added,start y⟩,extra,rfl⟩,
      fun prior => gone _ prior kept,kept⟩

end Ethica.Proofs.IV.SeparateLoss
