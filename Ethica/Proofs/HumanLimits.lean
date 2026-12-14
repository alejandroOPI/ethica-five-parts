import Ethica.Proofs.ExternalAscent
import Ethica.Proofs.ActualEssence
import Ethica.Proofs.SharedDuration

namespace Ethica.Proofs.IV

open I II III PartII PartIII III.ExternalDestruction III.Sustaining III.ActualEssence

variable {X A W N Act K V : Type} {f : Frame X A W} {q : Scope f Nat}
  {p : Production f} {t : History f W Act} {m : Mechanism f Act K V}
  {x y z : X} {nature : X → W → N} {world : World X} {r : PowerOrder X}
  {singular members : X → Prop} {out : Output X K V}

namespace HumanLimits

/-- III.4 licenses a forward continuation from each beginning
under a standing law of joint renewal. It gives no beginning in
a history where the individual never occurs. -/
theorem forwardIff (h : Ground f) (law : DatedLaws q) (live : ∀ v n, LiveAt q v n)
    (mode : ModeWithGap q x)
    (step : ∀ w n y, Link q y x → q.present y w n → renews q nature x y w n) :
    alone q nature x ↔ ∀ w n l, n ≤ l → q.present x w n → q.present x w l := by
  constructor
  · intro own w n l le on
    apply Classical.byContradiction
    intro off
    have loss : Loss q x w n l := ⟨on,off⟩
    have longer := indefinite h law (fun v => live v n) mode (fun u => step u n) le
    exact (ownAccountIff q nature x n l).mp longer w loss (own w n l le loss)
  exact fun always w n l le loss => (loss.2 (always w n l le loss.1)).elim

/-- I.16 covers all the effects. Absolute derivability by the
dated rules of an attribute would give far more, by I.21 even
if further modes mediate the derivation. -/
theorem limited (h : Ground f) (p : Production f) (law : DatedLaws q)
    (mode : ModeWithGap q x) :
    ∃ g, Root f g ∧ f.inside x g ∧ f.needs x g ∧ ¬ FromItself f x ∧
      Power f g = Follows p g ∧ (∀ y, Power f g y) ∧ ¬ FromNature q g x := by
  obtain ⟨g,root,power,_⟩ := I.p34 h p
  obtain ⟨u,ru,_,range,_⟩ := I.p16 h p.express
  obtain ⟨w₀,_⟩ := h.existing
  have one := root.1.2 u ru.1.1.1
  subst u
  have full : ∀ y, Power f g y := by rw [power]; exact range.mp p.articulate
  have ne : g ≠ x := fun eq => mode.1 (eq ▸ root.1.1.1)
  refine ⟨g,root,(root.2 x).1,h.cognition _ _ (full x),I.directProduct24 w₀ h.cognition (full x) ne,
    power,full,?_⟩
  intro absolute
  obtain ⟨_,_,path⟩ := (traceNature q _ _).mp absolute
  exact mode.2 ((deriveConsequence h path).2.2 law)

/-- Being either internal to x or among the effects which
return to x forces the same occurrence as x in the initial
situation used to exercise a destructive power. -/
def tied (q : Scope f Nat) (world : World X) (x y : X) :=
  world.internalTo y x ∨ feeds q x y

private theorem coincide (law : DatedLaws q) (n : Nat)
    (parts : ∀ a z, world.internalTo a z → ∀ v, q.present a v n ↔ q.present z v n)
    (bound : tied q world x y) (v : W) : q.present y v n ↔ q.present x v n := by
  rcases bound with part|⟨give,back⟩
  · exact parts _ _ part _
  exact ⟨Sustaining.transmits law back v n,law.transmits _ _ give.2.2.1 v n⟩

/-- A proper part of the person encountered on the ascent has
a present supplier if it is a singular mode with a gap. Neither
the person nor the other members of Nature require this premise. -/
def partSources (q : Scope f Nat) (world : World X) (singular : X → Prop) (x : X) :=
  ∀ z, singular z → z ≠ x → world.internalTo z x → ModeWithGap q z →
    ∀ w n, q.present z w n → ∃ u, Link q u z ∧ q.present u w n

theorem partSourcesOfLive (h : Ground f) (law : DatedLaws q)
    (live : ∀ v n, LiveAt q v n) : partSources q world singular x := by
  intro z _ _ _ mode w n on
  obtain ⟨a,eq,here,steps,_⟩ := I.regressFromOrigin h q law (live w n) mode on
  have edge := (steps 0).2
  rw [eq] at edge
  exact ⟨_,edge,here 1⟩

/-- If the target is a returning effect, its supplier is already
known. Only the other case uses the premise about proper parts. -/
theorem separate (law : DatedLaws q) (sources : partSources q world singular x)
    (exercise : Exercise q nature world) (danger : world.canDestroy y z)
    (member : singular z) (ne : z ≠ x) :
    ¬ tied q world x y ∨ ¬ tied q world x z := by
  by_cases first : tied q world x y
  · right
    intro second
    obtain ⟨w,n,l,e,lt,mode,on,_,edge,cut,renew,parts⟩ := exercise.witness _ _ danger
    have source : ∃ u, Link q u z ∧ q.present u w n := by
      rcases second with part|⟨give,back⟩
      · exact sources z member ne part mode w n on
      exact ⟨x,give,transmits law back w n on⟩
    obtain ⟨u,link,here⟩ := source
    obtain ⟨v,same,_,early,late⟩ :=
      (renew w u link here).endpoints here (Nat.le_of_lt lt)
    have start := law.transmits _ _ link.2.2.1 v n early
    exact cut.missing law edge same start link late ((coincide law n parts first v).mpr
      ((coincide law n parts second v).mp start))
  exact .inl first

/-- ExternalAscent.select can skip at most one candidate of
each adjacent pair. Here the retained candidate is also outside
the entire set of destinations of the individual's striving. -/
theorem beyond (law : DatedLaws q) (sources : partSources q world singular x)
    (exercise : Exercise q nature world) (ax : Destructive r singular world.canDestroy)
    (person : singular x) :
    ∃ b, Ascent r singular x b ∧ ∀ n, ¬ tied q world x (b (n+1)) := by
  obtain ⟨a,up,start⟩ :=
    (IV.p3 r singular (strongerOfDestructive _ _ ax) x person).2.2 _ ax
  have pair (n : Nat) : ∃ j, (2*n ≤ j ∧ j ≤ 2*n+1) ∧ ¬ tied q world x (a (j+1)) := by
    rcases separate law sources exercise (start (2*n+1))
        (up.members _) (up.above (2*n)).1 with left|right
    · exact ⟨2*n+1,by omega,left⟩
    exact ⟨2*n,by omega,right⟩
  let pick := fun n => Classical.choose (pair n)
  have bounds (n) : 2*n ≤ pick n ∧ pick n ≤ 2*n+1 := (Classical.choose_spec (pair n)).1
  obtain ⟨b,higher,eq,_⟩ := ExternalAscent.select up pick bounds
  refine ⟨b,higher,?_⟩
  intro n
  rw [eq]
  exact (Classical.choose_spec (pair n)).2

/-- A proper part of power in the sense of the effects reached
by the actual, returning activity. The comparison is with the
whole causal range of the root, not a sum of quantities. -/
def part (q : Scope f Nat) (t : History f W Act) (m : Mechanism f Act K V)
    (out : Output X K V) (x g : X) (w : W) :=
  (∃ y k v, striving q t m out x w y k v) ∧
    (∀ y k v, striving q t m out x w y k v → Power f g y) ∧
    ∃ y, Power f g y ∧ ∀ k v, ¬ striving q t m out x w y k v

/-- The same act is realized in the longer comparison, not just
some response that still keeps the thing going. -/
theorem matched (h : Ground f) (op : Operation p t m) {w v : W}
    (same : answers t m x w = answers t m x v) {a : Act} (act : t.acts w x a) :
    t.acts v x a ∧ striving q t m out x w = striving q t m out x v := by
  have again := sameAct h op same act
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  have only (u) (does : t.acts u x a) (c) (yes : t.acts u x c) : c = a := by
    obtain ⟨_,_,unique⟩ := (all u x).2
    exact (unique c yes).trans (unique a does).symm
  exact ⟨again,(measured act (only w act)).trans (measured again (only v again)).symm⟩

/-- The personal loss in IV.4 already follows from the first
challenge. No ascent of outsiders or registration of outputs is
required. The same act occurs on both sides of the comparison. -/
theorem exposed (h : Ground f) (op : Operation p t m) (law : DatedLaws q)
    (exercise : Exercise q (answers t m) world)
    (ax : Destructive r singular world.canDestroy) (person : singular x)
    (supply : supplied q members) (lossOfSupply : Sustaining.withdrawal q members x) :
    ¬ alone q (answers t m) x ∧
    ∃ y z w v n l a, singular y ∧ r.less x y ∧ world.canDestroy y x ∧
      ¬ world.internalTo y x ∧ n < l ∧ q.present y w n ∧ ¬ q.present y v n ∧
      t.acts w x a ∧ t.acts v x a ∧ answers t m x w = answers t m x v ∧
      feeds q x z ∧ Loss q x w n l ∧ Loss q z w n l ∧
      q.present x v n ∧ q.present x v l ∧ q.present z v n ∧ q.present z v l ∧
      (∀ others, AccountsFor q (answers t m) x w n l others →
        apartTrace t m w v others (· = x)) := by
  obtain ⟨y,sy,above,danger⟩ := ax x person
  obtain ⟨_,_,challenge⟩ := III.p6 h p law exercise supply lossOfSupply
  obtain ⟨external,_,z,w,v,n,l,edge,back,lt,hit,missing,same,loss,gone,early,late,on⟩ :=
    challenge y danger
  have first := transmits law back v n early
  obtain ⟨_,_,all⟩ := I.totalOperation h p op
  obtain ⟨a,actual,_⟩ := (all w x).2
  exact ⟨fun alone => alone w n l (Nat.le_of_lt lt) loss v first same (fun _ bad => bad.elim) on,
    y,z,w,v,n,l,a,sy,above,danger,external,lt,hit,missing,actual.1,sameAct h op same actual.1,
    same,⟨edge,back⟩,loss,gone,first,on,early,late,
    fun _ enough => needsTrace h op enough first on same (by rintro _ rfl; exact same)⟩

end HumanLimits

open HumanLimits

/-- IV.4. Compare the effects the person helps maintain with the
causal range of Nature. The same challenger that distinguishes loss
from survival supplies a strict omission from that range of effects.
This comparison concerns standing supply, prior to any observation
or registration of the person's exercise of power. -/
theorem p4 (h : Ground f) (op : Operation p t m) (law : DatedLaws q)
    (exercise : Exercise q (answers t m) world)
    (ax : Destructive r singular world.canDestroy) (person : singular x)
    (supply : supplied q members) (lossOfSupply : Sustaining.withdrawal q members x) :
    ¬ alone q (answers t m) x ∧
    ∃ g y z w v n l a, Root f g ∧ f.inside x g ∧ f.needs x g ∧ ¬ FromItself f x ∧
      Power f g = Follows p g ∧ ¬ FromNature q g x ∧ (∀ u, Power f g u) ∧
      feeds q x z ∧ Power f g z ∧ Power f g y ∧ ¬ Link q x y ∧
      singular y ∧ r.less x y ∧ world.canDestroy y x ∧ ¬ world.internalTo y x ∧
      n < l ∧ q.present y w n ∧ ¬ q.present y v n ∧
      t.acts w x a ∧ t.acts v x a ∧ answers t m x w = answers t m x v ∧
      Loss q x w n l ∧ Loss q z w n l ∧
      q.present x v n ∧ q.present x v l ∧ q.present z v n ∧ q.present z v l ∧
      (∀ others, AccountsFor q (answers t m) x w n l others →
        apartTrace t m w v others (· = x)) := by
  obtain ⟨passive,y,z,w,v,n,l,a,sy,above,danger,external,lt,hit,missing,actual,again,
    same,path,loss,gone,first,on,early,late,trace⟩ := exposed h op law exercise ax person supply lossOfSupply
  obtain ⟨_,_,_,_,_,mode,_⟩ := exercise.witness _ _ danger
  obtain ⟨g,root,inside,needs,dependent,power,full,no⟩ := limited h p law mode
  have outside : ¬ Link q x y := fun edge => missing (law.transmits _ _ edge.2.2.1 v n first)
  exact ⟨passive,g,y,z,w,v,n,l,a,root,inside,needs,dependent,power,no,full,path,full z,full y,
    outside,sy,above,danger,external,lt,hit,missing,actual,again,same,loss,gone,first,on,
    early,late,trace⟩

/-- With registration and suppliers for proper parts we can also
compare recorded striving at every date and exhibit infinitely many
stronger outsiders beyond its destinations. -/
theorem p4WithAscent (h : Ground f) (op : Operation p t m)
    (law : DatedLaws q) (sources : partSources q world singular x)
    (exercise : Exercise q (answers t m) world)
    (ax : Destructive r singular world.canDestroy) (person : singular x)
    (supply : supplied q members) (lossOfSupply : Sustaining.withdrawal q members x)
    (out : Output X K V) (register : ∀ y, feeds q x y → ∃ k, ∀ v, out x k v = some y) :
    (∃ g b, Root f g ∧ f.inside x g ∧ f.needs x g ∧ ¬ FromItself f x ∧
      Power f g = Follows p g ∧ ¬ FromNature q g x ∧ Ascent r singular x b ∧
      (∀ n, ¬ world.internalTo (b (n+1)) x ∧ Power f g (b (n+1)) ∧
        ∀ w k v, ¬ striving q t m out x w (b (n+1)) k v) ∧
      ∀ w n, q.present x w n → part q t m out x g w) ∧
    ¬ alone q (answers t m) x ∧
    ∃ y z w v n l a, singular y ∧ r.less x y ∧ world.canDestroy y x ∧
      ¬ world.internalTo y x ∧ n < l ∧ q.present y w n ∧ ¬ q.present y v n ∧
      t.acts w x a ∧ t.acts v x a ∧ striving q t m out x w = striving q t m out x v ∧
      striving q t m out x w = marks m out (feeds q x) x a ∧
      (∃ k value, striving q t m out x w z k value) ∧
      Loss q x w n l ∧ Loss q z w n l ∧
      q.present x v n ∧ q.present x v l ∧ q.present z v n ∧ q.present z v l ∧
      (∀ others, AccountsFor q (answers t m) x w n l others →
        apartTrace t m w v others (· = x)) := by
  obtain ⟨b,higher,missed⟩ := beyond law sources exercise ax person
  obtain ⟨passive,g,y,z,w,v,n,l,a,root,inside,needs,dependent,power,no,full,path,_,_,_,
    sy,above,danger,external,lt,hit,missing,actual,again,same,loss,gone,first,on,early,late,trace⟩ :=
    p4 h op law exercise ax person supply lossOfSupply
  have absent (n : Nat) (w : W) (k : K) (v : V) :
      ¬ striving q t m out x w (b (n+1)) k v := by
    rintro ⟨_,rfl,path,_⟩
    exact missed n (.inr path)
  have act {w n} (on : q.present x w n) :=
    III.p7 h op law supply lossOfSupply out register on
  obtain ⟨_,c,does,only,identity,_⟩ := act loss.1
  have eq := only a actual
  subst c
  have unchanged := (matched (q := q) (out := out) h op same actual).2
  obtain ⟨k,key⟩ := register z path
  refine ⟨⟨g,b,root,inside,needs,dependent,power,no,higher,
    fun n => ⟨fun internal => missed n (.inl internal),full _,absent n⟩,?_⟩,passive,
    y,z,w,v,n,l,a,sy,above,danger,external,lt,hit,missing,actual,again,unchanged,identity,
    ⟨k,m.test a k,x,rfl,path,key _,a,actual,rfl⟩,loss,gone,first,on,early,late,trace⟩
  · intro u j here
    obtain ⟨dest,test,value,answer,_⟩ := (act here).1
    exact ⟨⟨dest,test,value,answer⟩,fun _ _ _ _ => full _,b 1,full _,absent 0 u⟩

end Ethica.Proofs.IV
