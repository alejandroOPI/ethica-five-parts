import Ethica.Proofs.HumanLimits
import Ethica.Proofs.ExternalAscentTests
import Ethica.Proofs.ExternalDurationTests

namespace Ethica.Proofs.IV.HumanLimitsTests

open I II III PartII PartIII III.ExternalDestruction III.Sustaining III.ActualEssence
open ExternalAscentTests HumanLimits
open DurationKnowledgeTests (frame ground powers viewer evidence)

/-- The initial action is the answer to one question. Each member
of a pair uses the answer of its partner, and transmits its own
answer to the partner in turn. -/
def history : History frame W Prop where
  initial := (true,0)
  source _ := 0
  divine _ := Witness.divine
  present _ _ := True
  acts v x a := a = dates.present x v 0
  event x _ := mate x
  precedes _ := frame.cause

def rule : Mechanism frame Prop Unit Prop where
  test a _ := a
  enabled _ _ := True
  uses u v := 0 < v.1 ∧ u.1 = mate v.1
  causal u v edge := edge.2.symm ▸ (partner v.1 edge.1).2.2.2
  answer _ x _ inputs := x = 0 ∨ inputs (mate x) () True
  localAnswer := by
    intro g x k u v same
    by_cases eq : x = 0
    · simp [eq]
    exact propext (or_congr Iff.rfl (same _ _ ⟨Nat.pos_of_ne_zero eq,rfl⟩ True))

def send : Output Nat Unit Prop := fun x _ _ => some (mate x)

theorem registered (y : Nat) (edge : Link dates 4 y) : ∃ k, ∀ v, send 4 k v = some y := by
  have eq : 4 = mate y := edge.2.2.1.2
  have inv := (paired y edge.2.2.1.1).2.1
  rw [← eq] at inv
  exact ⟨(),fun _ => congrArg some inv⟩

abbrev tests := answers history rule

theorem reads (x v) : tests x v () True ↔ dates.present x v 0 := by
  change (∃ a : Prop, a = dates.present x v 0 ∧ a = True) ↔ _
  exact ⟨fun ⟨_,eq,val⟩ => of_eq_true (eq.symm.trans val),fun on => ⟨_,rfl,eq_true on⟩⟩

theorem operation : Operation powers history rule where
  law := by
    intro v x a
    have fixed : dates.present x v 0 = rule.answer 0 x () (Readout history rule v) := by
      change _ = (x = 0 ∨ tests (mate x) v () True)
      rw [reads]
      by_cases zero : x = 0
      · exact propext (iff_of_true (.inl zero) (.inl zero))
      exact propext ((or_iff_right zero).trans
        (sync (partner x (Nat.pos_of_ne_zero zero)).2.2.1 v 0)).symm
    exact ⟨fun eq => ⟨trivial,fun _ => (show a = dates.present x v 0 from eq).trans fixed⟩,
      fun fit => (fit.2 ()).trans fixed.symm⟩
  realizes _ _ _ := trivial
  represent g x _ data := ⟨rule.answer g x () data,fun _ => rfl⟩
  separate _ _ yes := yes ()
  manifest _ _ _ := trivial

private theorem same {x : Nat} {u v : W}
    (first : dates.present x u 0) (last : dates.present x v 0) : tests x u = tests x v := by
  have eq := propext (iff_of_true first last)
  funext k a
  change (∃ b : Prop, b = dates.present x u 0 ∧ b = a) =
    (∃ b : Prop, b = dates.present x v 0 ∧ b = a)
  rw [eq]

/-- Replace the fixed name used in IV.3 by the actual readout.
The longer comparison at each challenge preserves both answers. -/
theorem challenges : Exercise dates tests world where
  witness := by
    rintro y x ⟨pos,rfl⟩
    have pair := ExternalAscentTests.paired (x+2) (by omega)
    refine ⟨(true,0),0,1,mate (x+2),by decide,⟨fun sub => Nat.ne_of_gt pos (Witness.only sub),?_⟩,
      start x,start _,?_,?_,?_,?_⟩
    · intro all
      exact Bool.false_ne_true ((all (false,0) 0).resolve_left (Nat.ne_of_gt pos)).1
    · have via := partner _ pair.1
      rwa [pair.2.1] at via
    · exact fun v _ => cut x pos v rfl
    · intro w z edge initial _ n _ _ _ _ _
      have on := laws.transmits _ _ edge.2.2.1 w 0 initial
      have later := forever z 0
      exact ⟨_,same on (laws.transmits _ _ edge.2.2.1 _ 0 later),same initial later,
        later,forever _ _⟩
    rintro a z (rfl|⟨rfl,ha,sideEq⟩) v
    · rfl
    simp [dates,Nat.ne_of_gt ha,sideEq,show side 1 = 0 by decide]

def team (x : Nat) := x = 3 ∨ x = 4

theorem essential : supplied dates team ∧ indispensable dates team 4 := by
  constructor
  · rintro _ (rfl|rfl)
    · exact ⟨4,.inr rfl,partner 3 (by decide)⟩
    exact ⟨3,.inl rfl,partner 4 (by decide)⟩
  rintro group within ⟨a,on⟩ given
  rcases within a on with rfl|rfl
  · obtain ⟨b,member,edge⟩ := given 3 on
    have eq : b = 4 := edge.2.2.1.2
    exact eq ▸ member
  exact on

abbrev viewer4 := viewer (fun _ => 0) 0

theorem human :
    (∀ x, viewer4.object x ↔ x = 4) ∧
    (∃ b, Ascent rank singular 4 b ∧ ∀ n,
      Power frame 0 (b (n+1)) ∧ ∀ w k v, ¬ striving dates history rule send 4 w (b (n+1)) k v) ∧
    (∀ w n, dates.present 4 w n → part dates history rule send 4 0 w) ∧
    ¬ alone dates tests 4 ∧
    ∃ w v n l a, n < l ∧ dates.present 6 w n ∧ ¬ dates.present 6 v n ∧
      history.acts w 4 a ∧ history.acts v 4 a ∧
      striving dates history rule send 4 w = striving dates history rule send 4 v ∧
      Loss dates 4 w n l ∧ Loss dates 3 w n l ∧ dates.present 4 v l ∧ dates.present 3 v l := by
  let ev := evidence (fun _ => 0) 0
  obtain ⟨id4,_⟩ := II.byResponseProfiles viewer4 ground ev.reg powers ev.locality ev.readable ev.covered
    ev.realized 4 ev.extended ev.felt ev.vary ev.a5 ev.add ev.channels ev.identify
  obtain ⟨⟨g,b,root,_,_,_,_,_,up,external,own⟩,no,
    y,z,w,v,n,l,a,_,_,danger,_,lt,hit,off,act,again,equal,_,⟨_,_,answer⟩,loss,gone,_,on,_,last,_⟩ :=
    IV.p4WithAscent ground operation laws (partSourcesOfLive ground laws live) challenges ax
      (show singular 4 from by unfold singular; decide)
      essential.1 (essential.2.withdrawal essential.1 (.inr rfl)) send (fun y path => registered y path.1)
  have zero := Witness.only root.1.1.1
  have elim : y = 6 := danger.2
  obtain ⟨_,rfl,_,out,_⟩ := answer
  have eq : 3 = z := Option.some.inj out
  subst g y z
  exact ⟨id4,⟨b,up,fun j => (external j).2⟩,own,no,w,v,n,l,a,lt,hit,off,
    act,again,equal,loss,gone,on,last⟩

/-- The additional answer is sufficient, and changes. By the
start of the second day only the favorable histories remain. -/
theorem atRisk :
    tests 4 (true,0) = tests 4 (true,2) ∧
    tests 6 (true,0) ≠ tests 6 (true,2) ∧
    AccountsFor dates tests 4 (true,0) 0 1 (· = 6) ∧
    (∀ n, dates.present 4 (true,2) n) ∧
    ∀ w n, dates.present 4 w 1 → dates.present 4 w n := by
  refine ⟨same (start _) (forever 4 0),?_,?_,forever 4,?_⟩
  · intro eq
    have answer := (reads 6 _).mpr (start 6)
    rw [eq] at answer
    have here := (reads _ _).mp answer
    simp [dates,side] at here
  · intro v here _ agrees late
    have signal := (reads 6 _).mpr (start 6)
    rw [agrees 6 rfl] at signal
    have input := (reads 6 v).mp signal
    have at5 := (sync (partner 6 (by decide)).2.2.1 v 0).mpr input
    exact cut 4 (by decide) v rfl here at5 _ (partner 4 (by decide))
      ((sync (partner 4 (by decide)).2.2.1 v 1).mpr late)
  intro w n here
  by_cases first : w.2 = 0
  · simp [dates,first] at here
  simpa [dates,first] using here

/-- Preserve the original power order and supply links while
allowing only histories in which the rival classes are separated. -/
def refuge : Scope frame Nat :=
  { dates with present := fun x v n => dates.present x (v.1,v.2+1) n }

private theorem steady (x : Nat) (v : W) (n l : Nat) :
    refuge.present x v n ↔ refuge.present x v l := by simp [refuge,dates]

theorem protectedLife :
    Stronger rank singular ∧
    (∃ b, Ascent rank singular 4 b) ∧
    (∀ n, refuge.present 4 (true,1) n) ∧
    alone refuge nature 4 ∧ ¬ Unbounded refuge 4 ∧ ¬ FromNature refuge 0 4 ∧
    ¬ Exercise refuge nature world := by
  have law : DatedLaws refuge :=
    ⟨fun _ _ _ _ no => no.elim,
      fun _ _ edge w n => laws.transmits _ _ edge (w.1,w.2+1) n⟩
  have alive (v : W) (n) : LiveAt refuge v n := live (v.1,v.2+1) n
  have mode : ModeWithGap refuge 4 := ⟨fun sub => (by decide : (4 : Nat) ≠ 0) (Witness.only sub),
    fun all => Bool.false_ne_true ((all (false,0) 0).resolve_left (by decide)).1⟩
  have renewal (w n y) (_ : Link refuge y 4) (here : refuge.present y w n) :
      renews refuge nature 4 y w n := fun _ l _ _ _ _ _ =>
    ⟨w,rfl,rfl,here,(steady _ _ _ _).mp here⟩
  obtain ⟨g,root,_,_,_,_,_,no⟩ := HumanLimits.limited ground powers law mode
  have eq := Witness.only root.1.1.1
  subst g
  have climb := strongerOfDestructive _ _ ax
  refine ⟨climb,(IV.p3 rank singular climb 4 (by unfold singular; decide)).2.1,
    forever 4,(forwardIff ground law alive mode renewal).mpr
      (fun w n l _ => (steady 4 w n l).mp),mode.2,no,?_⟩
  intro peril
  obtain ⟨w,n,l,e,_,gap,on,foe,edge,cutOff,_⟩ :=
    peril.witness 6 4 ⟨by decide,rfl⟩
  exact (cutsIff ground law (fun v => alive v l) gap).mp cutOff w rfl on
    (law.transmits _ _ edge.2.2.1 w n foe) ((steady _ _ _ _).mp on)

/-- The information attributed to the human matters. Test the
other mechanism of II.31, whose answer at one already distinguishes
zero reserve. The older name-based renewal continues to hold. -/
abbrev full := answers ExternalDurationTests.history ExternalDurationTests.mechanism

theorem forewarned :
    Exercise dates nature world ∧ alone dates full 4 ∧ ¬ Exercise dates full world := by
  have knows : alone dates full 4 := by
    intro w n l _ loss v here sameAnswer _ remains
    have zero : w.2 = 0 := by
      apply Classical.byContradiction
      intro late
      apply loss.2
      simpa [dates,late] using loss.1
    have no : ¬ full 4 w 1 True := by
      rintro ⟨a,law,yes⟩
      rw [(ExternalDurationTests.actIff _ _ _).mp law] at yes
      have enough : DurationKnowledgeTests.clock.present 4 w 1 := of_eq_true yes
      have le := (enough.resolve_left (by decide)).2
      omega
    have noLater : v.2 = 0 := by
      apply Classical.byContradiction
      intro late
      apply no
      rw [sameAnswer]
      exact ⟨_,(ExternalDurationTests.actIff _ _ _).mpr rfl,eq_true
        (show DurationKnowledgeTests.clock.present 4 v 1 from
          .inr ⟨(here.resolve_left (by decide)).1,by omega⟩)⟩
    apply loss.2
    have liveNow := (loss.1.resolve_left (by decide)).1
    simp [dates,noLater] at remains
    simp [dates,zero,liveNow,remains]
  refine ⟨exercise,knows,?_⟩
  intro danger
  exact (IV.p4 ground ExternalDurationTests.operation laws danger ax
    (show singular 4 from by unfold singular; decide) essential.1 (essential.2.withdrawal essential.1 (.inr rfl))).1 knows

/-- Opposite classes can coexist at the start only when both
lose their supply at the next date. Otherwise a living class
continues. Test the two initial answers to recover every date. -/
theorem twoAnswers {x y : Nat} (pos : 0 < x) (other : 0 < y) (apart : side y ≠ side x)
    (v : W) (n : Nat) :
    dates.present x v n ↔ tests x v () True ∧ (n = 0 ∨ ¬ tests y v () True) := by
  rw [reads,reads]
  by_cases zero : v.2 = 0
  · simp [dates,zero,Nat.ne_of_gt pos,Nat.ne_of_gt other]
    grind
  simp [dates,zero,Nat.ne_of_gt pos,Nat.ne_of_gt other]
  grind

/-- This accounts for *every* potential selection of reports,
including infinite selections and the empty selection. -/
theorem jointDurationIff (x : Nat) (pos : 0 < x) (others : Nat → Prop) :
    (∀ w, KnowsDuration dates (jointReport history rule x others) x w) ↔
      ∃ y, others y ∧ 0 < y ∧ side y ≠ side x := by
  constructor
  · intro known
    apply Classical.byContradiction
    intro none
    let v : W := (true,side x+1)
    have fixed (z : Nat) (live : dates.present z v 0) :
        tests z (true,0) = tests z v := by
      exact same (start _) live
    have agree : jointReport history rule x others (true,0) = jointReport history rule x others v := by
      refine jointIff.mpr ⟨fixed x (forever x 0),fun y key => fixed y ?_⟩
      by_cases zero : y = 0
      · exact .inl zero
      have eq : side y = side x :=
        Classical.byContradiction fun ne => none ⟨y,key,Nat.pos_of_ne_zero zero,ne⟩
      unfold v
      rw [← eq]
      exact forever y 0
    have on := (known _ _ agree 1).mpr (forever x 1)
    simp [dates,Nat.ne_of_gt pos] at on
  rintro ⟨y,key,positive,diff⟩ w v agree n
  obtain ⟨own,rest⟩ := jointIff.mp agree
  rw [twoAnswers pos positive diff w n,twoAnswers pos positive diff v n]
  unfold tests
  rw [own,rest y key]

/-- The very comparison used by IV.4. The human’s act fails to
encode the dates. Adding the answer of the stronger agent suffices
at every world. The resulting account has a changing regress
beginning at 6, which never passes through 4. -/
theorem together :
    ¬ DurationKnowledge.reads history dates 4 ∧
    (∀ w, KnowsDuration dates (jointReport history rule 4 (· = 6)) 4 w) ∧
    ∃ w v n l a, n < l ∧ history.acts w 4 a ∧ history.acts v 4 a ∧
      Loss dates 4 w n l ∧ dates.present 4 v l ∧
      apartTrace history rule w v (· = 6) (· = 4) := by
  have known := (jointDurationIff 4 (by decide) (· = 6)).mpr
    ⟨6,rfl,by decide,by decide⟩
  obtain ⟨no,_,_,_,w,v,n,l,a,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lt,_,_,one,two,_,
      loss,_,_,on,_,_,trace⟩ :=
    IV.p4 ground operation laws challenges ax (show singular 4 from by unfold singular; decide)
      essential.1 (essential.2.withdrawal essential.1 (.inr rfl))
  exact ⟨fun read => no (aloneOfReading ground operation read),known,w,v,n,l,a,lt,
    one,two,loss,on,trace _ (accounts (known w) loss)⟩

/-- The stronger III.4 comparison for every positive individual.
The joint report of this individual and its challenger suffices.
A regress of changed inputs can avoid both members of the pair
which supplies the individual. -/
theorem everyPair (x : Nat) (pos : 0 < x) :
    ¬ DurationKnowledge.reads history dates x ∧
    (∀ w, KnowsDuration dates (jointReport history rule x (· = x+2)) x w) ∧
    ∃ w v n l, n < l ∧ Loss dates x w n l ∧ dates.present x v l ∧
      tests x w = tests x v ∧ tests (mate x) w = tests (mate x) v ∧
      apartTrace history rule w v (· = x+2) (fun a => a = x ∨ a = mate x) := by
  have opp : side (x+2) ≠ side x := by unfold side; omega
  have known := (jointDurationIff x pos (· = x+2)).mpr ⟨_,rfl,by omega,opp⟩
  obtain ⟨w,n,l,e,lt,mode,here,source,edge,cut,step,_⟩ :=
    challenges.witness (x+2) x ⟨pos,rfl⟩
  have loss : Loss dates x w n l :=
    ⟨here,(cutsIff ground laws (fun u => live u l) mode).mp cut w rfl here
      (laws.transmits _ _ edge.2.2.1 w n source)⟩
  obtain ⟨no,z,v,link,_,_,on,same,fixed,trace⟩ :=
    outsideBoth ground operation laws (live w n) mode.1 loss (Nat.le_of_lt lt) (step w)
  have eq : z = mate x := link.2.2.1.2
  subst z
  exact ⟨no,known,w,v,n,l,lt,loss,on,same,fixed,trace _ (accounts (known w) loss)⟩

namespace MissingParts

/-- The person 4 and supplier 3 still operate as before. The
challengers are 6, 8, 10, ... . From 8 on they all belong to 4.
Each has an outgoing effect but no incoming supplier. -/
def agents (x : Nat) := 4 ≤ x ∧ x % 2 = 0

def order : World Nat := { world with
  internalTo := fun x z => x = z ∨ (z = 4 ∧ 8 ≤ x)
  canDestroy := fun y x => agents x ∧ y = x+2 }

def scope : Scope frame Nat := { dates with
  present := fun x => if 7 ≤ x then dates.present 4 else dates.present x
  via := fun y x => dates.via y x ∧ (x ≤ 4 ∨ x % 2 = 1) }

private theorem forget {x y} (edge : Link scope y x) : Link dates y x :=
  ⟨edge.1,edge.2.1,edge.2.2.1.1,edge.2.2.2⟩

private theorem keep {x y} (edge : Link dates y x) (ok : x ≤ 4 ∨ x % 2 = 1) :
    Link scope y x := ⟨edge.1,edge.2.1,⟨edge.2.2.1,ok⟩,edge.2.2.2⟩

theorem transmission : DatedLaws scope := by
  refine ⟨fun _ _ _ _ bad => bad.elim,?_⟩
  rintro _ x ⟨⟨pos,rfl⟩,ok⟩ v n
  have bound : 7 ≤ mate x ↔ 7 ≤ x := by unfold mate; split <;> omega
  by_cases big : 7 ≤ x
  · simp [scope,big,bound]
  simpa only [scope,bound,big,ite_false] using (sync (partner x pos).2.2.1 v n).mp

theorem higher : Destructive rank agents order.canDestroy :=
  fun x hx => ⟨x+2,by unfold agents at *; omega,
    by simp only [rank]; unfold agents at hx; omega,hx,rfl⟩

private theorem initial (x : Nat) : scope.present x (true,0) 0 := by
  simp only [scope]
  split <;> exact start _

private theorem gap (x : Nat) (pos : 0 < x) : ModeWithGap scope x := by
  refine ⟨fun sub => Nat.ne_of_gt pos (Witness.only sub),?_⟩
  intro all
  have yes := all (false,0) 0
  by_cases big : 7 ≤ x <;> simp [scope,dates,big,Nat.ne_of_gt pos] at yes

theorem encounters : Exercise scope tests order where
  witness := by
    rintro _ x ⟨⟨lo,even⟩,rfl⟩
    have out : Link scope (x+2) (x+1) := by
      have eq : mate (x+1) = x+2 := by unfold mate; split <;> omega
      have send := keep (partner (x+1) (by omega)) (.inr (by omega))
      rwa [eq] at send
    refine ⟨(true,0),0,1,x+1,by decide,gap x (by omega),initial _,initial _,out,?_,?_,?_⟩
    · intro v _ here event z edge
      have ok := edge.2.2.1.2
      have eq : x = 4 := by omega
      subst x
      have who : z = 3 := edge.2.2.1.1.2
      subst z
      exact cut 4 (by decide) v rfl here event 3 (forget edge)
    · intro w z edge on _ n _ _ _ _ _
      have ok := edge.2.2.1.2
      have eq : x = 4 := by omega
      subst x
      have who : z = 3 := edge.2.2.1.1.2
      subst z
      exact ⟨(true,2),same (transmission.transmits _ _ edge.2.2.1 w 0 on) (forever 4 0),
        same on (forever 3 0),forever 3 0,forever 3 _⟩
    · rintro a z (rfl|⟨rfl,large⟩) v
      · rfl
      simp [scope,show 7 ≤ a by omega]

/-- The first challenge is genuine. Later exclusions against
unsupported parts hold vacuously. There is exactly one stronger
outsider, so the personal loss survives but the ascent fails. -/
theorem obstruction :
    supplied scope team ∧ indispensable scope team 4 ∧
    (∀ y, feeds scope 4 y → ∃ k, ∀ v, send 4 k v = some y) ∧
    ¬ partSources scope order agents 4 ∧ ¬ alone scope tests 4 ∧
    feeds scope 4 3 ∧ Power frame 0 6 ∧ ¬ Link scope 4 6 ∧
    ¬ ∃ b, Ascent rank agents 4 b ∧ ∀ n, ¬ order.internalTo (b (n+1)) 4 := by
  have supply : supplied scope team := by
    intro x hx
    obtain ⟨y,inside,edge⟩ := essential.1 x hx
    exact ⟨y,inside,keep edge (.inl (by rcases hx with rfl|rfl <;> decide))⟩
  have need : indispensable scope team 4 := by
    intro group sub some work
    apply essential.2 group sub some
    intro x hx
    obtain ⟨y,inside,edge⟩ := work x hx
    exact ⟨y,inside,forget edge⟩
  obtain ⟨loss,g,y,z,_,_,_,_,_,root,_,_,_,_,_,_,path,_,power,off,_,_,danger,_⟩ :=
    IV.p4 ground operation transmission encounters higher
      (show agents 4 from by unfold agents; decide) supply (need.withdrawal supply (.inr rfl))
  have zero := Witness.only root.1.1.1
  have six : y = 6 := danger.2
  have three : z = 3 := by
    have partnerEq : 4 = mate z := (forget path.1).2.2.1.2
    have inv := (ExternalAscentTests.paired z (forget path.1).2.2.1.1).2.1
    rw [← partnerEq] at inv
    exact inv.symm
  subst g y z
  refine ⟨supply,need,fun y path => registered y (forget path.1),?_,loss,path,power,off,?_⟩
  · intro sources
    obtain ⟨u,edge,_⟩ := sources 8 (by unfold agents; decide) (by decide)
      (.inr ⟨rfl,by decide⟩) (gap 8 (by decide)) _ _ (initial 8)
    exact (by decide : ¬ (8 ≤ 4 ∨ 8 % 2 = 1)) edge.2.2.1.2
  · rintro ⟨b,up,off⟩
    have six (n : Nat) : b (n+1) = 6 := by
      have member := up.members (n+1)
      have ne := (up.above n).1
      have small : ¬ 8 ≤ b (n+1) := fun big => off n (.inr ⟨rfl,big⟩)
      unfold agents at member
      omega
    exact (by decide : (1 : Nat) ≠ 2) (up.distinct 1 2 ((six 0).trans (six 1).symm))

end MissingParts

end Ethica.Proofs.IV.HumanLimitsTests
