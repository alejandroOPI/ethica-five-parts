import Ethica.Proofs.FavouredBelief
import Ethica.Proofs.SharedTransitionTests

namespace Ethica.Proofs.III.FavouredBeliefTests

open I II PartII AwareEffort Imagery PowerVariation ImaginedAffection PursuingImages
open HelpfulImageTests HinderingImageTests SupportForImagesTests PreservingLoveTests
open RecallReliefTests FavouredBelief

abbrev affirm := presents d 1 (signature ideas) excludes 1 3 2 2 ∧ work 2 ∧
  toward scope history rule send 11 14 (d.date 2)

/-- Both readings of the claim "2 is here" use the same event
at the original encounter and the same signature to present 2.
The role of presence in the picture will be varied below. -/
def claim (up : Bool) : Occasion d account panel 2 6 up where
  base := if up then 0 else 2
  date := if up then 2 else 3
  start := 1
  e := 3
  vetoes := excludes
  depicted := HelpfulImageTests.image _ (by split <;> decide)
  K := Unit
  Act := Prop
  N := Nat
  q := scope
  t := history
  m := rule
  out := send
  p := powers
  op := op
  members := group
  nature := name
  world := quiet
  view := display
  dates := HelpfulImageTests.dated _
  law := SupportForImagesTests.laws
  within := by
    intro v same _
    have eq : d.date (if up then 2 else 3) = v := (display.same _ _ _).mp same
    rw [← eq]
    cases up
    · exact ⟨.inl rfl,rfl,.inr rfl⟩
    exact ⟨.inl rfl,rfl,.inl rfl⟩
  positive := by
    rintro rfl
    refine ⟨earlier d (small _),common,?_,joint,minimal⟩
    intro z ev origin
    rw [carrierOnly 2 (by decide) z ev origin]
    exact ((isolated 2 (by decide)) () 6 (.inr rfl) ⟨rfl,.inr rfl⟩).choose_spec.2
  J := Nat
  archive := memory
  keys := keys
  negative := by
    rintro rfl
    refine ⟨4,4,2,((matched 3) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2,
      (partner (z := 14) (.inr rfl)).2.2,minimal _ (.inr rfl),
      ⟨(),rfl,fun _ => rfl,monitor⟩,by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
      fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id,?_⟩
    intro w
    simp [frame,live,pattern]
    grind

theorem positive (gain : new (mind 0) (mind 2) 16) : affirm := by
  have yes := (claim true).personal ground reg gain
  obtain ⟨_,z,ev,origin,toward,_⟩ := sustain (a := 6) ground op reg
    (HelpfulImageTests.image 2 (by decide)) (earlier d (small _)) common gain (by
      intro z ev origin
      rw [carrierOnly 2 (by decide) z ev origin]
      exact ⟨(),((isolated 2 (by decide)) () 6 (.inr rfl) ⟨rfl,.inr rfl⟩).choose_spec.2⟩)
    display (HelpfulImageTests.dated _) SupportForImagesTests.laws (claim true).within joint minimal
  have eq := carrierOnly 2 (by decide) z ev origin
  subst z
  exact ⟨(claim true).depicted,yes,toward⟩

theorem negative (loss : new (mind 3) (mind 2) 16) : tries :=
  (claim false).personal ground reg loss

open SharedTransition SharedTransitionTests ThirdPartyCause

/-- In this picture 2's return is the only difference. It either
allows one new move or prevents an old one. The two pictures are
distinguished from the imagined presence of 2 in the viewer. -/
def situation : Picture Bool Nat where
  prior _ := false
  active s y := s = true ∧ y = 2
  without s y := if y = 2 then false else s
  absent := by intro s y; split <;> simp_all
  others := by intro s y z diff; split <;> simp_all <;> grind

def powerOf (up s : Bool) := if s = up then 1 else 0

theorem depicts (up) : situation.depicts (powerOf up) true 2 up := by
  cases up <;> simp [Picture.depicts,situation,turns,powerOf]

theorem legible (up) : situation.legible (powerOf up) [1] 2 true := by
  cases up <;> simp [Picture.legible,separates,situation,crosses,powerOf]

theorem aligned (up) : (claim up).aligns [1]
    (read (powerOf up false)) (read (powerOf up true)) := by
  intro k mem _
  have eq : k = 1 := by simpa using mem
  subst k
  · constructor
    all_goals
      intro req law z member
      change Rule 16 req at law
      have input : z = 11 ∨ z = 13 ∨ z = 14 := by
        cases law <;> simp [pair] at * <;> grind
      rcases input with rfl|rfl|rfl <;> cases up <;>
        simp [claim,SharedTransitionTests.read,powerOf,d,account,acts,stage,ideas,live,pattern]

theorem favour (up : Bool) : (claim up).feels ∧ (claim up).aim := by
  obtain ⟨_,_,stop,_⟩ := RecallReliefTests.fulfilled
  have within (v) (same : display.atLevel 1 (d.date 2) = display.atLevel 1 v)
      (_ : frame.holds v 11) : scope.present 11 v 0 := by
    have eq : d.date 2 = v := (display.same _ _ _).mp same
    exact eq ▸ ⟨.inl rfl,rfl,.inl rfl⟩
  obtain ⟨_,a,gained,_,all⟩ :=
    III.p25 ground op reg originalLove need (power 0) (power 1)
      (by decide : 1 ≤ 2) common
      ⟨4,⟨rfl,.inr (.inl rfl),.inl rfl⟩,.inr (.inl ⟨.inr rfl,.inr rfl⟩)⟩ PreservingLoveTests.clear
      useAgain (power _) (by
        intro z ev origin
        rw [carrierOnly 2 (by decide) z ev origin]
        exact isolated _ (by decide)) display (HelpfulImageTests.dated _) SupportForImagesTests.laws
      within joint minimal stop (fun a added => shortage a added.1.1) (by
        intro a added z ev origin
        rw [newOnly a added,carrierOnly 2 (by decide) z ev origin]
        exact ((matched 4) () 6 rfl ⟨rfl,.inr rfl⟩).choose_spec.2)
  have eq : a = 6 := by
    obtain ⟨b,check,same⟩ := gained.1.1
    have id : b = a := by simpa only [ideas.faithful] using congrArg ideas.object same
    subst b
    rcases check with rfl|ok
    · exact (gained.2 ((correspondence ground need (power 0) _).mpr
        ⟨5,(actionIff 0 5).mpr ⟨.inl rfl,rfl,by decide⟩,rfl⟩)).elim
    exact ok
  subst a
  exact all situation (powerOf up) [1] (fun s => size (powerOf up s))
    (fun s => graded [1] (size (powerOf up s))) (depicts up) (legible up) (claim up) (aligned up)

theorem both :
    affirm ∧ ¬ frame.holds (d.date 2) 2 ∧
    presents d 1 (signature ideas) excludes 1 3 3 2 ∧ tries :=
  ⟨positive (favour true).1,HelpfulImageTests.specific.1,(claim false).depicted,
    (favour false).2⟩

/-- Entertain the bad news on the successful trial instead.
The same monitor now answers yes. Even supplying an earlier
intact trace cannot turn that answer into a request for denial. -/
def misplaced : Occasion d account panel 2 6 false :=
  { claim false with
    date := 2
    depicted := (claim true).depicted
    within := (claim true).within
    positive := fun bad => (Bool.false_ne_true bad).elim
    archive := Coactivation.imprint (fun j z : Nat => j = 1 ∧ z = 4) 2
    negative := by
      intro _
      refine ⟨4,4,1,fun _ _ hit => hit,
        (partner (z := 14) (.inr rfl)).2.2,minimal _ (.inr rfl),
        ⟨(),rfl,fun _ => rfl,monitor⟩,by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩,
        fun _ _ => Nat.le_refl _,fun _ _ _ _ _ => id,?_⟩
      intro w
      simp [frame,live,pattern]
      grind }

theorem failedDenial :
    situation.depicts (powerOf false) true 2 false ∧
    situation.legible (powerOf false) [1] 2 true ∧
    score [1] 0 < score [1] 1 ∧
    ¬ misplaced.aligns [1] (SharedTransitionTests.read 1) (SharedTransitionTests.read 0) ∧
    ¬ misplaced.feels ∧ ¬ misplaced.aim := by
  have absent : ¬ misplaced.feels := fun felt => felt.2 felt.1
  refine ⟨depicts false,legible false,by rw [value,value]; decide,?_,absent,?_⟩
  · intro link
    exact absent (fromReports ground reg SharedTransitionTests.yes SharedTransitionTests.no
      SharedTransitionTests.change situation (powerOf false) [1]
      (fun s => size (powerOf false s)) (fun s => graded [1] (size (powerOf false s)))
      (depicts false) (legible false) misplaced link).1
  change ¬ RecallRelief.Attempt scope history rule send keys 11 (d.date 2) _ 2 2
  rintro ⟨_,_,⟨_,_,v,_,_,⟨_,rfl,_,_,a,act,eq⟩,off,_⟩,_⟩
  change a = response (d.date 2) 11 at act
  subst a
  change response (d.date 2) 11 = v at eq
  exact off (eq ▸ (show response (d.date 2) 11 from ⟨.inl rfl,rfl,rfl⟩))

end Ethica.Proofs.III.FavouredBeliefTests
