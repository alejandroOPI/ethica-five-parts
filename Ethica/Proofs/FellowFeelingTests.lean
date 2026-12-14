import Ethica.Proofs.FellowFeeling
import Ethica.Proofs.ImaginedAffectionTests
import Ethica.Proofs.CapacityTests

namespace Ethica.Proofs.III.FellowFeelingTests

open I II PartII PartIII Affect Imagery ImaginedAffection FellowFeeling
open DispositionTests (frame ground ideas account inputs)
open ImageTrials (d hit reg eventIff)
open ImageTests (quiet clear)

noncomputable section

/-- The first constitution needs one sign and is stopped by
another. The second is normally active and stops at the first
sign. The two bodies have the same possible movement. -/
def ready (gain : Bool) (input : Bool → Prop) :=
  if gain then input false ∧ ¬ input true else ¬ input false

open Classical in
def player (gain : Bool) : Disposition Bool where
  State := Bool
  a := CapacityTests.scales
  state input := if ready gain input then true else false
  fixed s t := by cases s <;> cases t <;> rfl

def pos (gain k : Bool) := gain = true ∧ k = false
def neg (gain k : Bool) := k = gain

def build (gain : Bool) : Constitution Bool where
  body := player gain
  rule e p q := e = (2 : Nat) ∧ p = pos gain ∧ q = neg gain
  realizes := by
    intro input e
    have enabled : (player gain).available input e ↔ e = (2 : Nat) ∧ ready gain input := by
      by_cases ok : ready gain input
      · simp only [Disposition.available,player,ok,ite_true,and_true]
        exact Iff.rfl
      simp only [Disposition.available,player,iff_false_intro ok,and_false,iff_false]
      exact fun h => h.1 rfl
    rw [enabled]
    constructor
    · rintro ⟨rfl,yes⟩
      refine ⟨_,_,⟨rfl,rfl,rfl⟩,?_,?_⟩
      · rintro _ ⟨rfl,rfl⟩
        exact yes.1
      intro k same
      change k = gain at same
      subst k
      cases gain
      · exact yes
      · exact yes.2
    rintro ⟨_,_,⟨rfl,rfl,rfl⟩,on,off⟩
    refine ⟨rfl,?_⟩
    cases gain
    · exact off false rfl
    · exact ⟨on false ⟨rfl,rfl⟩,off true rfl⟩

def role (them : Bool) (body : Nat) := if body = 1 then build them else build true

private theorem like (p : Constitution Bool) : p.alike p := by
  have idMap : p.simulates p := ⟨id,fun _ _ same => same,fun _ _ _ ok =>
    ⟨_,_,ok,fun _ => id,fun _ => id⟩⟩
  exact ⟨idMap,idMap⟩

/-- Body 1 is affected by 2, producing 4. The rule for 6 in
body 3 is exercised by 1 and 3 together with 4 and 10. -/
private theorem source : BodilyDispositions.contact d.event account d.date 0 1 2 4 := by
  obtain ⟨x,ev,ne,req,law,own,other,acts⟩ := DispositionTests.incoming (ImageTrials.setting 0)
  exact ⟨ev,by decide,req,law,own,by
    change req = inputs 4 at law
    rw [law]
    exact .inl ⟨by decide,by decide,.inr rfl⟩,acts⟩

def marks (alternate : Nat) (k : Bool) := if k then alternate else 4
def openAll (_ : Bool) := False
abbrev picture (z : Nat) := shown frame (marks z) 4
abbrev read (z : Nat) := received d 0 (marks z) openAll

private theorem closed {v y : Nat} (away : v < 4 ∨ 9 < v) (key : 3 ≤ y) (le : y ≤ 5)
    (ne : v ≠ y) : ¬ Involves frame v y := by
  intro path
  cases path with
  | self => exact ne rfl
  | @via _ z _ req tail =>
    have zero : z = 0 := by simp [frame,inputs] at req; omega
    subst z
    have root : Substance frame 0 := by
      refine ⟨.inl rfl,?_⟩
      intro a on
      simp [frame,inputs] at on
      exact on
    have := involvesSelf _ root tail
    omega

private theorem safe : separate d 0 (build true) (marks 5) 4 := by
  intro k _ z ev _
  have eq : z = 6 := (eventIff 0 z).mp ev
  subst z
  have bounds : marks 5 k = 4 ∨ marks 5 k = 5 := by cases k <;> simp [marks]
  refine ⟨by omega,?_⟩
  intro v req away
  simp [frame,inputs] at req
  exact closed (by omega) (by omega) (by omega) (by omega)


private theorem off (alternate) (ok : alternate = 3 ∨ alternate = 5) :
    ¬ picture alternate true := by
  change ¬ Involves frame 4 alternate
  intro path
  cases path with
  | self => omega
  | via req tail =>
    simp [frame,inputs] at req
    exact closed (by omega) (by omega) (by omega) (by omega) tail

private theorem gain (alternate) (ok : alternate = 3 ∨ alternate = 5) :
    seeks ((build true).body.change (picture alternate)) := by
  have allow : ready true (picture alternate) := ⟨.self _,off alternate ok⟩
  have initial : ¬ ready true (fun _ => False) := fun h => h.1
  simp only [build,player,Disposition.change,allow,ite_true,ite_eq_right initial]
  exact Nat.zero_lt_one

private theorem falls : avoids ((build false).body.change (picture 5)) := by
  have deny : ¬ ready false (picture 5) := fun h => h (.self _)
  have initial : ready false (fun _ => False) := id
  simp only [build,player,Disposition.change,initial,ite_true,ite_eq_right deny]
  exact Nat.zero_lt_one

/-- Successful copying for either original orientation of the
real body. In both cases the viewer *pictures* a body like its own. -/
theorem imaged (b : Bool) :
    presents d 3 (signature ideas) quiet 0 6 0 1 ∧
    presents d 3 (signature ideas) quiet 0 6 0 4 ∧
    IncludesNature frame 6 3 ∧ IncludesNature frame 6 4 ∧ Involves frame 6 1 ∧
    (∀ k, (build true).tests k → (read 5 k ↔ picture 5 k)) ∧
    seeks ((build true).body.change (picture 5)) ∧
    seeks ((build true).body.change (read 5)) ∧
    ((build true).alike (role b 1) → seeks ((role b 1).body.change (picture 5))) := by
  obtain ⟨personImage,image,z,act,inc,person,_,same,copy,_,real⟩ :=
    III.p27 (n := 0) (mark := marks 5) (inhibit := openAll)
      ground reg source (hit 4 (.inl rfl))
      (.inl ⟨rfl,.inr (.inr (.inl ⟨by decide,by decide,.inl rfl⟩))⟩)
      (Nat.le_refl _) (clear 0 4) (clear 0 1)
      (fun lt => (Nat.lt_irrefl _ lt).elim) (fun lt => (Nat.lt_irrefl _ lt).elim)
      (role b) (build true) (like _) safe
      (fun _ _ _ => id)
  have eq : z = 6 := (eventIff 0 z).mp act.event
  subst z
  have happy := gain 5 (.inr rfl)
  have moved := copy.1.mpr happy
  exact ⟨personImage,image,act.nature,inc,person (.inl 1) (.self 1),same,happy,moved,
    fun likeness => (real likeness).1.mp moved⟩

/-- The second body passes the same perceived signs and has
the same possible movement, yet actually loses what the viewer
and the depicted person gain. -/
theorem mistaken :
    (role false 3).alike (build true) ∧
    ¬ (role false 3).alike (role false 1) ∧
    seeks ((role false 3).body.change (read 5)) ∧
    seeks ((build true).body.change (picture 5)) ∧
    avoids ((role false 1).body.change (picture 5)) := by
  obtain ⟨_,_,_,_,_,_,pictured,moved,real⟩ := imaged false
  exact ⟨like _,fun yes => Nat.lt_asymm (real yes) falls,moved,pictured,falls⟩

/-- In the same physical encounter, let a rule consult a sign
of body 3 itself. That sign is available in the viewer's affection
by II.16. It is absent from 4. Even with the very same constitution
and all marks open the gain now fails. -/
theorem ownSign :
    (role true 3).alike (role true 1) ∧ (∀ k, ¬ openAll k) ∧
    presents d 3 (signature ideas) quiet 0 6 0 4 ∧
    picture 3 false ∧ read 3 false ∧ ¬ picture 3 true ∧ read 3 true ∧
    ¬ separate d 0 (build true) (marks 3) 4 ∧
    seeks ((role true 1).body.change (picture 3)) ∧
    (role true 3).body.change (read 3) = ⟨0,0⟩ := by
  have both := II.p16 ground.cognition
    (BodilyDispositions.physical d.event account d.date 0) (hit 4 (.inl rfl))
  have present := (eventIff 0 6).mpr rfl
  have seen := d.represented ground reg 0 _ present
  have selfSign : read 3 true := ⟨id,6,present,seen,both.1.2 (.inl 3) (.self 3)⟩
  have stop : ¬ ready true (read 3) := fun h => h.2 selfSign
  have base : ¬ ready true (fun _ => False) := fun h => h.1
  refine ⟨like _,fun _ => id,(imaged true).2.1,.self _,
    ⟨id,6,present,seen,both.2.1.2 (.inl 4) (.self 4)⟩,off 3 (.inl rfl),selfSign,
    ?_,gain 3 (.inl rfl),?_⟩
  · intro protect
    have consult : (build true).tests true :=
      ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inr rfl⟩
    exact off 3 (.inl rfl) (clean protect _ consult selfSign)
  change (build true).body.change (read 3) = _
  simp only [build,player,Disposition.change,ite_eq_right stop,ite_eq_right base]
  rfl

namespace Recall

open ImaginedAffectionTests.Unlabelled.Comparison
open BodilyDispositions

/-- The test for 7 is consulted, but 7 is absent from the
display. Blocking this sign leaves the displayed 4 available. -/
def blocked (k : Bool) := k = true
abbrev display (keep : Bool) := shown (world keep) (marks 7) 4
abbrev heard (keep : Bool) (stop : Bool → Prop) := received (replay keep) 1 (marks 7) stop
abbrev responds (b : Bool) (input : Bool → Prop) :=
  if b then seeks ((build b).body.change input) else avoids ((build b).body.change input)

private theorem absent {keep : Bool} {z y : Nat} (outside : z < 6 ∨ 9 < z)
    (ne : z ≠ y) (large : 4 ≤ y) : ¬ Involves (world keep) z y := by
  have confined {a b} (dep : Involves (world keep) a b) :
      (a < 6 ∨ 9 < a) → b = a ∨ b < 4 := by
    induction dep with
    | self => exact fun _ => .inl rfl
    | @via u v w edge _ ih =>
      intro small
      have low : v < 4 := by
        cases keep <;> simp [world,frame,inputs] at edge <;> omega
      have := ih (.inl (by omega))
      omega
  exact fun dep => (confined dep outside).elim (fun eq => ne eq.symm) (Nat.not_lt_of_ge large)

private theorem safe (keep b) : separate (replay keep) 1 (build b) (marks 7) 4 := by
  intro k _ z ev _
  have eq : z = 9 := (eventIff 1 z).mp ev
  subst z
  have bounds : marks 7 k = 4 ∨ marks 7 k = 7 := by cases k <;> simp [marks]
  refine ⟨by omega,?_⟩
  intro v req away
  cases keep <;> simp [world,frame,inputs] at req <;>
    exact absent (by omega) (by omega) (by omega)

private theorem pictured (keep b) : responds b (display keep) := by
  have yes : display keep false := .self _
  have no : ¬ display keep true :=
    absent (y := 7) (z := 4) (.inl (by decide)) (by decide) (by decide)
  cases b
  · have deny : ¬ ready false (display keep) := fun h => h yes
    have base : ready false (fun _ => False) := id
    simp only [responds,ite_eq_right Bool.false_ne_true,build,player,Disposition.change,base,
      ite_true,ite_eq_right deny]
    exact Nat.zero_lt_one
  · have allow : ready true (display keep) := ⟨yes,no⟩
    have base : ¬ ready true (fun _ => False) := fun h => h.1
    simp only [responds,build,player,Disposition.change,allow,ite_true,ite_eq_right base]
    exact Nat.zero_lt_one

private theorem nine : (replay true).event 1 3 9 := (eventIff 1 9).mpr rfl

private theorem retained {u : Nat} (old : IdeaOrder (world true) (code true)
    ((code true).idea u) ((code true).idea 6)) :
    IdeaOrder (world true) (code true) ((code true).idea u) ((code true).idea 9) := by
  simp only [IdeaOrder,(code true).faithful] at old ⊢
  exact .inr ⟨rfl,old.resolve_right (by simp)⟩

private theorem knows : DetectsEarlier (replay true) 3 1 := by
  rintro j lt u ⟨z,ev,old⟩ missing
  have zero : j = 0 := by omega
  subst j
  have eq : z = 6 := (eventIff 0 z).mp ev
  subst z
  exact (missing ⟨9,nine,retained old⟩).elim

/-- The original event 6 is gone. Its replacement 9 carries
its requirements without a causal path from 4. Imitation works
for both orientations of the very same movement. -/
theorem copied (b : Bool) :
    Ground (world true) ∧ (replay true).date 0 ≠ (replay true).date 1 ∧
    ¬ (world true).holds ((replay true).date 1) 4 ∧
    DetectsEarlier (replay true) 3 1 ∧ ¬ DetectsOmissions (replay true) 3 1 ∧
    ¬ FiniteAnalysis (world true) ((replay true).event 1 3) ∧
    ¬ Path (world true).cause 4 9 ∧ blocked true ∧
    presents (replay true) 3 (signature (code true)) quiet 0 6 1 1 ∧
    presents (replay true) 3 (signature (code true)) quiet 0 6 1 4 ∧
    Actual (replay true) (rules true) 3 1 9 ∧ IncludesNature (world true) 9 4 ∧
    echoes ((build b).body.change (heard true blocked)) ((build b).body.change (display true)) ∧
    responds b (display true) ∧ responds b (heard true blocked) := by
  have past : contact (replay true).event (rules true) (replay true).date 0 1 2 4 := source
  have impact : contact (replay true).event (rules true) (replay true).date 0 3 4 6 :=
    hit 4 (.inl rfl)
  obtain ⟨person,image,z,act,inc,_,_,_,copy,_⟩ := III.p27 (n := 1) (mark := marks 7)
    (inhibit := blocked) (excludes := quiet) (basis true) (registered true) past
    impact (.inl ⟨rfl,.inl (.inr (.inr (.inl ⟨by decide,by decide,.inl rfl⟩)))⟩)
    (by decide) (clear 1 4) (clear 1 1) (by
      intro _
      have keep : covered (replay true) 3 (signature (code true)) 6 1 := by
        rintro k ⟨u,old,test⟩
        exact ⟨9,nine,u,retained old,test⟩
      exact ⟨keep,keep⟩)
    (fun _ => knows) (fun _ => build b) (build b) (like _) (safe true b) (by
      rintro k _ shown (rfl : k = true)
      exact absent (y := 7) (z := 4) (.inl (by decide)) (by decide) (by decide) shown)
  have eq : z = 9 := (eventIff 1 z).mp act.event
  subst z
  have path : ¬ Path (world true).cause 4 9 := ImaginedAffectionTests.misses (.inl rfl)
  have other := (ImaginedAffectionTests.recurrence 1 (by decide) 4 (.inl rfl)).2.1
  refine ⟨basis true,by decide,other,knows,?_,?_,path,rfl,person,image,act,inc,
    copy,pictured true b,?_⟩
  · intro detect
    have missing : ¬ current (replay true) 3 1 7 := by
      rintro ⟨y,ev,ord⟩
      have eq : y = 9 := (eventIff 1 y).mp ev
      subst y
      simp only [IdeaOrder,(code true).faithful] at ord
      simp [world,frame,inputs] at ord
    obtain ⟨test,yes,no⟩ := detect 7 missing
    exact no 4 ⟨9,nine,by simpa only [IdeaOrder,(code true).faithful] using inc.1⟩
      ((agree true 7 4 test).mp yes)
  · intro analysis
    exact path (recover (x := 4) (z := 9) (basis true) (code true)
      (narrowAnalysis analysis (by rintro _ rfl; exact nine))
      (by simpa only [IdeaOrder,(code true).faithful] using inc.1)).2
  · have moved := pictured true b
    cases b
    · exact copy.2.1.mpr moved
    · exact copy.1.mpr moved

private theorem quietResponse {b : Bool} {input : Bool → Prop} (off : ∀ k, ¬ input k) :
    (build b).body.change input = ⟨0,0⟩ := by
  have none : input = fun _ => False := funext fun k => propext (iff_false_intro (off k))
  rw [none]
  simp [Disposition.change]

/-- All Boolean marks of the original encounter recur in both
readings. Without retention, even an uninhibited observer with
the matching constitution has no change of power. -/
theorem missed (b : Bool) :
    Ground (world false) ∧
    presents (replay false) 3 (signature (code false)) quiet 0 6 1 1 ∧
    presents (replay false) 3 (signature (code false)) quiet 0 6 1 4 ∧
    ¬ DetectsEarlier (replay false) 3 1 ∧
    FiniteAnalysis (world false) ((replay false).event 1 3) ∧
    (∀ k, display false k ↔ display true k) ∧
    separate (replay false) 1 (build b) (marks 7) 4 ∧
    responds b (display false) ∧
    ∀ stop, (build b).body.change (heard false stop) = ⟨0,0⟩ := by
  obtain ⟨_,_,_,analysis,image,_,_,lost,_⟩ := ImaginedAffectionTests.Unlabelled.lostSource
  have joint : contact (replay false).event (rules false) (replay false).date 0 3 1 6 := by
    obtain ⟨ev,_,req,law,own,_,acts⟩ := hit 4 (.inl rfl)
    refine ⟨ev,by decide,req,law,own,?_,acts⟩
    rw [show req = inputs 6 from law]
    exact .inr (.inl ⟨by decide,by decide,.inl rfl⟩)
  have person := (marksIff (replay false) (basis false) (registered false) joint
    (by decide : 0 ≤ 1) (excludes := quiet) (clear 1 1)).mpr (by
      intro k key
      obtain ⟨z,ev,_,pass⟩ := image.2.2.2.2.2.2.2.1 k key
      exact ⟨z,ev,pass⟩)
  refine ⟨basis false,person,image,lost,analysis,?_,safe false b,pictured false b,fun _ => quietResponse ?_⟩
  · intro k
    cases k
    · exact iff_of_true (.self _) (.self _)
    exact iff_of_false (absent (z := 4) (y := 7) (.inl (by decide)) (by decide) (by decide))
      (absent (z := 4) (y := 7) (.inl (by decide)) (by decide) (by decide))
  · rintro k ⟨_,z,ev,_,path⟩
    have eq : z = 9 := (eventIff 1 z).mp ev
    subst z
    have bounds : marks 7 k = 4 ∨ marks 7 k = 7 := by cases k <;> simp [marks]
    generalize marks 7 k = m at bounds path
    cases path with
    | self => omega
    | @via _ v _ req tail =>
      simp [world,frame,inputs] at req
      exact absent (by omega) (by omega) (by omega) tail

/-- Swapping which sign is inhibited changes the outcome. Blocking
the displayed 4 eliminates the response even with retention. -/
theorem silenced (b : Bool) :
    responds b (heard true blocked) ∧
    (build b).body.change (heard true (· = false)) = ⟨0,0⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,response⟩ := copied b
  refine ⟨response,quietResponse ?_⟩
  rintro (_|_) hit
  · exact hit.1 rfl
  have tested : (build true).tests true := ⟨(2 : Nat),_,_,⟨rfl,rfl,rfl⟩,.inr rfl⟩
  have shown := clean (safe true true) true tested hit
  exact absent (z := 4) (y := 7) (.inl (by decide)) (by decide) (by decide) shown

end Recall

end
end Ethica.Proofs.III.FellowFeelingTests
