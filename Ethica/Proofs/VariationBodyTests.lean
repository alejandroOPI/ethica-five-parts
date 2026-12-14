import Ethica.Proofs.VariationBody
import Ethica.Proofs.GiftTests

namespace Ethica.Proofs.III.VariationBodyTests

open PartIII Affect ImitationTests CapacityTests GiftTests V

noncomputable section

/-- The same person meets object 3 twice. On the first occasion
movement 2 was unavailable. On the second it was already available. -/
def encounter (first blocked : Bool) : BodyTrial (3 : Nat) Not where
  d := { exhibit first true blocked with
    time := if first then 0 else 1
    record := fun _ e => e = (2 : Nat)
    entry := rfl }
  fixed := HEq.rfl
  cue := ()
  marked := shown first true blocked ()
  movement := (2 : Nat)
  localRule := by
    intro s z
    change Unit → Prop at s
    change Nat at z
    change (body first).available s z ↔ _
    by_cases hit : s () <;> cases first <;>
      simp only [Disposition.available,exhibit,body,hit,ite_true,ite_false] <;>
      by_cases eq : z = 2 <;>
      simp_all [scales,II.Tests.silent,observer]

theorem opposite :
    let trials := fun first => encounter first false
    HEq (trials true).d.viewer.body (trials false).d.viewer.body ∧
    (∃ i j, i ≠ j ∧ seeks (trials i).d.response ∧ avoids (trials j).d.response) := by
  intro trials
  refine ⟨HEq.rfl,(BodyTrial.oppositeIff trials).mpr
    ⟨id,fun no => no trivial,⟨true,Bool.false_ne_true,?_⟩,false,Bool.false_ne_true,?_⟩⟩
  · simp only [trials,BodyTrial.ready,encounter,exhibit,Disposition.available,body,ite_false]
    exact fun h => h.1 rfl
  · simp only [trials,BodyTrial.ready,encounter,exhibit,Disposition.available,body,ite_false]
    rfl

theorem twoDates :
    let early := encounter true false
    let late := encounter false false
    HEq early.d.viewer.body late.d.viewer.body ∧
    early.d.time < late.d.time ∧ HEq early.d.other late.d.other ∧
    HEq early.movement late.movement ∧ seeks early.d.response ∧ avoids late.d.response ∧
    early.d.response ≠ late.d.response := by
  intro early late
  have missing : ¬ early.ready := by
    simp only [early,BodyTrial.ready,encounter,exhibit,Disposition.available,body,ite_false]
    exact fun h => h.1 rfl
  have was : late.ready := by
    simp only [late,BodyTrial.ready,encounter,exhibit,Disposition.available,body,ite_false]
    rfl
  have rise := early.signs.1.mpr ⟨Bool.false_ne_true,missing,id⟩
  have fall := late.signs.2.mpr ⟨Bool.false_ne_true,was,fun no => no trivial⟩
  refine ⟨HEq.rfl,Nat.zero_lt_one,HEq.rfl,HEq.rfl,rise,fall,fun eq => ?_⟩
  rw [eq] at rise
  exact Nat.lt_asymm rise fall

theorem inhibition :
    let trials := fun first => encounter first (!first)
    (trials false).d.shown (trials false).cue ∧
    ¬ (∃ i j, i ≠ j ∧ seeks (trials i).d.response ∧ avoids (trials j).d.response) := by
  intro trials
  refine ⟨(trials false).marked,fun yes => ?_⟩
  obtain ⟨_,_,_,j,openNow,was⟩ := (BodyTrial.oppositeIff trials).mp yes
  cases j
  · exact openNow rfl
  · simp only [trials,BodyTrial.ready,encounter,exhibit,Disposition.available,body,ite_false] at was
    exact was.1 rfl

/-- Only movement 3 is available. Adding movement 2 takes this
body to the two-movement state in GiftTests. -/
def extra : II.Mind presentation := { observer with
  event := fun x e => (x = 1 ∧ e = 3) ∨ (x ≠ 1 ∧ e = 1)
  sees := fun y => y = 12
  localize := by
    rintro _ (⟨_,rfl⟩|⟨bad,_⟩) _
    · rfl
    · exact (bad rfl).elim
  occurrence := fun _ _ _ => Or.inr rfl
  discriminate := fun _ ne => ⟨1,Or.inr ⟨ne,rfl⟩,by change ¬ 6 = 12; decide⟩ }

def withExtra : Measures Bool := { scales with
  observer := fun b => if b then double else extra
  reports := by
    intro b
    cases b
    · rintro _ rfl
      exact ⟨Or.inl ⟨rfl,rfl⟩,rfl⟩
    · exact three.reports (true,false)
  events := fun b => if b then 2 else 1
  thoughts := fun b => if b then 2 else 1
  countBody := by
    intro b
    cases b
    · exact single (3 : Nat) (Or.inl ⟨rfl,rfl⟩)
        (by rintro _ (⟨_,eq⟩|⟨no,_⟩); exact eq; exact (no rfl).elim)
    · exact three.countBody (true,false)
  countMind := by
    intro b
    cases b
    · exact single (12 : Nat) rfl (fun _ h => h)
    · exact three.countMind (true,false) }

def richer : Disposition Unit := { body true with
  a := withExtra
  fixed := by rintro (_|_) (_|_) <;> rfl }

def second : BodyTrial (3 : Nat) Not where
  d := { exhibit true true false with
    own := richer
    sameBody := by rintro (_|_) <;> rfl }
  fixed := HEq.rfl
  cue := ()
  marked := shown true true false ()
  movement := (2 : Nat)
  localRule := by
    intro s z
    change Unit → Prop at s
    change Nat at z
    change richer.available s z ↔ (s () ∧ z = 2 ∧ ¬ richer.available (fun _ => False) z) ∨
      (¬ (s () ∧ z = 2) ∧ richer.available (fun _ => False) z)
    by_cases hit : s () <;> by_cases eq : z = 2 <;>
      simp [Disposition.available,richer,body,hit,eq,withExtra,extra,double,observer]

/-- The additional available movement changes both capacities.
The bodily rule, the contacted object, the target movement and
the joy are the same in both trials. -/
theorem equalGain :
    let a := encounter true false
    let b := second
    HEq a.movement b.movement ∧ a.openMark ∧ b.openMark ∧
    a.d.own.number (fun _ => False) = 0 ∧ b.d.own.number (fun _ => False) = 1 ∧
    a.d.own.number a.d.received = 1 ∧ b.d.own.number b.d.received = 2 ∧
    a.d.response = positive 1 ∧ b.d.response = a.d.response := by
  intro a b
  have one : a.d.received () := a.reception.mpr Bool.false_ne_true
  have two : b.d.received () := b.reception.mpr Bool.false_ne_true
  have sameA : a.d.response = positive 1 := changeAt true a.d.received one
  refine ⟨HEq.rfl,Bool.false_ne_true,Bool.false_ne_true,?_,?_,?_,?_,sameA,?_⟩
  · simp only [a,encounter,exhibit,Disposition.number,body,ite_false]; rfl
  · simp only [b,second,Disposition.number,richer,body,ite_false]; rfl
  · change (body true).number a.d.received = 1
    simp only [Disposition.number,body,one,ite_true]; rfl
  · change richer.number b.d.received = 2
    simp only [Disposition.number,richer,body,two,ite_true]; rfl
  · rw [sameA]
    change richer.change b.d.received = positive 1
    simp only [Disposition.change,richer,body,two,ite_true,ite_false]; rfl

end
end Ethica.Proofs.III.VariationBodyTests
