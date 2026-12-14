import Ethica.Proofs.Wonder
import Ethica.Proofs.AccidentalAffectTests

namespace Ethica.Proofs.III.WonderTests

open I II Coactivation BodilyDispositions Imagery RecalledAffect AttentionSpan
  AccidentalAffectTests Wonder

abbrev Trial := Look d account archive ink excludes

def grip (delay j : Nat) := if j < delay then 1 else 0

/-- The familiar visitor 2 recalls 3. Now 2 can also reappear
in the impression 8 produced by a different visitor 9. -/
def old (delay : Nat) : Trial where
  now := 2
  x := 2
  e := 4
  hit := touch 2 (.inr (.inl rfl))
  marked := ⟨2,rfl,.inl ⟨rfl,.inl rfl⟩⟩
  clear := clear 2 2
  focus z := z = 2
  attend := ⟨2,rfl⟩
  complete := by
    rintro _ rfl k key
    exact ⟨key,.inl ⟨rfl,.inl rfl⟩⟩
  hold := grip delay
  pull _ := 1

def visitor (novel familiar : Bool) (attend : novel = true ∨ familiar = true) : Trial where
  now := 5
  x := 9
  e := 8
  hit := AccidentalAffectTests.fresh 5 (.inl rfl)
  marked := ⟨9,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩
  clear := clear 5 9
  focus z := (novel = true ∧ z = 9) ∨ (familiar = true ∧ z = 2)
  attend := attend.elim (fun yes => ⟨9,.inl ⟨yes,rfl⟩⟩) (fun yes => ⟨2,.inr ⟨yes,rfl⟩⟩)
  complete := by
    rintro _ (⟨_,rfl⟩|⟨_,rfl⟩) k key
    · exact ⟨key,.inr (.inr ⟨rfl,rfl⟩)⟩
    · exact ⟨key,.inl ⟨rfl,.inr rfl⟩⟩
  hold _ := 0
  pull _ := 1

abbrev focused := visitor true false (.inl rfl)
abbrev mixed := visitor true true (.inl rfl)
abbrev common := visitor false true (.inr rfl)

theorem pairedOld (k) : (old k).paired 2 3 :=
  ⟨rfl,by simp [old],1,mem 2 (by decide),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    link 2 (.inl rfl),clear _ _,clear _ _⟩

theorem pairedMark (b : Bool) : (visitor b true (.inr rfl)).paired 2 3 :=
  ⟨.inr ⟨rfl,rfl⟩,by simp [visitor],1,mem 5 (by decide),⟨rfl,.inl rfl⟩,⟨rfl,.inr rfl⟩,
    link 5 (.inr rfl),clear _ _,clear _ _⟩

theorem unknown (b : Bool) : (visitor true b (.inl rfl)).singular 9 := by
  refine ⟨9,rfl,?_⟩
  rintro t _ ⟨z,⟨_,eq⟩,key⟩
  change z = 9 at key
  omega

theorem familiar (k) : (old k).familiar := .inl ⟨3,pairedOld k⟩

theorem shared : common.familiar := by
  right
  rintro z (⟨bad,_⟩|⟨_,rfl⟩)
  · contradiction
  exact ⟨3,pairedMark false⟩

/-- Both sides of the Latin disjunction are exercised on actual
presentations. Even the very same impression 8 prompts different
looks according to which of its two marks is used as the probe. -/
theorem compare (l : Trial) (known : l.familiar) (quick : l.priority) :
    (∃ p q, l.run p ∧ focused.run q) ∧
    ∀ p q, l.run p → focused.run q → ∀ k, 0 < k →
      dwell p (k+1) = 1 ∧ dwell q (k+1) = k+1 := by
  obtain ⟨_,_,_,_,possible,all⟩ := III.p52 l focused ground reg known quick
    ⟨9,.inl ⟨rfl,rfl⟩,unknown false⟩
  refine ⟨possible,fun p q left right k pos => ?_⟩
  obtain ⟨one,_,long⟩ := all p q left right k pos
  refine ⟨one,long ?_⟩
  rintro z (⟨_,rfl⟩|⟨bad,_⟩)
  · exact unknown false
  contradiction

theorem eitherRoute (k : Nat) (pos : 0 < k) :
    ∃ p q s, (old 0).run p ∧ common.run q ∧ focused.run s ∧
      dwell p (k+1) = 1 ∧ dwell q (k+1) = 1 ∧ dwell s (k+1) = k+1 := by
  obtain ⟨⟨p,s,left,right⟩,all⟩ := compare _ (familiar 0) (fun _ _ => Nat.zero_lt_one)
  obtain ⟨q,mid⟩ := common.possible
  exact ⟨p,q,s,left,mid,right,(all p s left right k pos).1,
    ((compare _ shared (fun _ _ => Nat.zero_lt_one)).2 q s mid right k pos)⟩

/-- The new feature is still being attended. One other selected
probe suffices to undo the strict comparison. -/
theorem escape (k : Nat) (pos : 0 < k) :
    mixed.singular 9 ∧ mixed.focus 9 ∧ mixed.suggests 3 ∧
    ∀ p q, (old 0).run p → mixed.run q → dwell p (k+1) = dwell q (k+1) := by
  have other := mixed.recalled ground reg (pairedMark true)
  obtain ⟨_,_,_,_,_,all⟩ := III.p52 _ mixed ground reg (familiar 0)
    (fun _ _ => Nat.zero_lt_one)
    ⟨9,.inl ⟨rfl,rfl⟩,unknown true⟩
  refine ⟨unknown true,.inl ⟨rfl,rfl⟩,other,fun p q first second => ?_⟩
  rw [(all p q first second k pos).1]
  exact (mixed.duration second (fun j lt => by omega) ⟨3,other,Nat.zero_lt_one⟩
    (show 0+1 ≤ k+1 by omega)).symm

/-- The companion is already imagined at the sensory trial,
before any step of the attention path. A tie keeps attention on
the old object for k more observations. The delay is arbitrary. -/
theorem delayed (k n : Nat) (enough : k+1 ≤ n) :
    (old k).familiar ∧ Image d account ink excludes 1 2 3 ∧ (old k).suggests 3 ∧
    ∀ p, (old k).run p → dwell p n = k+1 := by
  have other := (old k).recalled ground reg (pairedOld k)
  have copy := other
  obtain ⟨_,_,t,_,_,met,image⟩ := copy
  have date : t = 1 := met.1
  subst t
  refine ⟨familiar k,image,other,fun p run => (old k).duration run ?_ ⟨3,other,?_⟩ enough⟩
  · rintro j lt ⟨y,_,win⟩
    simp [old,grip,lt] at win
  simp [old,grip]

end Ethica.Proofs.III.WonderTests
