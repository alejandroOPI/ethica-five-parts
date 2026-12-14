import Ethica.Proofs.HopedGlory

namespace Ethica.Proofs.III.GiftChoice

open I II PartII PartIII Affect ApprovalEffort FavouredBelief PromotingAction
open PowerVariation HelpfulImage Imagery ImaginedAffection PreservingLove
open RequitedLove ReturnedJoy UngratefulResponse AwareEffort

variable {X A W O F G S R : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d : Trials o Nat} {r : CausalAccount f} {panel : X → Prop} {x a z : X}
  {u : Audience F x} {plan : PromotingAction.Plan X} {c : Occasion d r panel x a true}

/-- A direct channel to a current carrier suffices. No contrast
or even a physical occurrence is required of unused operations. -/
theorem issue (h : Ground f)
    (path : PursuingImages.toward c.q c.t c.m c.out (i.idea o.subject)
      (i.idea z) (d.date c.date))
    (direct : Link c.q (i.idea o.subject) (i.idea z)) :
    ∃ k, issued c (i.idea z) k := by
  obtain ⟨_,_,_,_,back,ex⟩ := path
  obtain ⟨k,track⟩ := c.law.register _ direct
  have via : route c.q c.out (i.idea o.subject) (i.idea z) k := ⟨⟨direct,back⟩,track⟩
  exact ⟨k,via,(onRoute h c.op c.law.returning via ex.1).1⟩

/-- Local test against the baseline. The comparison
is run only on the carrier recovered by III.12. -/
theorem begins (h : Ground f) (felt : c.feels)
    (act : Actual d r o.subject c.date z) (op : plan.operations z)
    (path : PursuingImages.toward c.q c.t c.m c.out (i.idea o.subject)
      (i.idea z) (d.date c.date))
    (direct : Link c.q (i.idea o.subject) (i.idea z))
    (need : requiresBody r o.subject panel)
    (base : TrialsOfPower (atTime d c.base) r panel)
    (now : TrialsOfPower (atTime d c.date) r panel)
    (localTest : PowerVariation.control (atTime d c.base) (atTime d c.date) r panel z) :
    Starts c plan z ∧ decisive r (d.date c.date) (d.date c.base) z a ∧
      decisive r (d.date c.date) (d.date c.base) (i.idea z) (i.idea a) := by
  have up : new (thinking (atTime d c.base) r panel)
      (thinking (atTime d c.date) r panel) (i.idea a) := felt
  obtain ⟨b,live,eq⟩ := (correspondence h need now _).mp up.1
  have id : b = a := by simpa only [i.faithful] using congrArg i.object eq
  subst b
  obtain ⟨_,input⟩ := live.2
  have on := occurs input
  have off : ¬ f.holds (d.date c.base) a := fun yes =>
    up.2 ((correspondence h need base _).mpr
      ⟨a,⟨live.1,(),member need live.1 yes⟩,rfl⟩)
  obtain ⟨_,physical,mental⟩ := localTest () _ live.1 on
  have one := isolate on off physical
  obtain ⟨_,idea⟩ := up.1.2
  have two := isolate (occurs idea) (mt (d.fidelity c.base a) off) mental
  obtain ⟨_,_,key,used⟩ := one.1
  obtain ⟨_,_,mark,run⟩ := two.1
  obtain ⟨req,law,own,_⟩ := act.input
  let atDate := d.during c.date
  obtain ⟨_,first,_,rfl,_⟩ := II.focused h atDate.toActivity atDate.a3 atDate.focus atDate.absent
  exact ⟨⟨op,issue h path direct,first,.edge (r.produces _ _ law _ own),act.event,
    act.seen,act.input,iff_of_true (used _ key) rfl,iff_of_true (run _ mark) rfl⟩,one,two⟩

/-- Look up a means only after finding the reminder. In
particular, two credible ways to procure the same result
may be on offer while only one is actually begun. -/
theorem choice (b : Delivery u G S R) (low high blank : S)
    (hope : Anticipation c (b.report low) (b.report high))
    (before : S → Prop) (openCases : before high ∧ before blank)
    (cold : ¬ seeks (b.report blank).heard.depicted)
    (h : Ground f) (reg : d.Registered r o.subject)
    (only : ∀ e, new (bodily (atTime d c.base) r panel)
      (bodily (atTime d c.start) r panel) e → e = a)
    (play : Replay d r panel x c.e c.start c.date)
    (now : TrialsOfPower (atTime d c.date) r panel)
    (control : ∀ z, d.event c.date o.subject z → IncludesNature f z x →
      PowerVariation.control (atTime d c.base) (atTime d c.date) r panel z)
    (positive : seeks u.depicted)
    (options : ∀ z, d.event c.date o.subject z → IncludesNature f z x →
      Link c.q (i.idea o.subject) (i.idea z) ∧ plan.operations z ∧ plan.pivotal x z ∧
      ∀ s, (b.report s).code (b.report s).deed = plan.key z) :
    ∃ v, Deed u c plan v ∧ IncludesNature f v x ∧
      decisive r (d.date c.date) (d.date c.base) v a ∧
      decisive r (d.date c.date) (d.date c.base) (i.idea v) (i.idea a) ∧
      (b.report low).glory plan v < (b.report high).glory plan v ∧
      (∃ s, before s ∧ 0 < (b.report s).glory plan v) ∧
      (∃ s, before s ∧ ¬ 0 < (b.report s).glory plan v) := by
  obtain ⟨felt,z,act,has,path⟩ := HopedGlory.renewed hope h reg only play now control
  obtain ⟨link,op,piv,code⟩ := options z act.event has
  obtain ⟨start,move,thought⟩ := begins h felt act op path link hope.need hope.base now
    (control z act.event has)
  have turn := (plan.turnsIff x z true).mpr piv
  have rank := (expected c h hope turn (code _) (code _)).1
  exact ⟨z,⟨start,turn,positive⟩,has,move,thought,rank,
    ⟨high,openCases.1,Nat.lt_of_le_of_lt (Nat.zero_le _) rank⟩,
    ⟨blank,openCases.2,mt (b.joy turn blank (code blank)).mp cold⟩⟩

end Ethica.Proofs.III.GiftChoice
