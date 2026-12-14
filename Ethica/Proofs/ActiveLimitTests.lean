import Ethica.Proofs.ActiveLimit
import Ethica.Proofs.StrengthOfDesireTests

namespace Ethica.Proofs.III.ActiveLimitTests

open I II PartII AwareEffort ActualEssence PowerVariation HelpfulImage RecalledAffect
open StrengthOfDesire StrengthOfDesire.Circuit ActiveJoy ActiveLimit KindsOfAffect
open HelpfulImageTests (World Scene frame ideas live pattern edge Rule ground o)
open SupportForImagesTests (name quiet group other powers partner)
open StrengthOfDesireTests (scope send laws)

/-- Same physical frame as III.37. Restrict actual exertions to
causal edges. Irrelevant items that happen to exist do not have
to be readable in an observation of 4. -/
def account : CausalAccount frame where
  rule := Rule
  exerts w z e := HelpfulImageTests.acts w z e ∧ edge z e
  produces := HelpfulImageTests.account.produces
  external := HelpfulImageTests.account.external
  present _ _ _ hit := hit.1.1
  covers := by
    intro w e yes
    obtain ⟨row,law,on⟩ := HelpfulImageTests.account.covers w e yes
    exact ⟨_,law,fun z key => ⟨on z key,HelpfulImageTests.account.produces _ _ law z key⟩⟩
  sufficient _ _ law _ on :=
    HelpfulImageTests.account.sufficient _ _ law _ (fun z key => (on z key).1)

/-- Preserve the occurrence of the carrier and whether the
additional response succeeds. Idle recall and fatigue agree. -/
def code (v : World) :=
  if v.1 then match v.2 with
    | .recall => 2
    | .idle | .fatigue => 1
    | _ => 0
  else 0

def observer : Observer ideas Nat where
  toActivity := o.toActivity
  subject := o.subject
  a3 := o.a3
  focus := o.focus
  absent := o.absent
  object := o.object
  includes := o.includes
  view _ := code

def display : II.Form.Display observer where
  write v z := v = z
  read s _ eq := (Eq.symm ((congrFun eq (code s)).mp rfl))

def event (n x e : Nat) := x = 1 ∧ (e = 4 ∨ n = 0 ∧ e = 6)

def d : Trials observer Nat where
  date n := (true,if n = 0 then .recall else .idle)
  actual := by rintro _ _ rfl; rfl
  fidelity _ e := (HelpfulImageTests.dated e _).mp
  event := event

def panel (e : Nat) := e = 6
theorem need : requiresBody account observer.subject panel :=
  fun _ eq => HelpfulImageTests.need _ (.inr eq)

theorem alternativesAt (n) (v) (same : code (d.date n) = code v) :
    d.date n = v ∨ (n ≠ 0 ∧ v = (true,Scene.fatigue)) := by
  rcases v with ⟨b,s⟩
  by_cases yes : n = 0 <;> cases b <;> cases s <;> simp_all [code,d]

theorem at6 (n) : frame.holds (d.date n) 6 ↔ n = 0 := by
  by_cases eq : n = 0 <;> simp [frame,live,d,eq]

theorem four (n) : d.event n 1 4 := ⟨rfl,.inl rfl⟩

theorem registration (n) : Registration (d.during n) account (event n) where
  dated _ e _ _ := HelpfulImageTests.dated e
  active := by
    rintro _ _ _ ⟨rfl,rfl|⟨zero,rfl⟩⟩
    · refine ⟨_,Rule.trace,rfl,?_⟩
      rintro _ rfl
      by_cases eq : n = 0 <;>
        simp [account,HelpfulImageTests.acts,d,Trials.during,live,pattern,edge,eq]
    exact member need rfl ((at6 n).mpr zero)
  stable := by
    intro x e _ hit z on v same
    change account.exerts (d.date n) z e at on
    rcases alternativesAt n v same with rfl'|⟨no,rfl⟩
    · exact rfl' ▸ on
    have eq : e = 4 := hit.2.resolve_right (fun yes => no yes.1)
    subst e
    have possible : z = 0 ∨ z = 1 ∨ z = 2 := by
      have key := on.2
      simp [edge] at key
      exact key
    rcases possible with rfl|rfl|rfl <;>
      simp [account,HelpfulImageTests.acts,d,live,pattern,edge,no] at on ⊢

theorem reg : d.Registered account 1 :=
  ⟨registration,⟨0,4,four 0,II.p12 _ ground (registration 0) 1 rfl 4 (four 0)⟩,
    fun no => (no rfl).elim⟩

abbrev day (n) := atTime d n

theorem power (n) : TrialsOfPower (day n) account panel := by
  refine ⟨⟨fun _ => registration n,⟨(),4,four n,d.represented ground reg _ _ (four n)⟩,
    fun no => (no rfl).elim⟩,?_,?_⟩
  · rintro _ ⟨(rfl : _ = 6),s,act⟩
    exact ⟨s,rfl,.inr ⟨(at6 _).mp (occurs act),rfl⟩⟩
  rintro _ _ (rfl : _ = 6) yes
  have eq := (at6 n).mp yes
  subst n
  obtain ⟨v,off,other⟩ := (HelpfulImageTests.power 2).remove () 6 (.inr rfl) ⟨rfl,.inr rfl⟩
  refine ⟨v,off,?_⟩
  intro z ne hit
  change z ≠ 11 at ne
  exact ⟨other z ne hit.1,hit.2⟩

/-- Two inputs. The first can supply the exercise. The second
inhibits that supply. At 11 the second wire copies the inhibitor.
At 14 the first wire receives either of its partner's answers.
Thus one successful and two unsuccessful solutions are possible. -/
abbrev Act := Bool → Prop

def answer (w : World) (x : Nat) (k : Bool) :=
  group x ∧ if k then w.2 = Scene.recall ∨ (x = 14 ∧ w.2 = Scene.idle)
    else w.2 = Scene.idle

def history : History frame World Act :=
  { StrengthOfDesireTests.history with
    acts := fun w x a => a = answer w x
    precedes := fun w => EventOrder frame (fun x _ => x) (fun x a => a = answer w x) }

def filter (x : Nat) (k : Bool) (a b : Prop) :=
  if k then (if x = 11 then a ∧ ¬ b else a ∨ b) else b

def rule : Mechanism frame Act Bool Prop where
  test a k := a k
  enabled _ _ := True
  uses u v := group v.1 ∧ u.1 = other v.1
  causal _ _ link := link.2.symm ▸ (partner link.1).2.2.2.2.2
  answer _ x k st := group x ∧ filter x k (st (other x) true True) (st (other x) false True)
  localAnswer := by
    intro _ x k a b same
    apply propext
    apply and_congr_right
    intro mem
    rw [propext (same (other x) true ⟨mem,rfl⟩ True),propext (same (other x) false ⟨mem,rfl⟩ True)]

theorem op : Operation powers history rule where
  law := by
    intro v x a
    have reads (y k) : Readout history rule v y k True ↔ answer v y k := by
      change (∃ b, b = answer v y ∧ b k = True) ↔ _
      simp
    have fixed (k) : answer v x k = rule.answer (history.source v) x k (Readout history rule v) := by
      change answer v x k =
        (group x ∧ filter x k (Readout history rule v (other x) true True)
          (Readout history rule v (other x) false True))
      rw [propext (reads _ _),propext (reads _ _)]
      by_cases yes : group x
      · rcases yes with rfl|rfl <;> cases k <;> simp [answer,group,filter,other] <;> grind
      simp [answer,yes]
    exact ⟨fun eq => ⟨trivial,fun k => (congrFun (show a = answer v x from eq) k).trans (fixed k)⟩,
      fun fit => funext fun k => (fit.2 k).trans (fixed k).symm⟩
  realizes _ _ _ := trivial
  represent g x _ u := ⟨fun k => rule.answer g x k u,fun _ => rfl⟩
  separate _ _ all := funext all
  manifest _ _ _ := trivial

def circuit : Circuit d account panel where
  K := Bool
  Act := Act
  N := Nat
  q := scope
  t := history
  m := rule
  out := send
  p := powers
  ground := ground
  op := op
  reg := reg
  need := need
  members := group
  nature := name
  world := quiet
  view := display
  dates := HelpfulImageTests.dated 1
  law := laws
  wire _ := true
  source _ := 4
  partner _ := 14
  via _ _ := ⟨⟨(partner (z:=14) (.inr rfl)).2.2,.edge (partner (z:=11) (.inl rfl)).2.2⟩,
    fun _ => rfl⟩
  reads := by
    rintro _ (rfl : _ = 6) w a here act
    change a = answer w 11 at act
    subst a
    have pat := here.2.2
    change pattern w.2 at pat
    simp [rule,answer,group,account,HelpfulImageTests.acts,live,edge,ideas,pat]

theorem good (n) : circuit.Trial n where
  power := power n
  event := ⟨4,four n⟩
  within := by
    intro v same _
    rcases alternativesAt n v ((display.same _ _ _).mp same) with eq|⟨_,rfl⟩
    · subst v
      refine ⟨.inl rfl,rfl,?_⟩
      by_cases h : n = 0 <;> simp [d,h,pattern]
    exact ⟨.inl rfl,rfl,.inr (.inr rfl)⟩
  readable := by
    rintro _ (rfl : _ = 6) v same
    rcases alternativesAt n v ((display.same _ _ _).mp same) with eq|⟨no,rfl⟩
    · rw [eq]
    change account.exerts (d.date n) 14 16 ↔ account.exerts (true,.fatigue) 14 16
    simp [account,d,no,HelpfulImageTests.acts]
  standBy := by
    rintro _ (rfl : _ = 6)
    refine ⟨_,Rule.freshIdea,.inl rfl,.inr rfl,?_⟩
    rintro _ (rfl|rfl) ne
    · exact ⟨⟨rfl,.inl rfl⟩,by simp [edge,ideas]⟩
    exact (ne rfl).elim
  sole := by
    rintro _ (rfl : _ = 6) ⟨req,law,own,off,use⟩
    change Rule 16 req at law
    cases law with
    | general _ _ _ _ _ bad => exact bad rfl
    | oldIdea =>
      have yes : (d.date n).2 = Scene.encounter := (use 13 (.inr rfl)).1.1
      by_cases h : n = 0 <;> simp [d,h] at yes
    | freshIdea => exact off (.inr rfl)

theorem ways (n) : ActiveLimit.alternatives circuit n 6 := by
  refine ⟨fun v => v = (true,.idle) ∨ v = (true,.fatigue),14,true,?_,
    d.represented ground reg n 4 (four n),?_,(true,.idle),(true,.fatigue),.inl rfl,.inr rfl,
    ?_,?_,?_⟩
  · intro v fixed same
    change code (d.date n) = code v
    have no : n ≠ 0 := by
      intro eq
      have on := same.mp ((at6 n).mpr eq)
      rcases fixed with rfl|rfl <;> simp [frame,live] at on
    rcases fixed with rfl|rfl <;> simp [d,code,no]
  · refine ⟨True,True,?_⟩
    change ¬ (rule.answer 0 11 true (fun z k a => z = 14 ∧ k = true ∧ a = True) = True ↔
      rule.answer 0 11 true (fun _ k a => False ∧ k = true ∧ a = True) = True)
    simp [rule,group,other,filter]
  · simp [frame,live]
  · simp [frame,live]
  have read (w) : OriginOfAction.value history rule 14 true w = answer w 14 true :=
    (OriginOfAction.readIff ground op w 14 true _).mp ⟨_,rfl,rfl⟩
  change OriginOfAction.value history rule 14 true (true,.idle) ≠
    OriginOfAction.value history rule 14 true (true,.fatigue)
  simp [read,answer,group]

theorem liveIff (n e) : body d account panel n e ↔ e = 6 ∧ n = 0 := by
  constructor
  · rintro ⟨(rfl : _ = 6),_,hit⟩
    exact ⟨rfl,(at6 n).mp (occurs hit)⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,(),member need rfl ((at6 _).mpr rfl)⟩

theorem loss : thoughts d account panel 0 1 false 6 := by
  rw [parallelChange ground need (power 0) (power 1)]
  exact ⟨(liveIff 0 6).mpr ⟨rfl,rfl⟩,fun h => (by decide : (1:Nat) ≠ 0) ((liveIff 1 6).mp h).2⟩

theorem less : moreWays (mind d account panel 1) (mind d account panel 0) := by
  refine ⟨1,⟨fun _ => 16,fun _ => loss.1,fun {_ _} _ => Subsingleton.elim _ _⟩,?_⟩
  rintro ⟨_,yes,_⟩
  obtain ⟨e,act,_⟩ := (correspondence ground need (power 1) _).mp (yes 0)
  exact (by decide : (1:Nat) ≠ 0) ((liveIff 1 e).mp act).2

/-- The same circuit gives an active joy in the reverse comparison
and a passive loss. The negative answer itself is known. -/
theorem contrast :
    joint circuit 1 0 6 ∧
    ActiveLimit.refers circuit 0 1 6 .pain ∧
    circuit.calls 0 1 false 6 ∧
    OriginOfAction.passion (d.during 1) history rule 11 true ∧
    ¬ active circuit 1 6 ∧
    (∀ family, refers circuit 1 0 6 family → family = .joy ∨ family = .desire) := by
  have exactReport : active circuit 0 6 := by
    apply exactView
    intro v same
    exact (alternativesAt 0 v same).resolve_right (fun bad => bad.1 rfl)
  obtain ⟨ask,pass,no⟩ := declined circuit (good 0) (good 1) loss (ways 1)
  have gain : joint circuit 1 0 6 := ⟨less,loss,⟨ask.2,ask.1⟩,exactReport⟩
  exact ⟨gain,loss,ask,pass,no,
    fun family felt => III.p59 circuit (good 1) (good 0) family felt (ways 0) exactReport⟩

theorem netDecline :
    ∃ y, panel y ∧ circuit.calls 0 1 false y ∧ ¬ active circuit 1 y :=
  net circuit (good 0) (good 1) less (by rintro _ (rfl : _ = 6); exact ways 1)

theorem permitted :
    refers circuit 1 0 6 .joy ∧ refers circuit 1 0 6 .desire ∧ active circuit 0 6 :=
  both circuit contrast.1

namespace Clear

open StrengthOfDesireTests (at2 at3 more32)

/-- In the original III.37 experiment the same thought 16 is lost.
There is only one state at this view. The negative answer is active
by the same test as a positive one. -/
theorem unsettledPremise :
    moreWays (mind HelpfulImageTests.d HelpfulImageTests.account HelpfulImageTests.panel 3)
      (mind HelpfulImageTests.d HelpfulImageTests.account HelpfulImageTests.panel 2) ∧
    refers StrengthOfDesireTests.circuit 2 3 6 .pain ∧
    StrengthOfDesireTests.circuit.calls 2 3 false 6 ∧
    active StrengthOfDesireTests.circuit 3 6 ∧
    ¬ ActiveLimit.alternatives StrengthOfDesireTests.circuit 3 6 := by
  have act : active StrengthOfDesireTests.circuit 3 6 :=
    exactView _ _ _ (fun _ eq => eq)
  have drop : refers StrengthOfDesireTests.circuit 2 3 6 .pain := by
    unfold refers
    rw [parallelChange HelpfulImageTests.ground HelpfulImageTests.need
      (HelpfulImageTests.power 2) (HelpfulImageTests.power 3) false]
    exact ⟨(at2 6).mpr (.inr rfl),fun yes => (by decide : (6:Nat) ≠ 5) ((at3 6).mp yes)⟩
  have calls := (StrengthOfDesireTests.circuit.callsIff (StrengthOfDesireTests.good 2 (by decide))
    (StrengthOfDesireTests.good 3 (by decide)) (b := false) (a := 6) (.inr rfl)).mpr
    ⟨(at2 6).mpr (.inr rfl),fun yes => (by decide : (6:Nat) ≠ 5) ((at3 6).mp yes)⟩
  refine ⟨more32,drop,calls,act,fun extra => ?_⟩
  have impossible := III.p59 StrengthOfDesireTests.circuit (StrengthOfDesireTests.good 2 (by decide))
    (StrengthOfDesireTests.good 3 (by decide)) .pain drop extra act
  cases impossible <;> contradiction

end Clear
namespace Detail

/-- Change the report alone, keeping world, dates, rules, event
table, enabling conditions and return mechanism fixed. -/
def full : Trials o Nat where
  date := d.date
  event := d.event
  actual := d.actual
  fidelity := d.fidelity

theorem registered (n) : Registration (full.during n) account (event n) where
  dated := (registration n).dated
  active := (registration n).active
  stable := by
    intro x e _ _ z used v same
    have eq : d.date n = v := same
    subst v
    exact used

theorem registeredAll : full.Registered account 1 :=
  ⟨registered,⟨0,4,four 0,II.p12 _ ground (registered 0) 1 rfl 4 (four 0)⟩,
    fun no => (no rfl).elim⟩

def precise : Circuit full account panel :=
  { circuit with
    reg := registeredAll
    view := SupportForImagesTests.display }

theorem ok (n) : precise.Trial n where
  power := ⟨⟨fun _ => registered n,⟨(),4,four n,full.represented ground registeredAll _ _ (four n)⟩,
    fun no => (no rfl).elim⟩,(power n).observed,(power n).remove⟩
  event := ⟨4,four n⟩
  within := by
    intro v same _
    have eq : d.date n = v := (SupportForImagesTests.display.same _ _ _).mp same
    subst v
    exact (good n).within _ rfl rfl
  readable := by
    intro _ _ v same
    have eq : full.date n = v := (SupportForImagesTests.display.same _ _ _).mp same
    rw [eq]
  standBy := (good n).standBy
  sole := (good n).sole

theorem paired :
    moreWays (mind full account panel 1) (mind full account panel 0) ∧
    refers precise 0 1 6 .pain ∧ refers circuit 0 1 6 .pain ∧
    precise.calls 0 1 false 6 ∧ circuit.calls 0 1 false 6 ∧
    OriginOfAction.clear (d.during 1) history rule 11 true ∧
    active precise 1 6 ∧ ¬ active circuit 1 6 ∧ ¬ ActiveLimit.alternatives precise 1 6 := by
  have used := contrast.2.2.1
  have preciseCall : precise.calls 0 1 false 6 :=
    (precise.callsIff (ok 0) (ok 1) (show panel 6 from rfl)).mpr
      ((circuit.callsIff (good 0) (good 1) (show panel 6 from rfl)).mp used)
  have act : active precise 1 6 := exactView _ _ _ (fun _ eq => eq)
  exact ⟨less,loss,loss,preciseCall,used,settled circuit used,act,contrast.2.2.2.2.1,
    fun extra => (declined precise (ok 0) (ok 1) (e := 6) loss extra).2.2 act⟩

end Detail
end Ethica.Proofs.III.ActiveLimitTests
