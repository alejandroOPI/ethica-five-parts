import Ethica.Proofs.UnderstandingTests

namespace Ethica.Proofs.V.InsightTests

open I I.Witness III.StrivingTests III.EndeavourTests IV.ReasonTests PartIII Affect

theorem distinctActual : separatesActual play :=
  fun _ y same => identified y _ same

/-- Even modes express every attribute. Odd modes keep the distinctive
witness for each attribute in this model. -/
def broad : Production frame where
  express x a := x % 2 = 0 ∨ x = 2*a+1
  articulate x _ _ _ := ⟨x / 2,by omega⟩
  efficacy _ _ _ sub _ _ := Or.inl (only sub)

theorem privateEffects : Distinctive broad.express := by
  intro a
  refine ⟨2*a+1,Or.inr rfl,?_⟩
  intro b test
  change (2*a+1) % 2 = 0 ∨ 2*a+1 = 2*b+1 at test
  omega

theorem embodied : III.Embodiment living order broad where
  ground := ground
  real _ _ _ := trivial
  effective := laws.effective
  manifests _ _ y _ _ effect := ⟨y,effect⟩
  lift := laws.lift
  response := laws.response

def subject (_ : Unit) (s : TestCase) := if s.1 then 2 else 4

def aspects : Aspects broad subject where
  aspect _ := 1
  mode _ s sub := by
    have eq := only sub
    unfold subject at eq
    split at eq <;> contradiction
  expressed _ s := Or.inl (by unfold subject; split <;> decide)

abbrev old := IV.ReasonTests.silent
abbrev seen := expression play subject 0

theorem settled : particular play subject left () := by
  intro s t same
  change s.1 = t.1 at same
  change (if s.1 then 2 else 4) = (if t.1 then 2 else 4)
  rw [same]

theorem missing : ¬ particular play subject old () :=
  fun prior => (by decide : (4 : Nat) ≠ 2) (prior (false,false) (true,false) rfl)

theorem richer : IV.extendsPower (particular play subject old) (particular play subject left) :=
  ⟨fun _ _ => settled,(),settled,missing⟩

/-- Learning a determinate manifestation need not add even one
attribute to the set known to belong to its source. -/
theorem fixedAttributes :
    IV.extendsPower (IV.manifestation play 0 subject old)
      (IV.manifestation play 0 subject left) ∧
    PartII.Determines old (fun _ => frame.has 0) ∧
    PartII.Determines old (fun s => aspects.aspect () = 1 ∧ broad.express (subject () s) 1) ∧
    ¬ particular play subject old () :=
  ⟨(p24 play subject (distinctActual.onTopics play subject) divine old left).mp richer,
    fun _ _ _ => rfl,fun s t _ => propext
      ⟨fun _ => ⟨rfl,aspects.expressed () t⟩, fun _ => ⟨rfl,aspects.expressed () s⟩⟩,missing⟩

theorem bounded :
    supreme play subject seen ∧ insight play subject presentation aspects 0 seen () ∧
    ¬ PartII.Determines seen right := by
  have result := p25 play subject embodied (distinctActual.onTopics play _) presentation aspects ReferenceTests.basic
  exact ⟨result.2.2.1,result.2.1 (),
    fun all => Bool.false_ne_true (all (true,false) (true,true) rfl)⟩

theorem intensities :
    interest (positive 2) 0 < interest (positive 2) 1 ∧
    IV.cooperativeDrive good 0 < IV.cooperativeDrive good 1 ∧
    interest (positive 0) 0 = interest (positive 0) 1 := by
  have more := fixedAttributes.1
  have before : III.Capacity (IV.manifestation play 0 subject old) 0 :=
    III.CapacityTests.empty fun _ => more.2.choose_spec.2
  have after : III.Capacity (IV.manifestation play 0 subject left) 1 :=
    III.CapacityTests.single () more.2.choose_spec.1 (fun _ _ => rfl)
  have origin := bounded.2.1
  have clear : insight play subject presentation aspects 0 left () :=
    ⟨origin.1,origin.2.1,origin.2.2.1,more.2.choose_spec.1,settled⟩
  exact ⟨p26 play subject embodied (distinctActual.onTopics play _) presentation aspects ReferenceTests.basic
    old left (positive 2) (by decide : 0 < 2)
    (III.CapacityTests.empty fun _ h => missing h.2.2.2.2)
    (III.CapacityTests.single () clear (fun _ _ => rfl)) richer,
    (IV.educationalExchange lesson complementary).2 play 0 ReferenceTests.basic subject old 0 1 before after more,rfl⟩

theorem joy :
    contentment old seen (true,false) ∧
    III.learned old seen (true,false) (creditedInsight play subject 0 () (true,false)) ∧
    III.judged seen (true,false) (creditedInsight play subject 0 () (true,false)) ∧
    ¬ contentment seen seen (true,false) := by
  have result := p32 play subject embodied (distinctActual.onTopics play _) presentation aspects ReferenceTests.basic
    old (true,false) (fun _ _ _ => rfl) () ⟨(false,false),rfl,(by decide : 2 ≠ 4)⟩
  refine ⟨result.1,result.2.1,result.2.2,fun repeated => ?_⟩
  obtain ⟨_,known,lost⟩ := repeated.1.1.2
  exact lost known

end Ethica.Proofs.V.InsightTests
