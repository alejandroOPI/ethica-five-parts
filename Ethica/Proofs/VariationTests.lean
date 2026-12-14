import Ethica.Proofs.AffectKinds
import Ethica.Proofs.Attention

namespace Ethica.Proofs.III.VariationTests

open PartIII Affect

/-- Both images share the old cue. Image one has a second, new feature.
Only object two was registered with the old cue. -/
def memory : Memory Nat Bool where
  now := 1
  history t z := t = 0 ∧ (z = .inl false ∨ z = .inr 2)
  feature x f := f = false ∨ x = 1

theorem familiar : memory.familiar 0 := by
  refine ⟨⟨false,Or.inl rfl⟩, ?_⟩
  rintro f (rfl | impossible)
  · exact ⟨2,0,by decide,by decide,⟨rfl,Or.inl rfl⟩,rfl,Or.inr rfl⟩
  · cases impossible

theorem novel : memory.novel 1 := by
  refine ⟨true,Or.inr rfl,?_⟩
  rintro ⟨_, _, _, eq | eq⟩ <;> cases eq

theorem attention :
    ∃ first second : Nat → Nat, first 0 = 0 ∧ second 0 = 1 ∧
      (∀ n, memory.run memory.attends first n ∧ memory.run memory.attends second n) ∧
      first 1 ≠ first 0 ∧ ∀ t, second t = 1 := by
  obtain ⟨a, start, run⟩ := memory.possible memory.attends 0
  obtain ⟨b, init, stays⟩ := memory.possible memory.attends 1
  have result (n) := featurePriority memory a b (Nat.succ_pos n) (start.symm ▸ familiar)
    (init.symm ▸ novel) (run _) (stays _)
  exact ⟨a,b,start,init,fun n => ⟨run n,stays n⟩, (result 0).1,
    fun t => ((result t).2 _ (Nat.le_succ t)).trans init⟩

theorem dividedAttention :
    memory.novel 1 ∧ memory.turn memory.feature 1 2 ∧
    ∃ path : Nat → Nat, path 0 = 1 ∧ (∀ n, memory.run memory.feature path n) ∧
      path 1 ≠ path 0 := by
  have turn : memory.turn memory.feature 1 2 :=
    (memory.turnIff _ _ _).mpr ⟨by decide, false, 0, Or.inl rfl, by decide,
      ⟨rfl,Or.inl rfl⟩, rfl, Or.inr rfl⟩
  obtain ⟨path, start, run⟩ := memory.possible memory.feature 1
  exact ⟨novel,turn,path,start,run,(memory.leavesIff (run 1) Nat.zero_lt_one).mpr
    ⟨2, by rwa [start]⟩⟩

def states : Repertoire Nat (Nat → Nat) Nat where
  state p t := p t
  together b d := ⟨fun _ => b, fun _ => d, 0, rfl, rfl⟩
  successive b d := ⟨fun t => if t = 0 then b else d, 0, 1, rfl, rfl⟩

def sum : II.Channel Nat Unit Nat := ⟨Nat.add, 0, 1, Nat.zero_ne_one, Nat.add_comm, ()⟩

def effects : Expression sum Unit where
  nature x _ := x
  intensity x _ := x
  combine _ := Nat.add
  law _ _ _ := rfl
  rising _ _ _ _ lt := Nat.add_lt_add_left lt _

def cause : II.Judgment (II.Encounter Nat Unit) Nat Nat where
  signal := II.observe sum
  reality s := s.other
  interpret := id
  supported s := ⟨⟨0, s.body + s.other, (), 1, 1⟩,
    (Nat.zero_add _).symm, rfl⟩

theorem fixedAndVariable (f : Form) :
    Passive cause ∧ Matching effects.nature (effects.feeling f 1) ∧
    Matching effects.nature (effects.appetite f 1) ∧
    ∀ x, variation sum (fun o t => f.realize (effects.intensity o t)) states x := by
  obtain ⟨passive, _, kinds, desires, _⟩ := numericalKinds (D := Bool) effects f 1 cause rfl rfl
  exact ⟨passive,kinds,desires,everyObject effects f states
    ⟨0,1,fun eq => Nat.zero_ne_one (congrFun eq ())⟩⟩

/-- Clipping a response retains some variation but can erase the
contribution of the other body completely at a given setting. -/
def clipped (n : Nat) := positive (min n 1)

theorem saturation :
    (∃ x, variation sum clipped states x) ∧ ¬ variation sum clipped states 1 ∧
    ¬ Matching (fun n : Nat => n) (fun x => clipped (sum.mix 1 x)) := by
  have varied : contrast sum clipped :=
    ⟨0,0,1,0,fun eq => Nat.zero_ne_one (congrArg Affect.joy eq)⟩
  refine ⟨(variedDispositions sum clipped states varied).1, ?_, fun same => Nat.zero_ne_one ((same 0 1).mp rfl)⟩
  intro varies
  obtain ⟨b,d,diff⟩ := (variationIff _ _ _ _).mp varies
  apply diff
  change positive (min (b+1) 1) = positive (min (d+1) 1)
  congr 1
  omega

/-- Counting all joy and pain as desire can collapse two different
forms. The species theorem therefore holds one form fixed. -/
theorem crossedForms :
    Form.joy.realize 1 ≠ Form.pain.realize 1 ∧
    (Form.joy.realize 1).desire = (Form.pain.realize 1).desire := by
  exact ⟨fun h => Nat.zero_ne_one (congrArg Affect.joy h.symm),rfl⟩

/-- Two tokens of a single kind are represented by a strength and
a label. Crediting one but not the other separates their love reports. -/
def credited (x : Nat × Bool) : Encounter Unit Unit where
  seen _ _ := True
  feature _ _ := False
  felt _ a := a = positive (x.1+1)
  credits _ _ _ := x.2 = true

theorem creditSplits :
    let core := fun x : Nat × Bool => positive (x.1+1)
    Matching Prod.fst core ∧
    ¬ Matching Prod.fst (fun x => (core x,(credited x).love 0 ())) := by
  intro core
  have same : Matching Prod.fst core := by
    intro x y
    exact ⟨fun eq => Nat.succ.inj (congrArg Affect.joy eq),
      fun eq => congrArg (fun n => positive (n+1)) eq⟩
  refine ⟨same, fun both => ?_⟩
  have sameLove := (enrichIff same (fun x => (credited x).love 0 ())).mp both (0,true) (0,false) rfl
  have yes : (credited (0,true)).love 0 () :=
    ⟨positive 1, Or.inl ⟨trivial,rfl⟩,rfl,Nat.zero_lt_one⟩
  obtain ⟨_, _, no, _⟩ := Eq.mp sameLove yes
  exact Bool.false_ne_true no

end Ethica.Proofs.III.VariationTests
