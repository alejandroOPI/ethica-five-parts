import Ethica.Proofs.Reflection
import Ethica.Proofs.Strength

namespace Ethica.Proofs.III.Impediment

open PartIII
variable {E X S A W H Rule Move N T O C : Type} {world : World X}
  {f : I.Frame X A W} {p : I.Production f} {o : I.Order f H Rule}
  {l : Life world S Move}

private theorem enumeration {items : E → Prop} {n : Nat} (c : Capacity items n) :
    ∃ xs : List E, xs.Nodup ∧ xs.length = n ∧ ∀ z, z ∈ xs ↔ items z := by
  obtain ⟨g,inj,all⟩ := (listCapacity _ _).mpr c
  exact ⟨(List.finRange n).map g,List.Pairwise.map _ (fun _ _ ne eq => ne (inj eq))
    (List.nodup_finRange n),by simp,fun z => by simp [all]⟩

private theorem split {items : E → Prop} {n : Nat} (c : Capacity items n)
    (other : E → Prop) :
    ∃ r s, Capacity (fun z => items z ∧ other z) r ∧
      Capacity (fun z => items z ∧ ¬ other z) s ∧ r+s = n := by
  classical
  obtain ⟨xs,nd,len,all⟩ := enumeration c
  have sub (q : E → Prop) : Capacity (fun z => items z ∧ q z)
      (xs.filter (fun z => decide (q z))).length := by
    obtain ⟨k,h⟩ := finiteCapacity (items := fun z => items z ∧ q z)
      xs (fun z p => (all z).mpr p.1)
    obtain ⟨ys,ny,ly,ay⟩ := enumeration h
    have eq (z) : z ∈ xs.filter (fun z => decide (q z)) ↔ z ∈ ys := by simp [all,ay]
    have same := Nat.le_antisymm
      (List.Nodup.length_le_of_subset (List.Pairwise.filter _ nd) (fun _ => (eq _).mp))
      (ny.length_le_of_subset (fun _ => (eq _).mpr))
    rwa [same,ly]
  refine ⟨_,_,sub other,sub (fun z => ¬ other z),?_⟩
  simpa [len] using (List.filter_append_perm (fun z => decide (other z)) xs).length_eq

variable (a : Measures C) (start finish : C)

def actions (t : C) := (a.observer t).event (a.observer t).body

def lost (z : a.Entity) := actions a start z ∧ ¬ actions a finish z

/-- Common movements cancel. Count actual departures and arrivals
on the bodily side, allowing different calibrations of mental power. -/
theorem balance :
    ∃ gone new, Capacity (lost a start finish) gone ∧ Capacity (lost a finish start) new ∧
      a.events start + new = a.events finish + gone ∧
      (a.mind finish < a.mind start ↔ new < gone) ∧
      (a.mind finish = a.mind start ↔ new = gone) ∧
      (a.mind start < a.mind finish ↔ gone < new) := by
  obtain ⟨k,gone,first,before,left⟩ := split (a.countBody start) (actions a finish)
  obtain ⟨m,new,last,after,right⟩ := split (a.countBody finish) (actions a start)
  change Capacity (fun z => actions a start z ∧ actions a finish z) k at first
  change Capacity (fun z => actions a finish z ∧ actions a start z) m at last
  have same := first
  rw [show (fun z => actions a start z ∧ actions a finish z) =
    (fun z => actions a finish z ∧ actions a start z) from funext fun _ => propext and_comm] at same
  have eq := Nat.le_antisymm (last.2 _ same.1) (same.2 _ last.1)
  obtain ⟨up,down,tie⟩ := parallelScales a start finish
  rw [Measures.body,Measures.body,scaleComparison a.bodyScale] at up down
  exact ⟨gone,new,before,after,by omega,by omega,by omega,by omega⟩

open AffirmPower

variable (needs : Move → a.Entity → Prop)

def enabled (t : C) (v : Move) := ∃ z, needs v z ∧ actions a t z

variable (d : Dynamics l o N) (x : X)

/-- III.55, reading the contemplated weakness as a real restraint.
The report must rule out the entire goal, including its
alternatives. Only acts mentioned in the image need earlier support.
An unrelated acquisition may still offset the loss. -/
theorem restraint (b : Embodiment l o p) {v u : Image Move}
    (effort : Motivated d x v) (implies : v.entails u)
    (ready : ∀ v, mentions v u → repertoire d (d.essence x) v → enabled a needs start v)
    (failure : ¬ u.holds (enabled a needs finish)) :
    (∃ v c z, mentions v u ∧ Exertion d x c v ∧ needs v z ∧ lost a start finish z) ∧
    (∃ gone new, Capacity (lost a start finish) gone ∧ Capacity (lost a finish start) new ∧
      0 < gone ∧ (a.mind finish < a.mind start ↔ new < gone)) ∧
    ((∀ z, actions a finish z → actions a start z) → a.mind finish < a.mind start) := by
  obtain ⟨c,v,exert,used,blocked⟩ := obstruction d b x effort implies _ failure
  have actual := (contribution d b x c v).mp exert
  obtain ⟨z,required,was⟩ := ready v used ⟨c,actual⟩
  have missing : ¬ actions a finish z := fun here => blocked ⟨z,required,here⟩
  obtain ⟨gone,new,old,now,_,test,_⟩ := balance a start finish
  have positive := old.2 1 ⟨fun _ => z,fun _ => ⟨was,missing⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨v,c,z,used,exert,required,was,missing⟩,
    ⟨gone,new,old,now,positive,test⟩,fun only => test.mpr ?_⟩
  by_cases yes : 0 < new
  · obtain ⟨g,hit,_⟩ := now.1
    have h := hit ⟨0,yes⟩
    exact (h.2 (only _ h.1)).elim
  · omega

/-- Knowing that the plan is obstructed can be weaker than knowing
that power has fallen. At every compatible condition, compare departures
with arrivals. No new movement is a sufficient restriction. -/
theorem recognized (b : Embodiment l o p) {v u : Image Move}
    (effort : Motivated d x v) (implies : v.entails u)
    (ready : ∀ v, mentions v u → repertoire d (d.essence x) v → enabled a needs start v)
    (signal : C → O)
    (report : knows signal finish (fun t => ¬ u.holds (enabled a needs t))) :
    (knows signal finish (fun t => a.mind t < a.mind start) ↔
      ∀ t, signal finish = signal t → ∃ gone new,
        Capacity (lost a start t) gone ∧ Capacity (lost a t start) new ∧ new < gone) ∧
    (knows signal finish (fun t => ∀ z, actions a t z → actions a start z) →
      knows signal finish (fun t => a.mind t < a.mind start)) := by
  have atState (t) (same : signal finish = signal t) :=
    restraint a start t needs d x b effort implies ready (report t same)
  refine ⟨⟨?_,?_⟩,fun only t same => (atState t same).2.2 (only t same)⟩
  · intro know t same
    obtain ⟨gone,new,old,now,_,test⟩ := (atState t same).2.1
    exact ⟨gone,new,old,now,test.mp (know t same)⟩
  · intro all t same
    obtain ⟨gone,new,old,now,lt⟩ := all t same
    obtain ⟨m,n,past,current,_,test,_⟩ := balance a start t
    exact test.mpr (Nat.lt_of_le_of_lt (now.2 n current.1)
      (Nat.lt_of_lt_of_le lt (past.2 gone old.1)))

end Ethica.Proofs.III.Impediment
