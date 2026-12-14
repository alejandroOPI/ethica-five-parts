import Ethica.Proofs.ImitationTests
import Ethica.Proofs.ConflictTests

namespace Ethica.Proofs.III.ImitationTests

open PartIII Affect EndeavourTests

/-- The same positive response can accompany mistaken credit. -/
theorem misplaced :
    let d := sample true
    seeks d.observed ∧ seeks d.response ∧
    seeks (attributed (1 : Nat) 1 d.response) ∧
    ¬ seeks (attributed (2 : Nat) 1 d.response) := by
  intro d
  have glad : seeks d.observed := by rw [sampleObserved]; exact Nat.zero_lt_one
  exact ⟨glad,(imitationDisplay d.toDisplay d.alike d.accurate d.openMarks).1.mpr glad,
    (rehearsedCredit d 1 1).1.mpr ⟨rfl,glad⟩,
    fun yes => (by decide : (2 : Nat) ≠ 1) ((rehearsedCredit d 1 2).1.mp yes).1⟩

/-- Receiving love or hatred, represented as the other person's
joy or sadness directed at me. -/
theorem aimed (love : Bool) :
    (withCauses (sample love).observed (· = (0 : Nat))).attachment 0 love () := by
  apply (withCausesIff _ _ _ _).mpr
  rw [sampleObserved]
  cases love <;> exact ⟨Nat.zero_lt_one,rfl⟩

/-- A third party is credited for the response. Both signs can be
imitated without directing the imitated affect at its sender. -/
theorem thirdParty (love : Bool) :
    let r := account (0 : Nat) 2
    let d := sample love
    let reply := withCauses d.response r.names
    r.unearned ∧ r.traced 0 ∧ ¬ r.between 0 1 ∧
    (withCauses d.observed (· = (0 : Nat))).attachment 0 love () ∧
    ¬ reply.cause 0 () ∧ reply.attachment 2 love () ∧ ¬ reply.attachment 1 love () := by
  intro r d reply
  have traced : r.traced 0 := link (by decide : (0 : Nat) ≠ 2)
  have no := (r.excludesSelf 0 (noDeed _ _)).mpr traced
  have assigned := (reciprocal d 0 1 love _ (aimed love) r.names r.named no).2.1
  have third : r.names 2 := ⟨false,rfl,rfl⟩
  refine ⟨noDeed _ _,traced,fun two => ?_,aimed love,?_,(assigned 2).mpr third,?_⟩
  · exact (by decide : ¬ ((2 : Nat) = 0 ∨ 2 = 1)) (r.candidates 0 1 two 2 third)
  · rintro ⟨_,yes,rfl⟩
    exact no yes
  · intro yes
    obtain ⟨w,ok,eq⟩ := (assigned 1).mp yes
    change w = false at ok
    subst w
    exact (by decide : (2 : Nat) ≠ 1) eq

/-- Unique attribution is sufficient but stronger than necessary.
Now the sender and the third party both receive credit. -/
theorem together (love : Bool) :
    let names := fun x : Nat => x = 1 ∨ x = 2
    let reply := withCauses (sample love).response names
    ¬ names 0 ∧ ¬ soleSource names 1 ∧
      reply.attachment 1 love () ∧ reply.attachment 2 love () := by
  intro names reply
  have no : ¬ names 0 := by decide
  have assigned := (reciprocal (sample love) 0 1 love _ (aimed love) names
    ⟨1,Or.inl rfl⟩ no).2.1
  exact ⟨no,fun unique => (by decide : (2 : Nat) ≠ 1) (unique.2 _ (Or.inr rfl)),
    (assigned 1).mpr (Or.inl rfl),(assigned 2).mpr (Or.inr rfl)⟩

/-- Neither an innocent self-image nor a two-person explanation
alone prevents the subject from crediting their own sensitivity. -/
theorem ownReaction (love : Bool) :
    let r := account (0 : Nat) 0
    r.unearned ∧ r.between 0 1 ∧ r.names 0 ∧ ¬ r.traced 0 ∧
    (withCauses (sample love).observed (· = (0 : Nat))).attachment 0 love () ∧
    ¬ (withCauses (sample love).response r.names).attachment 1 love () := by
  intro r
  have me : r.names 0 := ⟨false,rfl,rfl⟩
  refine ⟨noDeed _ _,?_,me,fun bridge => (r.excludesSelf 0 (noDeed _ _)).mpr bridge me,
    aimed love,fun returned => ?_⟩
  · rintro _ rfl
    exact Or.inl rfl
  · obtain ⟨w,ok,eq⟩ := ((withCausesIff _ _ _ _).mp returned).2
    change w = false at ok
    subst w
    exact Nat.zero_ne_one eq

/-- Both applications are inhabited with the very same response
rule and attribution of the response to the sender. -/
theorem pair :
    let r := account (0 : Nat) 1
    (withCauses (sample true).response r.names).love 1 () ∧
    (withCauses (sample false).response r.names).hate 1 () :=
  ⟨(accountLove (sample true) 0 1 _ (aimed true) _ (noDeed _ _) (link Nat.zero_ne_one) (between _ _)).1,
   (accountHatred (sample false) 0 1 _ (aimed false) _ (noDeed _ _) (link Nat.zero_ne_one) (between _ _)).1⟩

/-- The viewer sees the same loss in both cases and positively
values it as an enemy's misfortune. Inhibition changes only the
additional imitative response. -/
abbrev adverse : Outlook Choice := ⟨bad,[1]⟩

theorem dislike : adverse.prior false :=
  (bad.attitudeIff _ (by change (3 : Nat) ≠ 1; decide)).2.mpr loss

theorem singleDrop (b : Bool) :
    let d := exhibit false false b
    adverse.distinguishes d.depicted d.shown := by
  intro d
  have yes : d.shown () := shown _ _ _ ()
  change (Outlook.distinguishes adverse (body false) d.shown)
  simp only [Outlook.distinguishes,Disposition.number,body,yes,ite_true,ite_false]
  change (1 < 0 → _) ∧ (0 < 1 → crosses [1] 0 1)
  exact ⟨fun h => (Nat.not_lt_zero _ h).elim,fun _ => ⟨1,by simp,Nat.zero_lt_one,Nat.le_refl _⟩⟩

theorem enemy :
    let active := exhibit false false false
    let shut := exhibit false false true
    let joy := adverse.reaction active.depicted active.shown
    active.observed = shut.observed ∧ avoids shut.observed ∧
    II.Appears shut.viewer shut.record shut.excluded shut.time shut.other ∧
    shut.own.similar shut.depicted ∧ 0 < joy.joy ∧
    mixed (joy.add active.response) ∧
    0 < (joy.add shut.response).joy ∧ ¬ mixed (joy.add shut.response) := by
  intro active shut joy
  have hurt : avoids active.observed := by rw [original]; exact Nat.zero_lt_one
  have enabled := mixedDisplay adverse dislike (Or.inl rfl) active (matchesBody false) (specific _ _ _)
    (singleDrop false) hurt
  have disabled := mixedDisplay adverse dislike (Or.inl rfl) shut (matchesBody false) (specific _ _ _)
    (singleDrop true) hurt
  exact ⟨rfl,hurt,shut.presentation.1,matchesBody _,enabled.1,
    enabled.2.2.2.1 (fun c _ => openView _ _ c),disabled.2.1,
    disabled.2.2.2.2 (fun _ _ => rfl)⟩

end Ethica.Proofs.III.ImitationTests
