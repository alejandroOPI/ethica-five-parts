import Ethica.Proofs.UniversalKnowledge
import Ethica.Proofs.WiderCapacity
import Ethica.Proofs.SupportForImages

namespace Ethica.Proofs.IV

open I II III III.PowerVariation II.BodilyDispositions WiderCapacity RationalSources

variable {X A W O : Type} {f : Frame X A W} {i : Ideas f} {o : Observer i O}
  {d d' : Trials o Unit} {r : CausalAccount f} {panel : X → Prop} {e x : X}

namespace DirectValue

/-- Use the threshold equivalence behind III.11. The cause of
the change need not yet have been identified. -/
theorem restored (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (joy : moreWays (thinking d r panel) (thinking d' r panel)) :
    moreWays (bodily d r panel) (bodily d' r panel) := by
  obtain ⟨n,on,off⟩ := joy
  exact ⟨n,(thresholds h need after _).mpr on,mt (thresholds h need before _).mp off⟩

theorem actual (test : TrialsOfPower d r panel) (hit : repertoire d.event o.subject e) :
    f.holds (d.date ()) e := by
  obtain ⟨s,ev⟩ := hit
  obtain ⟨req,law,_,yes⟩ := (test.reg.laws s).active _ _ o.includes ev
  exact r.sufficient _ _ law _ yes

theorem different (need : requiresBody r o.subject panel)
    (after : TrialsOfPower d' r panel)
    (extra : new (bodily d r panel) (bodily d' r panel) e) :
    repertoire d'.event o.subject e ∧ f.holds (d'.date ()) e ∧ ¬ f.holds (d.date ()) e := by
  have hit := after.observed _ extra.1
  exact ⟨hit,actual after hit,fun yes => extra.2 ⟨extra.1.1,(),member need extra.1.1 yes⟩⟩

/-- With one date per condition all previous bodily events were
exercised together. If retained, they still give identical
answers on those two dates. The changed exercise itself gives
the separating question required in IV.38. -/
theorem gain (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (joy : moreWays (thinking d r panel) (thinking d' r panel))
    (keep : ∀ e, repertoire d.event o.subject e → repertoire d'.event o.subject e) :
    increase d d' o.subject (fun y w => f.holds w y) ∧
    ¬ increase d' d o.subject (fun y w => f.holds w y) := by
  obtain ⟨e,extra⟩ := SupportForImages.witness (restored h need before after joy)
  obtain ⟨hit,on,off⟩ := different need after extra
  have more := WiderCapacity.physical d d' h before.reg after.reg keep (d.date ()) (d'.date ())
    (fun z old => iff_of_true (actual before old) (actual after (keep z old)))
    hit (fun eq => off (eq.mpr on))
  obtain ⟨q,yes,no⟩ := more.2
  exact ⟨more,fun rev => no (rev.1 q yes)⟩

/-- Restrict the questions admitted as evidence, leaving
the observer and the history of the trial unchanged. The
restricted list can be empty. Registration is required only
of the actual trials, before this selection. -/
def select (d : Trials o Unit) (check : X → Prop) : Trials o Unit :=
  { d with event := fun t b e => d.event t b e ∧ check e }

def common (d d' : Trials o Unit) := select d' (repertoire d.event o.subject)
def enlarged (d d' : Trials o Unit) (panel : X → Prop) :=
  select d' (fun e => repertoire d.event o.subject e ∨ panel e)

/-- The direct comparison keeps all common bodily perceptions
and tests what the newly assisted exercises add on their own.
Other gains and losses are accounted for separately. -/
def improves (d d' : Trials o Unit) (panel : X → Prop) :=
  increase (common d d') (enlarged d d' panel) o.subject (fun y w => f.holds w y)

def worsens (d d' : Trials o Unit) (panel : X → Prop) :=
  increase (enlarged d d' panel) (common d d') o.subject (fun y w => f.holds w y)

theorem noHarm (d d' : Trials o Unit) (panel : X → Prop) :
    ¬ worsens d d' panel := by
  rintro ⟨_,q,yes,no⟩
  exact no (retained (common d d') (enlarged d d' panel) o.subject _ (fun _ ⟨s,z,⟨hit,old⟩,seen,eq⟩ =>
    ⟨s,z,⟨hit,.inl old⟩,seen,eq⟩) q yes)

/-- A changed exercise supplies a separating question about
actuality. Conversely every gain on this comparison needs a
bodily event that could not previously be exercised. -/
theorem casesIff {S : Type} (world : S → W) (u v : S)
    (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (first : world u = d.date ()) (last : world v = d'.date ()) :
    increase (common d d') (enlarged d d' panel) o.subject (fun y s => f.holds (world s) y) ↔
      ∃ e, new (bodily d r panel) (bodily d' r panel) e := by
  constructor
  · rintro ⟨_,q,yes,no⟩
    apply Classical.byContradiction
    intro none
    apply no
    refine retained _ _ _ _ ?_ q yes
    rintro _ ⟨s,z,⟨hit,key⟩,seen,eq⟩
    refine ⟨s,z,⟨hit,?_⟩,seen,eq⟩
    rcases key with old|test
    · exact old
    apply before.observed
    exact Classical.byContradiction fun absent =>
      none ⟨z,⟨test,(),member need test (actual after ⟨s,hit⟩)⟩,absent⟩
  rintro ⟨e,extra⟩
  obtain ⟨⟨s,hit⟩,on,off⟩ := different need after extra
  have dates := (after.reg.laws s).dated o.subject e o.includes hit
  apply strict (common d d') (enlarged d d' panel) o.subject _ _ u v _
    (e := i.idea e) ⟨s,e,⟨hit,.inr extra.1.1⟩,d'.represented h after.reg s e hit,rfl⟩
  · rw [first,last]
    exact fun eq => off ((dates _).mp (eq.mpr ((dates _).mpr on)))
  · exact fun _ ⟨t,z,⟨ev,old⟩,seen,eq⟩ => ⟨t,z,⟨ev,.inl old⟩,seen,eq⟩
  rintro _ ⟨t,z,⟨ev,old⟩,_,rfl⟩
  have agree := (after.reg.laws t).dated o.subject z o.includes ev
  rw [first,last]
  exact propext (iff_of_true ((agree _).mpr (actual before old))
    ((agree _).mpr (actual after ⟨t,ev⟩)))

theorem directIff (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel) :
    improves d d' panel ↔ ∃ e, new (bodily d r panel) (bodily d' r panel) e :=
  casesIff id (d.date ()) (d'.date ()) h need before after rfl rfl

/-- Assistance may be localized even without an increase
across the whole panel. In the controlled case III.11 supplies
the contribution of the very same source to the thought. -/
theorem assisted (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (same : control d d' r panel x) (extra : new (bodily d r panel) (bodily d' r panel) e) :
    improves d d' panel ∧ new (thinking d r panel) (thinking d' r panel) (i.idea e) ∧
    PowerVariation.decisive r (d'.date ()) (d.date ()) x e ∧
    PowerVariation.decisive r (d'.date ()) (d.date ()) (i.idea x) (i.idea e) := by
  obtain ⟨thought,_,_,_,_,left,right⟩ := helped h need before after same extra
  exact ⟨(directIff h need before after).mpr ⟨e,extra⟩,thought,left,right⟩

/-- The whole repertoire may lose an event without losing the
distinctions that event made. Compare answers to all the probes
on two histories rather than requiring literal retention. -/
def agree {S T : Type} (trial : Trials o Unit) (test : X → S → T) (u v : S) :=
  ∀ y, trial.bodily o.subject y → test y u = test y v

theorem transferable {S T : Type} (test : X → S → T) (sample : S) :
    (∀ {B : Type} (q : S → B), From (stock d o.subject test) q →
      From (stock d' o.subject test) q) ↔
      ∀ u v, agree d' test u v → agree d test u v := by
  constructor
  · intro all u v same y on
    obtain ⟨decode,law⟩ := factor.mp (all _ (.read ⟨y,on⟩))
    exact (law u).symm.trans ((congrArg decode
      (funext fun j => same j.val j.property)).trans (law v))
  intro keep B q known
  obtain ⟨decoder,rule⟩ := factor.mp known
  rw [factor,II.UniversalKnowledge.naming _ _ sample]
  intro u v same
  have old := keep u v (fun y on => congrFun same ⟨y,on⟩)
  exact (rule u).symm.trans ((congrArg decoder
    (funext fun j => old j.val j.property)).trans (rule v))

theorem wholeIff {S T : Type} (test : X → S → T) (sample : S) :
    increase d d' o.subject test ↔
    (∀ u v, agree d' test u v → agree d test u v) ∧
      ∃ u v, agree d test u v ∧ ¬ agree d' test u v := by
  constructor
  · rintro ⟨all,q,yes,no⟩
    refine ⟨(transferable test sample).mp all,Classical.byContradiction fun none => ?_⟩
    exact no ((transferable test sample).mpr (fun u v old =>
      Classical.byContradiction fun bad => none ⟨u,v,old,bad⟩) q yes)
  rintro ⟨keep,u,v,same,diff⟩
  refine ⟨(transferable test sample).mpr keep,Classical.byContradiction fun no => diff ?_⟩
  intro y on
  have old : From (stock d o.subject test) (test y) :=
    Classical.byContradiction fun bad => no ⟨test y,From.read (stock := stock d' o.subject test) ⟨y,on⟩,bad⟩
  obtain ⟨decoder,rule⟩ := factor.mp old
  exact (rule u).symm.trans ((congrArg decoder
    (funext fun j => same j.val j.property)).trans (rule v))

end DirectValue
open DirectValue

/-- IV.41. Apply the very same comparison to joy or to the
loss of power in sadness, exchanging the two conditions. A
judgment about the whole needs control of collateral losses. -/
theorem p41 (h : Ground f) (need : requiresBody r o.subject panel)
    (before : TrialsOfPower d r panel) (after : TrialsOfPower d' r panel)
    (joy : moreWays (thinking d r panel) (thinking d' r panel)) :
    moreWays (bodily d r panel) (bodily d' r panel) ∧
    DirectValue.improves d d' panel ∧ ¬ DirectValue.worsens d d' panel ∧
    ((∀ e, repertoire d.event o.subject e → repertoire d'.event o.subject e) →
      increase d d' o.subject (fun y w => f.holds w y) ∧
      ¬ increase d' d o.subject (fun y w => f.holds w y)) := by
  have growth := restored h need before after joy
  exact ⟨growth,(directIff h need before after).mpr (SupportForImages.witness growth),
    noHarm _ _ _,gain h need before after joy⟩

end Ethica.Proofs.IV
