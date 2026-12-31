module

public import SigmaModel.Proofs.Cluster.Grid.Marginal
public import SigmaModel.Proofs.Cluster.Local.BadRatio
public import SigmaModel.Proofs.Cluster.Local.RestoreWeight

/-!
# ScreenBadLocal
The finite witness event is measurable on the box and is independent of the exterior.
The restored assignments at L6153 give a term of the union at L6157.
-/

public section

open MeasureTheory

namespace SigmaModel

open ScreenLocal

variable {n a b t w S : ℕ} [NeZero a] [NeZero b] [NeZero t] [NeZero w]

private theorem measurable_log_at {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {d : A × B → ℝ} (hd : Measurable d) (x : A) :
    Measurable (fun y : B => Real.log (d (x, y))) :=
  Real.measurable_log.comp (hd.comp (measurable_const.prodMk measurable_id))

omit [NeZero a] [NeZero b] [NeZero t] [NeZero w] in
private theorem measurable_localRatio (hn : 3 ≤ n) (β : ℝ) (o : Site t w)
    (X : Finset (Site t w)) (η : Config (Site t w) n) (old new : ScreenLabels (Site a b)) :
    Measurable (fun q => screenLocalRatio hn β o S X η q old new) := by
  let G := screenGrid o S X
  have hG : G ⊆ X := Finset.filter_subset _ _
  have hD := (ScreenGridMarginal.proof n t w hn β X G hG).1
  have hrestrict : Measurable (G.restrict : Config (Site t w) n → Config G n) :=
    (G.continuous_restrict (A := fun _ => Sph n)).measurable
  let f (σ : Config G n) : ℝ := Real.log (screenGridDensity β X G η σ)
  have hf : Measurable f := measurable_log_at hD η
  have hchanged : Measurable (screenChanged hn o S G old new) := measurable_changed hn o G old new
  have h₁ : Measurable (fun q : Config (Site t w) n =>
      f (G.restrict (screenChanged hn o S G old new q))) := hf.comp (hrestrict.comp hchanged)
  have h₂ : Measurable (fun q : Config (Site t w) n => f (G.restrict q)) := hf.comp hrestrict
  unfold screenLocalRatio
  dsimp only
  change Measurable (fun q : Config (Site t w) n =>
    f (G.restrict (screenChanged hn o S G old new q)) - f (G.restrict q))
  exact h₁.sub h₂

omit [NeZero t] [NeZero w] in
private theorem measurableSet_badWitness (hn : 3 ≤ n) (β ε : ℝ) (o : Site t w)
    (v : Site a b) (η : Config (Site t w) n) :
    MeasurableSet {q | screenBadWitness hn β ε o S η q v} := by
  simp only [screenBadWitness, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun old => MeasurableSet.iUnion fun new => ?_
  by_cases h : screenAgreesOff (screenUnitBall v) old new
  · simp only [h, true_and]
    exact measurableSet_lt measurable_const
      ((measurable_localRatio hn β o (screenBox S (screenVertex o S v)) η old new).norm)
  · simp [h]

omit [NeZero a] [NeZero b] [NeZero t] [NeZero w] in
private theorem localRatio_congr_on (hn : 3 ≤ n) (β : ℝ) (o : Site t w)
    (X : Finset (Site t w)) (η q r : Config (Site t w) n) (h : Set.EqOn q r X)
    (old new : ScreenLabels (Site a b)) :
    screenLocalRatio hn β o S X η q old new = screenLocalRatio hn β o S X η r old new := by
  let G := screenGrid o S X
  have hG : G ⊆ X := Finset.filter_subset _ _
  have h₁ : G.restrict q = G.restrict r := funext fun x => h (hG x.property)
  have h₂ : G.restrict (screenChanged hn o S G old new q) =
      G.restrict (screenChanged hn o S G old new r) := by
    funext x
    simp only [Finset.restrict, screenChanged, x.property, ite_true, h (hG x.property)]
  unfold screenLocalRatio
  dsimp only
  exact congrArg₂ (fun p s => Real.log (screenGridDensity β X G η p) -
    Real.log (screenGridDensity β X G η s)) h₂ h₁

private theorem gridDensity_univ_exterior (β : ℝ) (G : Finset (Site t w))
    (η η' : Config (Site t w) n) (σ : Config G n) :
    screenGridDensity β Finset.univ G η σ = screenGridDensity β Finset.univ G η' σ := by
  unfold screenGridDensity
  have hnum (p : Config (Finset.univ \ G : Finset _) n) :
      glue (Finset.univ \ G) p (glue G σ η) =
        glue (Finset.univ \ G) p (glue G σ η') := by
    funext x
    by_cases hx : x ∈ G <;> simp [glue, hx]
  have hden (p : Config (Finset.univ : Finset (Site t w)) n) :
      glue Finset.univ p η = glue Finset.univ p η' := by
    funext x
    simp [glue]
  simp only [hnum, hden]

private theorem witness_exterior (hn : 3 ≤ n) (hT : ScreeningTorus a b S t w) (β ε : ℝ)
    (o : Site t w) (v : Site a b) (η η' q : Config (Site t w) n) :
    screenBadWitness hn β ε o S η q v ↔ screenBadWitness hn β ε o S η' q v := by
  unfold screenBadWitness
  refine exists_congr fun old => exists_congr fun new => and_congr_right fun hag => ?_
  rw [(ScreenBadRatio.proof n a b t w S hn hT β o v old new hag η q).1,
    (ScreenBadRatio.proof n a b t w S hn hT β o v old new hag η' q).1]
  unfold screenLocalRatio
  dsimp only
  simp only [gridDensity_univ_exterior β _ η η']

private theorem witness_of_bad (hn : 3 ≤ n) (hT : ScreeningTorus a b S t w) (β ε : ℝ)
    (o : Site t w) (v : Site a b) (η q : Config (Site t w) n)
    (old : ScreenLabels (Site a b)) :
    let G := screenGrid o S Finset.univ
    let σ := screenRotate hn o S G old true (G.restrict q)
    screenBadAt (screenLogWeight hn β o S η σ) ε v →
      screenBadWitness hn β ε o S η q v := by
  intro G σ hbad
  let F : ScreenLabels (Site a b) → ℝ := screenLogWeight hn β o S η σ
  obtain ⟨g, h, hchange, hdiff⟩ := hbad
  have hrest := logWeight_sub_restore hn hT β o v η σ old g h hchange
  change ε < |F g - F h| at hdiff
  rw [hrest] at hdiff
  have hex : ∃ new, screenAgreesOff (screenUnitBall v) old new ∧ ε / 2 < |F new - F old| := by
    by_cases hg : ε / 2 < |F (restoreLabels v old g) - F old|
    · exact ⟨_, restore_agrees_off v old g, hg⟩
    · have ht := abs_sub_le (F (restoreLabels v old g)) (F old) (F (restoreLabels v old h))
      rw [abs_sub_comm (F old)] at ht
      exact ⟨_, restore_agrees_off v old h, by linarith⟩
  obtain ⟨new, hag, hε⟩ := hex
  refine ⟨old, new, hag, ?_⟩
  rw [(ScreenBadRatio.proof n a b t w S hn hT β o v old new hag η q).1]
  have he : G.restrict (screenChanged hn o S G old new q) =
      screenRotate hn o S G new false σ := restrict_changed_eq_rotate hn o G old new q
  have hi : screenRotate hn o S G old false σ = G.restrict q :=
    (ScreenLabelAction.proof.2 n a b t w S hn o G old).2.2 (G.restrict q)
  unfold screenLocalRatio
  dsimp only
  change ε / 2 < |Real.log (screenGridDensity β Finset.univ G η
      (G.restrict (screenChanged hn o S G old new q))) -
    Real.log (screenGridDensity β Finset.univ G η (G.restrict q))|
  rw [he, ← hi]
  exact hε

theorem ScreenBadLocal.proof : ScreenBadLocal.Stmt := by
  intro n a b t w S _ _ _ _ hn hT β ε o v η X G bad
  have hm := measurableSet_badWitness hn (S := S) β ε o v η
  refine ⟨hm, (continuous_glue X η).measurable hm, ?_, ?_, ?_⟩
  · intro q r h
    unfold bad screenBadWitness
    exact exists_congr fun old => exists_congr fun new => by
      rw [localRatio_congr_on hn β o X η q r h old new]
  · exact fun η' q => witness_exterior hn hT β ε o v η η' q
  · exact witness_of_bad hn hT β ε o v η

end SigmaModel
