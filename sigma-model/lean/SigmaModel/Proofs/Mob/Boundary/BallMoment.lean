module

public import SigmaModel.Proofs.Mob.Boundary.WeightedMoment
public import SigmaModel.Statements.Main
public import SigmaModel.Proofs.Screen.BallEnergy.Closed.ScreenBallEnergy
public import SigmaModel.Proofs.Screen.BallEnergy.FibreEnergy
public import SigmaModel.Proofs.Screen.BallEnergy.Rotation
public import SigmaModel.Proofs.Cost.TraceLow.Fields
public import SigmaModel.Proofs.Screen.HoleLabel.Geometry
public import SigmaModel.Proofs.Cost.ExteriorTwo.RotationCostTrace
public import SigmaModel.Proofs.FormCalc.Subdivision.CostSub
public import SigmaModel.Proofs.FormCalc.Cost.TraceRatio

/-!
# The second moment of the label energy on a ball

L5586–L5592, using the exponential localization estimate L5773–L5808 and
the trace estimate at L5142. The ball estimate is applied to an arbitrary
probability measure on the exterior, then tested with a density.
-/

public section

namespace SigmaModel.MobBoundary

open MeasureTheory ProbabilityTheory FormCalc CostTraceLow ScreenBallEnergy
open scoped ENNReal

noncomputable section

variable {n R : ℕ}

theorem box_rotationOn {Q D : Finset (Site R R)} (β : ℝ)
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) :
    boxCls β Q (rotationOn D A) η =
      cls (condLaw β Q η) (rotArr (fun x : Q => if x.val ∈ D then 1 else 0) fun _ => A) := by
  unfold boxCls
  apply congrArg (cls (condLaw β Q η))
  funext q I
  change (if (I 0).1.val ∈ D then (1 : ℝ) else 0) *
      Matrix.toEuclideanLin A (glue Q q η (I 0).1.val : Amb n) (I 0).2 =
    (if (I 0).1.val ∈ D then (1 : ℝ) else 0) *
      Matrix.toEuclideanLin A (q (I 0).1 : Amb n) (I 0).2
  rw [glue_of_mem q η (I 0).1.property]

theorem square_trace_moment [NeZero R] (hn : 3 ≤ n) {β : ℝ} {v : ℕ} (hβ : 0 < β) (hv : 0 < v)
    (a : Site R R) {B h δ : ℝ} (hB : 0 < B) (hh : 0 < h) (hδ : 0 ≤ δ)
    (htrace : TraceBound (n := n) β B a v h 2 δ) :
    eLpNorm (traceRatio (n := n) β h a v) 2 (torusLaw β R R n) ≤
      ENNReal.ofReal ((B / β) * (1 + δ)) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨G, hG, hGnorm, hGae⟩ := htrace
  have hnn : 0 < (n : ℝ) - 1 := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbounds := (TraceRatioBounds.proof n R R (by omega) β hβ a v hv).1 h hh
  have hdom : ∀ᵐ η ∂μ, ‖traceRatio β h a v η‖ ≤ ‖(B / β) * (1 + G η)‖ := by
    filter_upwards [hGae] with η hη
    rw [Real.norm_of_nonneg (hbounds.2.1 η).1]
    refine le_trans ?_ (le_abs_self _)
    have hd : 0 < ((n : ℝ) - 1) * (B / β) := mul_pos hnn (div_pos hB hβ)
    have hη' := (div_le_iff₀ hd).mp (show
      traceCost (condLaw β (square a v) η) (β / h ^ 2) /
        (((n : ℝ) - 1) * (B / β)) ≤ 1 + G η by linarith [hη.2])
    unfold traceRatio
    apply (div_le_iff₀ hnn).mpr
    simpa only [mul_comm (1 + G η), mul_left_comm, mul_assoc] using hη'
  refine (eLpNorm_mono_ae hbounds.1.aestronglyMeasurable hdom).trans ?_
  apply scaled_moment (div_pos hB hβ).le
  have hGnorm' : eLpNorm G 2 μ ≤ ENNReal.ofReal δ := by simpa using hGnorm
  have hadd := eLpNorm_add_le (μ := μ) (p := 2)
    (f := fun _ : Config (Site R R) n => (1 : ℝ)) (g := G) (by norm_num)
  refine hadd.trans ?_
  have hone : eLpNorm (fun _ : Config (Site R R) n => (1 : ℝ)) 2 μ = 1 := by
    rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    simp
  rw [hone, ENNReal.ofReal_add zero_le_one hδ, ENNReal.ofReal_one]
  exact add_le_add_right hGnorm' _

/-- A class supported in the union of a collection of tiles is the source of the
screening estimate after multiplying the rotation matrix by the constant speed. -/
private theorem screenRotation_eq (Q D : Finset (Site R R)) (β h : ℝ)
    (hβ : 0 < β) (hh : 0 < h) (ν : Measure (Config Q n))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    screenRotation ν β (fun _ => h)
      (Finset.univ.filter fun x : Q => x.val ∈ D) ((h / √β) • A) =
      cls ν (rotArr (fun x : Q => if x.val ∈ D then 1 else 0) fun _ => A) := by
  classical
  unfold screenRotation
  apply congrArg (cls ν)
  funext q I
  simp only [rotArr, oneArr, Finset.mem_filter, Finset.mem_univ, true_and, map_smul,
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id]
  split <;> simp_all
  field_simp

/-- Energy of the residual of a supported rotation on a chosen set of labels. -/
@[expose] def rotationEnergy (β h : ℝ) (Q D : Finset (Site R R)) (S : Finset Q)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site R R) n) : ℝ :=
  restrictedCost (fun _ => h / √β) S (boxCls β Q (rotationOn D A) η)

theorem rotationEnergy_nonneg (β h : ℝ) (Q D : Finset (Site R R)) (S : Finset Q)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site R R) n) :
    0 ≤ rotationEnergy β h Q D S A η :=
  restrictedCost_nonneg SitePairBounds.proof _ _ _

theorem rotationEnergy_properties (hn : 0 < n) (β h : ℝ) (Q D : Finset (Site R R))
    (S : Finset Q) (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (rotationEnergy β h Q D S A) ∧
    (∃ M, ∀ η, ‖rotationEnergy β h Q D S A η‖ ≤ M) ∧
    ∀ η η' : Config (Site R R) n, Set.EqOn η η' (Q : Set (Site R R))ᶜ →
      rotationEnergy β h Q D S A η = rotationEnergy β h Q D S A η' := by
  classical
  let W : Config Q n → Idx Q n 1 → ℝ :=
    rotArr (fun x : Q => if x.val ∈ D then 1 else 0) fun _ => A
  have hW := continuous_rotation A (fun x : Q => if x.val ∈ D then 1 else 0)
  obtain ⟨κ, hκ, he⟩ := has_conditional_kernel hn β Q
  have hf := Bg.FibreLabelsMeasurable.proof ℝ Q n 0 _ κ (fun _ => inferInstance)
    (fun _ => h / √β) (fun z => W z.2) (hW.measurable.comp measurable_snd)
  have hEq (η : Config (Site R R) n) : rotationEnergy β h Q D S A η =
      restrictedCost (fun _ => h / √β) S (cls (κ η) W) := by
    unfold rotationEnergy
    rw [box_rotationOn, he]
  refine ⟨?_, ?_, ?_⟩
  · rw [funext hEq]
    simp only [restrictedCost, labelCost]
    exact Finset.measurable_sum _ fun x _ => (hf x x).2.2.1.add (hf x x).2.2.2
  · obtain ⟨M, hM⟩ :=
      isCompact_univ.exists_bound_of_continuousOn (continuous_form_array hW).continuousOn
    refine ⟨(max 0 M) ^ 2, fun η => ?_⟩
    rw [Real.norm_of_nonneg (rotationEnergy_nonneg ..), hEq]
    let ν := κ η
    let : IsProbabilityMeasure ν := inferInstance
    let V := cls ν W
    have hm : MemLp (fun q => arr (W q)) 2 ν :=
      (continuous_form_array hW).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp := (extGraph ℝ ν (fun _ => h / √β) 1).norm_starProjection_apply_le
      (WithLp.toLp 2 (V, (0 : FormSp ℝ ν 2)))
    have hnorm : minCost (fun _ => h / √β) V ≤ ‖V‖ ^ 2 := by
      unfold minCost minPair
      simpa using pow_le_pow_left₀ (norm_nonneg _) hp 2
    refine (restrictedCost_le_minCost SitePairBounds.proof _ _ _).trans
      (hnorm.trans ((cls_norm_sq_le hm).trans ?_))
    calc
      _ ≤ ∫ _ : Config Q n, (max 0 M) ^ 2 ∂ν :=
        integral_mono hm.norm.integrable_sq (integrable_const _) fun q =>
          pow_le_pow_left₀ (norm_nonneg _) ((hM q (Set.mem_univ _)).trans (le_max_right _ _)) 2
      _ = _ := by simp
  · intro η η' hη
    obtain ⟨κ', _, hk⟩ := Bg.CondLawKernel.proof n R R hn β Q
    have hExt : Bg.exterior Q η = Bg.exterior Q η' := funext fun x => hη x.property
    have hν : condLaw β Q η = condLaw β Q η' := by rw [← hk, ← hk, hExt]
    simp only [rotationEnergy, box_rotationOn]
    exact congrArg (fun ν => restrictedCost (fun _ => h / √β) S (cls ν W)) hν

private theorem tile_trace_moment [NeZero R] (hn : 3 ≤ n) {β h h₀ : ℝ}
    (hβ : 0 < β) (hh₀ : 0 < h₀) (hh : h₀ ≤ h) {v : ℕ} (hv : 0 < v)
    (hvR : v ≤ R) (Q T : Finset (Site R R))
    (hsub : ∀ a ∈ T, square a v ⊆ Q)
    (hdis : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (square a v) (square b v))
    {K : ℝ} (hK : 0 ≤ K)
    (htrace : ∀ a, eLpNorm (traceRatio (n := n) β h₀ a v) 2 (torusLaw β R R n) ≤
      ENNReal.ofReal K) :
    let D := T.biUnion fun a => square a v
    eLpNorm (tracePart (n := n) β h Q D) 2 (torusLaw β R R n) ≤
      ENNReal.ofReal (((n : ℝ) - 1) * D.card * K) := by
  intro D
  have hcard : D.card = Fintype.card T * v ^ 2 := by
    rw [show D = T.biUnion (fun a => square a v) from rfl, Finset.card_biUnion hdis]
    simp only [fun a => (SquareGeometry.proof R v a hvR).1, Finset.sum_const,
      nsmul_eq_mul, Fintype.card_coe, Nat.cast_id]
  have h := tracePart_moment CostSub.proof TraceRatioBounds.proof hn hv hvR hβ hh₀ hh
    (p := 2) (by norm_num) hK Q D T Subtype.val
    (fun i j hij => hdis _ i.property _ j.property (fun e => hij (Subtype.ext e)))
    (fun i => ⟨hsub _ i.property, fun x hx => Finset.mem_biUnion.mpr ⟨i, i.property, hx⟩⟩)
    (fun x hx => by
      obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
      exact ⟨⟨a, ha⟩, hx⟩) hcard (fun i => by simpa using htrace i.val)
  simpa using h

private theorem weighted_trace_integral [NeZero R] (hn : 3 ≤ n) {β h : ℝ}
    (Q D : Finset (Site R R)) {K : ℝ} (hK : 0 ≤ K)
    (htrace : eLpNorm (tracePart (n := n) β h Q D) 2 (torusLaw β R R n) ≤ ENNReal.ofReal K)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (hNA : soNormSq A ≤ 1)
    (w : Config (Site R R) n → ℝ) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (hw₂ : MemLp w 2 (torusLaw β R R n)) :
    let ν := (torusLaw β R R n).withDensity fun x => ENNReal.ofReal (w x)
    (∫ η, minCost (fun _ => h / √β) (boxCls β Q (rotationOn D A) η) ∂ν) ≤
      K * lpNorm w 2 (torusLaw β R R n) := by
  intro ν
  let μ := torusLaw β R R n
  let F := tracePart (n := n) β h Q D
  let G := rotationEnergy β h Q D Finset.univ A
  have hF := tracePart_measurable (by omega : 0 < n) β h Q D
  have hF₂ : MemLp F 2 μ := by
    rw [MemLp]
    exact htrace.trans_lt ENNReal.ofReal_lt_top
  have hG := rotationEnergy_properties (by omega : 0 < n) β h Q D Finset.univ A
  have hG_eq (η : Config (Site R R) n) :
      G η = minCost (fun _ => h / √β) (boxCls β Q (rotationOn D A) η) :=
    restrictedCost_univ SitePairBounds.proof _ _
  have hdom (η : Config (Site R R) n) : G η ≤ F η := by
    rw [hG_eq]
    exact CostExteriorTwo.rotation_pair_le_trace (by omega) β h Q D η A hA hNA
  have hG₂ : MemLp G 2 μ := hF₂.mono hG.1.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (rotationEnergy_nonneg ..), Real.norm_of_nonneg
      (tracePart_nonneg β h Q D x)]
    exact hdom x)
  simp_rw [← hG_eq]
  rw [show ν = μ.withDensity (fun x => ENNReal.ofReal (w x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw₀ _), smul_eq_mul]
  calc
    _ ≤ ∫ x, w x * F x ∂μ :=
      integral_mono (hw₂.integrable_mul hG₂) (hw₂.integrable_mul hF₂)
        (fun x => mul_le_mul_of_nonneg_left (hdom x) (hw₀ x))
    _ ≤ lpNorm w 2 μ * lpNorm F 2 μ :=
      integral_mul_le_lpNorm_two hw₂ hF₂ hw₀ (tracePart_nonneg β h Q D)
    _ ≤ _ := by
      have hFbound : lpNorm F 2 μ ≤ K := by
        rw [← ofReal_lpNorm hF₂] at htrace
        exact (ENNReal.ofReal_le_ofReal_iff hK).mp htrace
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left hFbound lpNorm_nonneg

/-- At constant speed no larger than a tile side, its label energy has a local
second moment of order the area of a tile times the child trace bound. -/
theorem ball_moment (hn : 3 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ (β h h₀ : ℝ), 0 < β → 0 < h₀ → h₀ ≤ h →
      ∀ (v : ℕ), 0 < v → v ≤ R → h ≤ v →
      ∀ (Q T : Finset (Site R R)),
        T.biUnion (fun a => square a v) = Q →
        (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (square a v) (square b v)) →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ a, eLpNorm (traceRatio (n := n) β h₀ a v) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal K) →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → soNormSq A ≤ 1 →
      ∀ y : Site R R,
        eLpNorm (rotationEnergy β h Q Q
          (Finset.univ.filter fun x : Q => x.val ∈ screenBall Q y v) A) 2
          (torusLaw β R R n) ≤ ENNReal.ofReal (C * K * (v : ℝ) ^ 2) := by
  obtain ⟨C, hC, hball⟩ := ScreenBallEnergy.proof n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  refine ⟨C * (9 * ((n : ℝ) - 1)), by positivity, ?_⟩
  classical
  intro R _ hR β h h₀ hβ hh₀ hh v hv hvR hhv Q T hcover hdis K hK htrace A hA hNA y
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  let S := Finset.univ.filter fun x : Q => x.val ∈ screenBall Q y v
  let G := rotationEnergy β h Q Q S A
  have hG := rotationEnergy_properties (by omega : 0 < n) β h Q Q S A
  obtain ⟨M, hM⟩ := hG.2.1
  apply eLpNorm_le_of_weighted_integral hG.1 (fun η => rotationEnergy_nonneg β h Q Q S A η)
    (MemLp.of_bound hG.1.aestronglyMeasurable M (.of_forall hM)) (by positivity)
  intro w hw hw₀ hw₂ hw₁ ν
  have hν : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff, show ν = μ.withDensity (fun x => ENNReal.ofReal (w x)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hw₂.integrable (by norm_num)) (.of_forall hw₀),
      hw₁, ENNReal.ofReal_one]
  let : IsProbabilityMeasure ν := hν
  let K' := (v : ℝ) ^ 2 * (9 * ((n : ℝ) - 1) * K * lpNorm w 2 μ)
  have hTsub (a : Site R R) (ha : a ∈ T) : square a v ⊆ Q := by
    rw [← hcover]
    exact fun x hx => Finset.mem_biUnion.mpr ⟨a, ha, hx⟩
  have hJ : ∀ η : Config (Site R R) n, ∃ f : (Q → Amb n) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) f ∧
      (∀ u v', (∀ x : Q, (x : Site R R) ∈ (∅ : Finset (Site R R)) → u x = v' x) →
        f u = f v') ∧
      (∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
        LinearMap.det (g.toLinearEquiv : Amb n →ₗ[ℝ] Amb n) = 1 →
        ∀ u, f (fun x => g (u x)) = f u) ∧
      ∀ q : Config Q n, (1 : ℝ) = Real.exp (-f (ambient q)) :=
    fun _ => ⟨fun _ => 0, contDiff_const, by simp, by simp, by simp⟩
  have hK' : 0 ≤ K' := by
    dsimp [K']
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hK) lpNorm_nonneg)
  have hball' := hball R R (Or.inr hR) (Or.inr hR) β v v K' hβ hv (le_refl _) hK'
    Q ∅ y (Finset.empty_subset _) T (fun _ => h) ((h / √β) • A)
    (by simp [Matrix.transpose_smul, hA, smul_neg])
    (fun a ha => by simpa using hTsub a ha) hdis
    (fun _ => ⟨hh₀.trans_le hh, hhv⟩)
    (fun _ => 1) (by simp) continuous_const (by simp) hJ ν
  have hweighted (η : Config (Site R R) n) :
      screenWeightedLaw β Q η (fun _ => 1) = condLaw β Q η := by
    unfold screenWeightedLaw
    rw [show (fun _ : Config Q n => ENNReal.ofReal (1 : ℝ)) = 1 by
      funext q; simp, withDensity_one]
  have hcost_eq (T' : Finset (Site R R)) (η : Config (Site R R) n) :
      minCost (fun _ : Q => h / √β)
        (screenRotation (screenWeightedLaw β Q η (fun _ => 1)) β (fun _ => h)
          (Finset.univ.filter fun x : Q => x.val ∈ T'.biUnion (fun a => square a v))
          ((h / √β) • A)) =
        minCost (fun _ : Q => h / √β)
          (boxCls β Q (rotationOn (T'.biUnion fun a => square a v) A) η) := by
    rw [screenRotation_eq _ _ _ _ hβ (hh₀.trans_le hh), box_rotationOn]
    exact congrArg (fun ν => minCost (fun _ : Q => h / √β)
      (cls ν (rotArr (fun x : Q => if x.val ∈ T'.biUnion (fun a => square a v)
        then 1 else 0) fun _ => A))) (hweighted η)
  have hinput : ∀ a ≥ (v : ℝ), ∀ T' ⊆ T,
      T'.biUnion (fun b => square b v) ⊆ screenBall Q y a →
      (v : ℝ) ^ 2 * (∫ η, minCost (fun _ : Q => h / √β)
        (boxCls β Q (rotationOn (T'.biUnion fun b => square b v) A) η) ∂ν) ≤ K' * a ^ 2 := by
    intro a ha T' hT' hTa
    let D := T'.biUnion fun b => square b v
    have ha₁ : (1 : ℝ) ≤ a := (by exact_mod_cast hv : (1 : ℝ) ≤ v).trans ha
    have hcard : (D.card : ℝ) ≤ 9 * a ^ 2 := by
      exact (Nat.cast_le.mpr (Finset.card_le_card hTa)).trans
        (ScreenHoleLabelEnergy.ball_card_le Q y ha₁)
    have hKn : 0 ≤ ((n : ℝ) - 1) * D.card * K := by positivity
    have htr := tile_trace_moment hn hβ hh₀ hh hv hvR Q T'
      (fun a ha => hTsub a (hT' ha))
      (fun a ha b hb => hdis a (hT' ha) b (hT' hb)) hK htrace
    have hi := weighted_trace_integral hn Q D hKn htr A hA hNA w hw hw₀ hw₂
    dsimp only at hi
    refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
    have he : K' * a ^ 2 =
        (v : ℝ) ^ 2 * (((n : ℝ) - 1) * (9 * a ^ 2) * K * lpNorm w 2 μ) := by
      unfold K'
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard hn₁.le) hK) lpNorm_nonneg) (sq_nonneg _)
  have houtput := hball' (by simpa only [hcost_eq] using hinput)
  dsimp only at houtput
  have he (η : Config (Site R R) n) :
      (∑ x : Q, if x.val ∈ screenBall Q y (v : ℝ) then
        labelCost (fun _ : Q => h / √β)
          (screenRotation (screenWeightedLaw β Q η (fun _ => 1)) β (fun _ => h)
            (Finset.univ.filter fun x : Q => x.val ∈ T.biUnion (fun a => square a v))
            ((h / √β) • A)) x else 0) = G η := by
    rw [screenRotation_eq _ _ _ _ hβ (hh₀.trans_le hh), hcover, ← Finset.sum_filter]
    unfold G rotationEnergy restrictedCost
    rw [box_rotationOn]
    exact congrArg (fun ν => ∑ x ∈ S, labelCost (fun _ : Q => h / √β)
      (cls ν (rotArr (fun x : Q => if x.val ∈ Q then 1 else 0) fun _ => A)) x)
      (hweighted η)
  simp_rw [he] at houtput
  have hv' : 0 < (v : ℝ) ^ 2 := by positivity
  apply le_of_mul_le_mul_left ?_ hv'
  unfold K' at houtput
  convert houtput using 1
  ring

end

end SigmaModel.MobBoundary


