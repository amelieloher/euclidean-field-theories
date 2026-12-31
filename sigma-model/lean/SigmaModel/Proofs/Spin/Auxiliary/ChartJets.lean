module

public import SigmaModel.Defs.Spin.Chart
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.Geometry

/-!
# Clipped chart estimates for `SpinAuxPotentialBound.Stmt`
L3293–L3301 and L3322–L3326. The clipping is rescaled to a fixed compact ball.
-/

public section

open Filter Set ContinuousLinearMap
open scoped Topology RealInnerProductSpace

namespace SigmaModel.SpinAuxPotential

open LiftFlatScore

noncomputable section

/-- The chart cutoff at unit radius. -/
def unitClip {n : ℕ} (v : Amb n) : Amb n :=
  Bg.descendingCutoff 1 2 ‖v‖ • v

private theorem unitClip_properties (n : ℕ) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (@unitClip n) ∧
    (∀ v : Amb n, 2 ≤ ‖v‖ → unitClip v = 0) ∧
    ∀ v : Amb n, ‖unitClip v‖ ≤ 2 := by
  obtain ⟨_, _, H⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨hs, hr, h₁, h₀, _⟩ := H 1 2 (by norm_num)
  have hz (v : Amb n) (hv : 2 ≤ ‖v‖) : unitClip v = 0 := by
    unfold unitClip
    rw [h₀ _ hv, zero_smul]
  refine ⟨?_, hz, fun v => ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro v
    by_cases hv : v = 0
    · subst v
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : Amb n) (by norm_num : (0 : ℝ) < 1)]
        with v hv
      have hv' : ‖v‖ ≤ 1 := le_of_lt (by simpa using hv)
      simp only [id_eq, unitClip, h₁ _ hv', one_smul]
    · exact (hs.contDiffAt.comp v (contDiffAt_norm ℝ hv)).smul contDiffAt_id
  · by_cases hv : 2 ≤ ‖v‖
    · rw [hz v hv, norm_zero]
      norm_num
    · rw [unitClip, norm_smul, Real.norm_of_nonneg (hr _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr _).2).trans (le_of_not_ge hv)

theorem unitClip_norm {n : ℕ} (v : Amb n) : ‖unitClip v‖ ≤ 2 :=
  (unitClip_properties n).2.2 v

theorem unitClip_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Amb n, JetAt r unitClip v C := by
  obtain ⟨hs, hzero, _⟩ := unitClip_properties n
  have hcompact : HasCompactSupport (@unitClip n) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Amb n) 2)
    intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt (lt_of_not_ge fun h => (Function.mem_support.mp hv) (hzero v h))
  obtain ⟨C, _, hC⟩ := hcompact.exists_bound_iteratedFDeriv hs r
  exact ⟨max 1 C, le_max_left _ _, fun v =>
    ⟨hs.contDiffAt.of_le (by simp), fun j hj => (hC j hj v).trans (le_max_right _ _)⟩⟩

/-- The linear tangent coordinate at a site, before clipping. -/
def tangentCoord {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (x : X) :
    (X × Fin n → ℝ) →L[ℝ] Amb n :=
  (ContinuousLinearMap.id ℝ (Amb n) -
    (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (x, i)))

theorem tangentCoord_apply {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (x : X)
    (z : X × Fin n → ℝ) :
    tangentCoord e x z = Bg.spinProj e (WithLp.toLp 2 (fun i => z (x, i))) := by
  rfl

/-- The clipped site coordinate divided by twice the clipping scale. -/
def clipCoord {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (S : ℝ)
    (x : X) (z : X × Fin n → ℝ) : Amb n :=
  (1 / 2 : ℝ) • unitClip (S⁻¹ • tangentCoord e x z)

theorem clipCoord_norm {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (S : ℝ)
    (x : X) (z : X × Fin n → ℝ) : ‖clipCoord e S x z‖ ≤ 1 := by
  have h := unitClip_norm (S⁻¹ • tangentCoord e x z)
  rw [clipCoord, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  linarith

private theorem tangentCoord_norm {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) (x : X) : ‖tangentCoord e x‖ ≤ Real.sqrt n := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _) fun z => ?_
  let v : Amb n := WithLp.toLp 2 fun i => z (x, i)
  rw [tangentCoord_apply]
  have hproj : ‖Bg.spinProj (e : Amb n) v‖ ≤ ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Bg.ZonalWeighted.norm_sq_proj]
    exact sub_le_self _ (sq_nonneg _)
  refine hproj.trans ?_
  rw [show ‖v‖ = √(∑ i : Fin n, ‖z (x, i)‖ ^ 2) by rw [EuclideanSpace.norm_eq]]
  calc
    _ ≤ √(∑ _ : Fin n, ‖z‖ ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z (x, i)) _)
    _ = Real.sqrt n * ‖z‖ := by
      simp [nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg z)]

/-- All local coordinate readouts have the same jet bound, independent of the site count. -/
theorem clipCoord_jet (n k : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype X]
      (P : E →L[ℝ] (X × Fin n → ℝ)), ‖P‖ ≤ 1 →
    ∀ (e : Sph n) (S : ℝ) (x : X) (p : E), 1 ≤ S →
      JetAt k (fun y => clipCoord e S x (P y)) p C := by
  obtain ⟨A, hA, hj⟩ := unitClip_jet n k
  let C := A * (max 1 (Real.sqrt n)) ^ k
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro E X _ _ _ P hP e S x p hS
  let D := S⁻¹ • (tangentCoord e x).comp P
  have hD : ‖D‖ ≤ Real.sqrt n := by
    apply opNorm_le_bound _ (Real.sqrt_nonneg _) fun q => ?_
    change ‖S⁻¹ • tangentCoord e x (P q)‖ ≤ _
    have h₀ : 0 ≤ S⁻¹ := inv_nonneg.mpr (zero_le_one.trans hS)
    rw [norm_smul, Real.norm_of_nonneg h₀]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hS)).trans ?_
    refine ((tangentCoord e x).le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_right (tangentCoord_norm e x) (norm_nonneg _)).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hP)) (Real.sqrt_nonneg _)
  have hb : JetAt k (fun q => unitClip (D q)) p C := by
    have h := (hj (0 + D p)).affine D 0
    simp only [zero_add] at h
    exact h.mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le_max le_rfl hD) _) (by positivity))
  change JetAt k (fun q => (1 / 2 : ℝ) • unitClip (D q)) p C
  exact (hb.smul _).mono (mul_le_of_le_one_left (zero_le_one.trans hC) (by norm_num))

theorem clip_unscale {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    {σ : ℝ} (hσ : 0 < σ) (x : X) (z : X × Fin n → ℝ) :
    (2 * σ ^ 20) • clipCoord e (σ ^ 20) x z =
      (spinChartClip σ (spinChartProject e z x) : Amb n) := by
  let v := spinChartProject e z x
  have hv : (v : Amb n) = tangentCoord e x z := (tangentCoord_apply e x z).symm
  change (2 * σ ^ 20) • clipCoord e (σ ^ 20) x z =
    Bg.descendingCutoff 1 2 (‖(v : Amb n)‖ / σ ^ 20) • (v : Amb n)
  have hs : 0 < σ ^ 20 := pow_pos hσ _
  rw [clipCoord, unitClip, ← hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    inv_mul_eq_div]
  simp only [smul_smul]
  congr 1
  field_simp

/-- In a finite product with the supremum norm, the jet bound is the sitewise bound. -/
theorem jet_pi {I E V : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {f : E → I → V}
    {p : E} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, JetAt k (fun q => f q i) p B) :
    JetAt k f p B := by
  have hs : ContDiffAt ℝ k f p := contDiffAt_pi.mpr fun i => (h i).smooth
  refine ⟨hs, fun j hj => ?_⟩
  have hj' : (j : WithTop ENat) ≤ k := by exact_mod_cast hj
  apply ContinuousMultilinearMap.opNorm_le_bound hB
  intro v
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have he := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => V) i) hs hj'
  have hv := DFunLike.congr_fun he v
  change iteratedFDeriv ℝ j (fun y => f y i) p v = iteratedFDeriv ℝ j f p v i at hv
  rw [← hv]
  exact ((iteratedFDeriv ℝ j (fun y => f y i) p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((h i).norm_le j hj) (by positivity))

theorem clipCoord_tangent {X : Type} [Fintype X] {n : ℕ} (e : Sph n)
    (S : ℝ) (x : X) (z : X × Fin n → ℝ) :
    inner ℝ (e : Amb n) (clipCoord e S x z) = 0 := by
  have h := Bg.ZonalWeighted.height_proj e (WithLp.toLp 2 (fun i => z (x, i)))
  change inner ℝ (e : Amb n) (Bg.spinProj e (WithLp.toLp 2 (fun i => z (x, i)))) = 0 at h
  simp only [clipCoord, unitClip, tangentCoord_apply, real_inner_smul_right, h, mul_zero]

/-- On the small-scale regime the clipped readout is in the sphere graph branch. -/
theorem chart_read_eq {X : Type} [Fintype X] {n : ℕ}
    (e : Sph n) {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : 2 * g * σ ^ 20 ≤ 1)
    (x : X) (z : X × Fin n → ℝ) :
    let τ := 2 * g * σ ^ 20
    let u := clipCoord e (σ ^ 20) x z
    (spinChartReadAmbient e g σ z x : Amb n) =
      Real.sqrt (1 - τ ^ 2 * ‖u‖ ^ 2) • (e : Amb n) + τ • u := by
  intro τ u
  let v := g • spinChartClip σ (spinChartProject e z x)
  have hv : (v : Amb n) = τ • u := by
    change g • (spinChartClip σ (spinChartProject e z x) : Amb n) = _
    rw [← clip_unscale e hσ, smul_smul]
    congr 1
    dsimp [τ]
    ring
  have ht : 0 ≤ τ := by dsimp [τ]; positivity
  have hnorm : ‖(v : Amb n)‖ ≤ 1 := by
    rw [hv, norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_right ht (clipCoord_norm e _ x z)).trans hsmall
  have hz : Bg.ZonalWeighted.height e (v : Amb n) = 0 := by
    change inner ℝ (e : Amb n) (v : Amb n) = 0
    rw [hv, real_inner_smul_right, clipCoord_tangent, mul_zero]
  have hmem : Bg.spinGraphChart e v ∈ Metric.sphere (0 : Amb n) 1 :=
    mem_sphere_zero_iff_norm.mpr (Bg.ZonalWeighted.graph_norm e hz hnorm)
  rw [spinChartReadAmbient, spinChartPoint, dite_eq_left hmem]
  change Real.sqrt (1 - ‖(v : Amb n)‖ ^ 2) • (e : Amb n) + (v : Amb n) = _
  rw [hv, norm_smul, Real.norm_of_nonneg ht, mul_pow]

/-- The tangent projection exactly recovers the graph coordinate. -/
theorem chart_proj_of_graph {n : ℕ} (e : Sph n) {u : Amb n} {s τ : ℝ}
    (hu : inner ℝ (e : Amb n) u = 0) :
    Bg.spinProj e (s • (e : Amb n) + τ • u) = τ • u := by
  simp [Bg.spinProj, inner_add_right, real_inner_smul_right, hu]

end

end SigmaModel.SpinAuxPotential
