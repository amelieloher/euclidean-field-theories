module

public import SigmaModel.Statements.Drift.Finite
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import SigmaModel.Proofs.Bg.Complex.Laplace.LaplaceLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Gaussian coefficients for DriftPartitionCoeffBounds, L2458–L2470 -/

public section

open MeasureTheory Finset Matrix
open scoped Matrix Kronecker ENNReal

namespace SigmaModel.DriftFinite

open GaussianCoordinates

noncomputable section

private theorem curry_volume {ι κ : Type*} [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) volume volume := by
  let e := MeasurableEquiv.curry ι κ ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq (μ := fun _ : ι × κ => volume) fun s _ => ?_).symm⟩
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ => s (i, j))) := by
    ext f
    simp [e, Prod.forall]
  rw [he]
  change Measure.pi (fun _ : ι => volume) _ = _
  rw [Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

@[expose] def frameEquiv {ι : Type*} {n : ℕ} (e : Sph n) :
    ((ι × Fin (n - 1)) → ℝ) ≃ᵐ (ι → Bg.SpinTangent e) :=
  (MeasurableEquiv.curry ι (Fin (n - 1)) ℝ).trans
    (MeasurableEquiv.piCongrRight fun _ =>
      (MeasurableEquiv.toLp 2 (Fin (n - 1) → ℝ)).trans
        (tangentBasis e).repr.symm.toMeasurableEquiv)

private theorem frameEquiv_volume {ι : Type*} [Fintype ι] {n : ℕ} (e : Sph n) :
    MeasurePreserving (frameEquiv (ι := ι) e) volume volume := by
  let E (_ : ι) := (MeasurableEquiv.toLp 2 (Fin (n - 1) → ℝ)).trans
    (tangentBasis e).repr.symm.toMeasurableEquiv
  have hh (i : ι) : MeasurePreserving (E i) :=
    (PiLp.volume_preserving_toLp _).trans (tangentBasis e).measurePreserving_repr_symm
  have hp : MeasurePreserving (MeasurableEquiv.piCongrRight E) := volume_preserving_pi hh
  exact curry_volume.trans hp

private theorem frame_inner {ι : Type*} {n : ℕ} (e : Sph n)
    (z : ι × Fin (n - 1) → ℝ) (i j : ι) :
    inner ℝ (frameEquiv e z i) (frameEquiv e z j) = ∑ c, z (i, c) * z (j, c) := by
  change inner ℝ ((tangentBasis e).repr.symm (WithLp.toLp 2 fun c => z (i, c)))
    ((tangentBasis e).repr.symm (WithLp.toLp 2 fun c => z (j, c))) = _
  rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

theorem frame_norm {ι : Type*} [Fintype ι] {n : ℕ} (e : Sph n)
    (z : ι × Fin (n - 1) → ℝ) :
    ‖frameEquiv e z‖ ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) * ‖z‖ := by
  have hc : 0 ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) * ‖z‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  have he : ‖frameEquiv e z i‖ ^ 2 = ∑ c, z (i, c) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frame_inner]
    exact sum_congr rfl fun _ _ => (sq _).symm
  have hsum : (∑ c : Fin (n - 1), z (i, c) ^ 2) ≤ (↑(n - 1) : ℝ) * ‖z‖ ^ 2 := by
    calc
      _ ≤ ∑ _c : Fin (n - 1), ‖z‖ ^ 2 := by
        refine sum_le_sum fun c _ => ?_
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z (i,c)) 2
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply nonneg_le_nonneg_of_sq_le_sq hc
  simp only [← pow_two, he, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hsum

private theorem frame_quadratic {ι : Type*} [Fintype ι] {n : ℕ} (e : Sph n)
    (z : ι × Fin (n - 1) → ℝ) (A : Matrix ι ι ℝ) :
    (∑ x, ∑ y, A x y * inner ℝ (frameEquiv e z x) (frameEquiv e z y)) =
      z ⬝ᵥ ((A ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) *ᵥ z) := by
  have h (x : ι) (c : Fin (n - 1)) :
      ((A ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)) *ᵥ z) (x, c) =
        ∑ y : ι, A x y * z (y, c) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    simp [one_apply, mul_ite, ite_mul, eq_comm (a := c)]
  simp only [frame_inner, mul_sum]
  rw [dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [h, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun c _ => by ac_rfl

theorem frame_variance {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {B : ℝ} (h : ∀ x, A⁻¹ x x ≤ B) :
    let P := A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
    P.PosDef ∧ ∀ x, P⁻¹ x x ≤ B := by
  intro P
  refine ⟨hA.kronecker PosDef.one, ?_⟩
  rintro ⟨x, j⟩
  change (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ (x,j) (x,j) ≤ B
  rw [inv_kronecker]
  simpa using h x

private theorem normalized_quadratic_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (g : (ι → ℝ) → ℝ) :
    let p := fun u : ι → ℝ => Real.exp (-(u ⬝ᵥ (B *ᵥ u)) / 2)
    let ν := Bg.gaussianCoords 0 B⁻¹
    (∫ u, g u * p u) = (∫ u, p u) * ∫ u, g u ∂ν := by
  intro p ν
  let S := B⁻¹
  let k := Real.sqrt S.det * (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)
  have hk : 0 < k := mul_pos (Real.sqrt_pos.mpr hB.inv.det_pos) (by positivity)
  have hν : ν = volume.withDensity (fun u => ENNReal.ofReal (k⁻¹ * p u)) := by
    change Bg.gaussianCoords 0 S = _
    simpa only [k, p, S, Matrix.nonsing_inv_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), sub_zero] using Bg.GaussianDensity.proof 0 S hB.inv
  have hp : Measurable (fun u => ENNReal.ofReal (k⁻¹ * p u)) := by
    dsimp [p, dotProduct, mulVec]
    fun_prop
  have hfin : ∀ᵐ u ∂volume, ENNReal.ofReal (k⁻¹ * p u) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hval (G : (ι → ℝ) → ℝ) : (∫ u, G u ∂ν) = k⁻¹ * ∫ u, G u * p u := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hp hfin, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    change (ENNReal.ofReal (k⁻¹ * p u)).toReal • G u = k⁻¹ * (G u * p u)
    have hnonneg : 0 ≤ k⁻¹ * p u := mul_nonneg (inv_nonneg.mpr hk.le) (Real.exp_pos _).le
    rw [ENNReal.toReal_ofReal hnonneg, smul_eq_mul]
    ac_rfl
  have hnorm : (∫ u, p u) = k := by
    have : IsProbabilityMeasure ν := by
      change IsProbabilityMeasure ((ProbabilityTheory.multivariateGaussian 0 S).map WithLp.ofLp)
      infer_instance
    have h := hval (fun _ => 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    simpa only [mul_one] using ((eq_inv_mul_iff_mul_eq₀ hk.ne').mp h).symm
  rw [hval, hnorm, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]


private theorem pinned_field_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (e : Sph n) (A : Matrix ι ι ℝ) (hA : A.PosDef) (G : (ι → Bg.SpinTangent e) → ℝ) :
    let H (u : ι → Bg.SpinTangent e) := (∑ x, ∑ y, A x y * inner ℝ (u x) (u y)) / 2
    let p := fun u => Real.exp (-H u)
    let P := A ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (∫ u, G u * p u) =
      (∫ u, p u) * ∫ z, G (frameEquiv e z) ∂Bg.gaussianCoords 0 P⁻¹ := by
  intro H p P
  have hP : P.PosDef := hA.kronecker PosDef.one
  have heq (z : ι × Fin (n - 1) → ℝ) :
      p (frameEquiv e z) = Real.exp (-(z ⬝ᵥ (P *ᵥ z)) / 2) := by
    change Real.exp (-((∑ x, ∑ y,
      A x y * inner ℝ (frameEquiv e z x) (frameEquiv e z y)) / 2)) = _
    rw [frame_quadratic, neg_div]
  have hintegral (F : (ι → Bg.SpinTangent e) → ℝ) :
      (∫ u, F u) = ∫ z, F (frameEquiv e z) :=
    ((frameEquiv_volume e).integral_comp (frameEquiv e).measurableEmbedding F).symm
  rw [hintegral (fun u => G u * p u), hintegral p]
  simp_rw [heq]
  exact normalized_quadratic_integral hP (fun z => G (frameEquiv e z))

open Filter Asymptotics ProbabilityTheory
open scoped Topology

private theorem scaled_log_expansion {Z : ℝ → ℝ} {l z a b : ℝ} (hz : 0 < z)
    (h : (fun t => Z t / t ^ l - (z + t * a + t ^ 2 * b)) =O[𝓝[>] 0] fun t => t ^ 3) :
    DriftExpansion (fun t => Real.log (Z t)) l (Real.log z)
      (a / z) (b / z - (a / z) ^ 2 / 2) := by
  obtain ⟨hpos, hg⟩ := Bg.LaplaceLog.proof (fun t => Z t / t ^ l) z a b hz h
  apply hg.congr' _ EventuallyEq.rfl
  filter_upwards [hpos, self_mem_nhdsWithin] with t h₁ ht
  have ht₀ : 0 < t := ht
  have ht₁ : 0 < t ^ l := Real.rpow_pos_of_pos ht₀ _
  have hZ : t ^ l * (Z t / t ^ l) = Z t := by field_simp
  have hL : Real.log (Z t) = l * Real.log t + Real.log (Z t / t ^ l) := calc
    _ = Real.log (t ^ l * (Z t / t ^ l)) := congrArg Real.log hZ.symm
    _ = _ := by rw [Real.log_mul ht₁.ne' h₁.ne', Real.log_rpow ht₀]
  rw [hL]
  ring

private theorem exponential_scaled_tail {l δ : ℝ} (hδ : 0 < δ) :
    (fun t : ℝ => Real.exp (-δ / t) / t ^ l) =O[𝓝[>] 0] (fun t => t ^ 3) := by
  have H := (isLittleO_exp_neg_mul_rpow_atTop hδ (-(l + 3))).isBigO.comp_tendsto
    tendsto_inv_nhdsGT_zero
  obtain ⟨C, _, hC⟩ := H.exists_pos
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.bound, self_mem_nhdsWithin] with t ht hpos
  have hp : 0 < t := hpos
  change ‖Real.exp (-δ * t⁻¹)‖ ≤ C * ‖(t⁻¹) ^ (-(l + 3))‖ at ht
  rw [Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv,
    Real.rpow_add hp, show t ^ (3 : ℝ) = t ^ (3 : ℕ) by norm_num,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at ht
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (Real.rpow_pos_of_pos hp _), div_eq_mul_inv]
  exact ht.trans_eq (by ring)

private theorem scaled_log_with_tail {Z f : ℝ → ℝ} {l z a b δ K : ℝ} (hz : 0 < z)
    (hδ : 0 < δ)
    (h : (fun t => f t - (z + t * a + t ^ 2 * b)) =O[𝓝[>] 0] fun t => t ^ 3)
    (htail : ∀ᶠ t in 𝓝[>] (0 : ℝ), |Z t - t ^ l * f t| ≤ K * Real.exp (-δ / t)) :
    DriftExpansion (fun t => Real.log (Z t)) l (Real.log z)
      (a / z) (b / z - (a / z) ^ 2 / 2) := by
  apply scaled_log_expansion hz
  have he : (fun t => Z t / t ^ l - f t) =O[𝓝[>] 0] (fun t => Real.exp (-δ / t) / t ^ l) := by
    refine IsBigO.of_bound K ?_
    filter_upwards [htail, self_mem_nhdsWithin] with t ht hp
    have hp' : 0 < t := hp
    have htPow : 0 < t ^ l := Real.rpow_pos_of_pos hp' _
    change ‖Z t / t ^ l - f t‖ ≤ K * ‖Real.exp (-δ / t) / t ^ l‖
    rw [show Z t / t ^ l - f t = (Z t - t ^ l * f t) / t ^ l by field_simp,
      Real.norm_eq_abs, abs_div, abs_of_pos htPow, Real.norm_of_nonneg (by positivity)]
    exact (div_le_div_of_nonneg_right ht htPow.le).trans_eq (by ring)
  exact ((he.trans (exponential_scaled_tail hδ)).add h).congr_left (fun t => by ring)

private theorem log_coefficient_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y g : Ω → ℝ) {B : ℝ}
    (hgi : Integrable g μ) (hgi₂ : Integrable (fun x => g x ^ 2) μ)
    (hgm : (∫ x, g x ∂μ) ≤ B) (hgm₂ : (∫ x, g x ^ 2 ∂μ) ≤ B ^ 2)
    (hX : ∀ᵐ x ∂μ, ‖X x‖ ≤ g x) (hY : ∀ᵐ x ∂μ, ‖Y x‖ ≤ g x)
    (hXi : Integrable X μ) (hYi : Integrable Y μ) :
    |∫ x, X x ∂μ| +
      |(∫ x, Y x + X x ^ 2 / 2 ∂μ) - (∫ x, X x ∂μ) ^ 2 / 2| ≤ 2 * B + B ^ 2 := by
  have hxa := (norm_integral_le_of_norm_le hgi hX).trans hgm
  have hya := (norm_integral_le_of_norm_le hgi hY).trans hgm
  have hdom : ∀ᵐ x ∂μ, ‖X x ^ 2‖ ≤ g x ^ 2 := hX.mono fun x he => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) he 2
  have hx₂i := hgi₂.mono' (hXi.aestronglyMeasurable.pow 2) hdom
  have hx₂ := (norm_integral_le_of_norm_le hgi₂ hdom).trans hgm₂
  have hxs : |(∫ x, X x ∂μ) ^ 2| ≤ B ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
  have hZ : (∫ x, Y x + X x ^ 2 / 2 ∂μ) =
      (∫ x, Y x ∂μ) + (∫ x, X x ^ 2 ∂μ) / 2 := by
    simpa only [Pi.pow_apply, integral_div] using integral_add hYi (hx₂i.div_const 2)
  rw [hZ]
  have hsub (u v : ℝ) : |u - v| ≤ |u| + |v| := by
    simp only [← Real.norm_eq_abs]
    exact norm_sub_le u v
  have h₂ : |(∫ x, X x ^ 2 ∂μ) / 2| ≤ B ^ 2 / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right hx₂ (by norm_num)
  have h₃ : |(∫ x, X x ∂μ) ^ 2 / 2| ≤ B ^ 2 / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right hxs (by norm_num)
  have h₄ : |(∫ x, Y x ∂μ) + (∫ x, X x ^ 2 ∂μ) / 2| ≤ B + B ^ 2 / 2 :=
    (abs_add_le _ _).trans (add_le_add hya h₂)
  exact (add_le_add hxa ((hsub _ _).trans (add_le_add h₄ h₃))).trans_eq (by ring)

private theorem pin_size {s d : ℕ} [NeZero s] :
    (Fintype.card ({x : Site s s // x ≠ 0} × Fin d) : ℝ) ≤ (d : ℝ) * (s : ℝ) ^ 2 := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ), ← Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  simp [Site, pow_two]

private theorem moment_at_pin (d r : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ (S : Matrix ({x : Site s s // x ≠ 0} × Fin d)
          ({x : Site s s // x ≠ 0} × Fin d) ℝ),
        S.PosSemidef → (∀ x, S x x ≤ C₀ * (s : ℝ) ^ 4) →
        Integrable (fun z => (1 + ‖z‖) ^ r) (multivariateGaussian 0 S) ∧
        (∫ z, (1 + ‖z‖) ^ r ∂multivariateGaussian 0 S) ≤ B * (s : ℝ) ^ (4 * r) := by
  obtain ⟨B, hB, hmoment⟩ := Bg.GaussianPolynomialMoment.proof r
  refine ⟨B * (1 + (d : ℝ)) ^ r * (1 + Real.sqrt C₀) ^ r, by positivity, ?_⟩
  intro s _ hs S hS hdiag
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hs2 : 1 ≤ (s : ℝ) ^ 2 := one_le_pow₀ hs'
  have hcard := pin_size (s := s) (d := d)
  have hc : 1 + (Fintype.card ({x : Site s s // x ≠ 0} × Fin d) : ℝ) ≤
      (1 + (d : ℝ)) * (s : ℝ) ^ 2 := by linarith
  have hσ : Real.sqrt (C₀ * (s : ℝ) ^ 4) = Real.sqrt C₀ * (s : ℝ) ^ 2 := by
    rw [show (s : ℝ) ^ 4 = ((s : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_mul hC₀.le, Real.sqrt_sq (sq_nonneg _)]
  have hv : 1 + Real.sqrt (C₀ * (s : ℝ) ^ 4) ≤
      (1 + Real.sqrt C₀) * (s : ℝ) ^ 2 := by rw [hσ]; linarith
  obtain ⟨hi, hm⟩ := hmoment S (C₀ * (s : ℝ) ^ 4) hS (by positivity) hdiag
  refine ⟨hi, hm.trans ?_⟩
  calc
    _ ≤ B * (((1 + (d : ℝ)) * (s : ℝ) ^ 2) ^ r) *
        (((1 + Real.sqrt C₀) * (s : ℝ) ^ 2) ^ r) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc r) hB.le)
        (pow_le_pow_left₀ (by positivity) hv r) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow, show 4 * r = 2 * r + 2 * r by omega, pow_add, pow_mul]
      ring

theorem gaussian_log_coefficient_bound (d k : ℕ) {C₀ M : ℝ}
    (hC₀ : 0 < C₀) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ (S : Matrix ({x : Site s s // x ≠ 0} × Fin d) ({x : Site s s // x ≠ 0} × Fin d) ℝ),
        S.PosSemidef → (∀ x, S x x ≤ C₀ * (s : ℝ) ^ 4) →
        ∀ X Y : EuclideanSpace ℝ ({x : Site s s // x ≠ 0} × Fin d) → ℝ,
          let ν := multivariateGaussian 0 S
          Measurable X → Measurable Y →
          (∀ u, |X u| ≤ M * (s : ℝ) ^ 2 * (1 + ‖u‖) ^ k) →
          (∀ u, |Y u| ≤ M * (s : ℝ) ^ 2 * (1 + ‖u‖) ^ k) →
          |∫ x, X x ∂ν| + |(∫ x, Y x + X x ^ 2 / 2 ∂ν) - (∫ x, X x ∂ν) ^ 2 / 2| ≤
            C * (s : ℝ) ^ (2 * (2 + 4 * k)) := by
  obtain ⟨B₁, hB₁, hmoment₁⟩ := moment_at_pin d k C₀ hC₀
  obtain ⟨B₂, hB₂, hmoment₂⟩ := moment_at_pin d (2 * k) C₀ hC₀
  let B := max B₁ (Real.sqrt B₂)
  let D := M * B
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  have hD : 0 < D := mul_pos hM hB
  refine ⟨2 * D + D ^ 2, by positivity, ?_⟩
  intro s _ hs S hS hdiag X Y ν hX hY hXg hYg
  let W := (s : ℝ) ^ (2 + 4 * k)
  let m := M * (s : ℝ) ^ 2
  let ι := {x : Site s s // x ≠ 0} × Fin d
  let g := fun u : EuclideanSpace ℝ ι => m * (1 + ‖u‖) ^ k
  have hm : 0 ≤ m := by dsimp [m]; positivity
  obtain ⟨hi₁, hm₁⟩ := hmoment₁ s hs S hS hdiag
  obtain ⟨hi₂, hm₂⟩ := hmoment₂ s hs S hS hdiag
  have hg : Integrable g ν := hi₁.const_mul m
  have hg_eq (u : EuclideanSpace ℝ ι) : g u ^ 2 = m ^ 2 * (1 + ‖u‖) ^ (2 * k) := by
    simp only [g, mul_pow, ← pow_mul']
  have hg₂ : Integrable (fun u => g u ^ 2) ν := by simp_rw [hg_eq]; exact hi₂.const_mul _
  have h₁ : (∫ u, g u ∂ν) ≤ D * W := by
    rw [show (∫ u, g u ∂ν) = m * ∫ u, (1 + ‖u‖) ^ k ∂ν from integral_const_mul _ _]
    refine (mul_le_mul_of_nonneg_left hm₁ hm).trans ?_
    have hh := mul_le_mul_of_nonneg_right (le_max_left B₁ (Real.sqrt B₂))
      (pow_nonneg (by positivity : 0 ≤ (s : ℝ)) (4 * k))
    apply (mul_le_mul_of_nonneg_left hh hm).trans_eq
    dsimp [m, W, D, B]
    rw [pow_add]
    ring
  have h₂ : (∫ u, g u ^ 2 ∂ν) ≤ (D * W) ^ 2 := by
    simp_rw [hg_eq]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hm₂ (sq_nonneg _)).trans ?_
    have hh : B₂ ≤ B ^ 2 := by
      rw [← Real.sq_sqrt hB₂.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right B₁ _) 2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
      (sq_nonneg _)).trans_eq ?_
    dsimp [D, m, W]
    rw [pow_add, mul_pow, mul_pow, show 4 * (2 * k) = 4 * k * 2 by omega, pow_mul]
    ring
  have hXdom : ∀ᵐ u ∂ν, ‖X u‖ ≤ g u := ae_of_all _ (fun u => hXg u)
  have hYdom : ∀ᵐ u ∂ν, ‖Y u‖ ≤ g u := ae_of_all _ (fun u => hYg u)
  have hW : 1 ≤ W := one_le_pow₀ (by exact_mod_cast (show 1 ≤ s by omega))
  have hDW := log_coefficient_bound ν X Y g hg hg₂ h₁ h₂ hXdom hYdom
    (hg.mono' hX.aestronglyMeasurable hXdom) (hg.mono' hY.aestronglyMeasurable hYdom)
  refine hDW.trans ?_
  rw [pow_mul', ← show W = _ from rfl]
  have hW' : W ≤ W ^ 2 := le_self_pow₀ hW (by norm_num)
  calc
    2 * (D * W) + (D * W) ^ 2 = 2 * D * W + (D * W) ^ 2 := by ring
    _ ≤ 2 * D * W ^ 2 + (D * W) ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_left hW' (by positivity)) le_rfl
    _ = _ := by ring


theorem pinned_log_of_scaled_laplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : Sph n) (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (X Y : (ι → Bg.SpinTangent e) → ℝ) (Z f : ℝ → ℝ) {l M δ K : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (htail : ∀ᶠ t in 𝓝[>] (0 : ℝ), |Z t - t ^ l * f t| ≤ K * Real.exp (-δ / t)) :
    let H (u : ι → Bg.SpinTangent e) := (∑ x, ∑ y, A x y * inner ℝ (u x) (u y)) / 2
    let p := fun u => Real.exp (-H u)
    let z := ∫ u, p u
    let a := ∫ u, X u * p u
    let b := ∫ u, (Y u + X u ^ 2 / 2) * p u
    let P := A ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    let ν := Bg.gaussianCoords 0 P⁻¹
    0 < z → (fun t => f t - (M * z + t * (M * a) + t ^ 2 * (M * b))) =O[𝓝[>] 0]
      (fun t => t ^ 3) →
    DriftExpansion (fun t => Real.log (Z t)) l (Real.log (M * z))
      (∫ v, X (frameEquiv e v) ∂ν)
      ((∫ v, Y (frameEquiv e v) + X (frameEquiv e v) ^ 2 / 2 ∂ν) -
        (∫ v, X (frameEquiv e v) ∂ν) ^ 2 / 2) := by
  intro H p z a b P ν hz h
  have ha : a = z * ∫ v, X (frameEquiv e v) ∂ν := pinned_field_integral e A hA X
  have hb : b = z * ∫ v, Y (frameEquiv e v) + X (frameEquiv e v) ^ 2 / 2 ∂ν :=
    pinned_field_integral e A hA (fun v => Y v + X v ^ 2 / 2)
  have h₁ : M * a / (M * z) = ∫ v, X (frameEquiv e v) ∂ν := by
    rw [ha, ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos hM hz).ne']
  have h₂ : M * b / (M * z) = ∫ v, Y (frameEquiv e v) + X (frameEquiv e v) ^ 2 / 2 ∂ν := by
    rw [hb, ← mul_assoc, mul_div_cancel_left₀ _ (mul_pos hM hz).ne']
  exact h₁ ▸ h₂ ▸ scaled_log_with_tail (mul_pos hM hz) hδ h htail

end
end SigmaModel.DriftFinite
