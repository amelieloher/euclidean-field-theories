module

public import YMFlow.M456.Proofs.MovingMoments.CovDeriv
public import YMFlow.M456.Proofs.MovingMoments.Quad
public import YMFlow.M456.Proofs.MovingMoments.Prob
public import YMFlow.Lib.Haar.Haar05

/-!
# l.movingmoments: the energy of the field `𝖵` (13:270-274)

For `𝖵 = Vf α^{-1/2} z r F`, `F = torusF z r f` the field of `ℤ⁴` placed in the cube `Y_r` around `z`, the
integrand of Bochner's formula (x.hsform) `|∇𝖵|² + Hess H(𝖵,𝖵) + (N²/2)|𝖵|²` is continuous, hence
integrable, and its mean is at most `Σ_{e,e'} k(e,e')⟨f_e, f_{e'}⟩ + Λ²δ + (D(1+r)² + N²/2)α⁻¹Λ²`, where
`Λ ≥ Σ_e |f_e|`, `δ` bounds the `L²` norms of the blocks of `α⁻¹ Hess H(U^♮) - k` ((e.rootmatrix) with the
matrix of `cgm_m = Hess H_m`, p.composed), and `D` is the constant of `|∇𝖵|²` (`CovDeriv`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.Haar

variable {N : ℕ} {L : ℕ+}

/-- The components of `𝖵` are smooth. -/
theorem isSmooth_Vf_cmp (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (a : HS.VecIdx (Link (Torus L)) N) :
    HS.IsSmooth (fun U => inner ℝ (Vf c z R F U a.1) (lieBasis N a.2)) := by
  have e : (fun U => inner ℝ (Vf c z R F U a.1) (lieBasis N a.2)) =
      fun U => c * inner ℝ (adSU (torusTreeGauge z R U a.1.1)⁻¹ (F a.1)) (lieBasis N a.2) := by
    funext U
    simp only [Vf, real_inner_smul_left]
  rw [e]
  exact isSmooth_mul (isSmooth_const c) (isSmooth_adTree z R a.1.1 (F a.1) (lieBasis N a.2))

/-- `|𝖵|² = c² Σ_e |F_e|²`. -/
theorem vNormSq_Vf (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) : HS.vNormSq (Vf c z R F U) = c ^ 2 * ∑ e, ‖F e‖ ^ 2 := by
  unfold HS.vNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [norm_Vf, mul_pow, sq_abs]

/-- The integrand of Bochner's formula at `𝖵` is continuous. -/
theorem continuous_bochner {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H) (c : ℝ)
    (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N)) :
    Continuous (fun U => M2.HSForm.covDerivSq (Vf c z R F) U + HS.vHess H U (Vf c z R F U) +
      (N : ℝ) ^ 2 / 2 * HS.vNormSq (Vf c z R F U)) := by
  have hX : ∀ a, HS.IsSmooth (xc (Vf c z R F) a) := fun a => isSmooth_Vf_cmp c z R F a
  have h1 := continuous_covDerivSq hX
  have h2 : Continuous (fun U => HS.vHess H U (Vf c z R F U)) := by
    have e : (fun U => HS.vHess H U (Vf c z R F U)) = fun U => ∑ a, ∑ b,
        xc (Vf c z R F) a U * xc (Vf c z R F) b U * vD (vD H b) a U :=
      funext fun U => vHess_frame hH U
    rw [e]
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((IsSmooth.continuous (hX a)).mul (IsSmooth.continuous (hX b))).mul (continuous_vD (isSmooth_vD hH b) a)
  have h3 : Continuous (fun U => (N : ℝ) ^ 2 / 2 * HS.vNormSq (Vf c z R F U)) := by
    simp only [vNormSq_Vf]
    exact continuous_const
  exact (h1.add h2).add h3

/-- `Σ_t |F_t|² = Σ_{e ∈ Y_r} |f_e|² ≤ Λ²`. -/
theorem sum_sq_torusF_le (z : Pt (Torus L)) {r : ℕ} (hr : 2 * r < (L : ℕ)) (f : Field ℤ (Lie N))
    {Λ : ℝ} (hΛ : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ ≤ Λ) : ∑ t, ‖torusF z r f t‖ ^ 2 ≤ Λ ^ 2 := by
  rw [sum_torus_eq_box z hr (fun t => ‖torusF z r f t‖ ^ 2) fun t ht => by
    rw [torusF_eq_zero z r f t ht, norm_zero, sq, mul_zero]]
  rw [Finset.sum_congr rfl fun e he => by rw [torusF_linkAt z hr f (YMFlow.Lib.Misc.mem_boxLinks.mp he)]]
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => norm_nonneg _).trans ?_
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => norm_nonneg _) hΛ 2

/-- The pointwise bound of the integrand of Bochner's formula (13:270-274). -/
theorem bochner_le {H : Field (Torus L) (SU N) → ℝ} (hN : 0 < N) (hH : HS.IsSmooth H) (hG : GaugeInv H)
    {Mq : Field (Torus L) (SU N) → Field (Torus L) (Lie N) → ℝ} (hM : ∀ V B, Mq V B = HS.vHess H V B)
    {α : ℝ} (hα : 0 < α) (z : Pt (Torus L)) {r : ℕ} (hr : 2 * r < (L : ℕ)) (k : Link ℤ → Link ℤ → ℝ)
    (f : Field ℤ (Lie N)) {Λ : ℝ} (hΛ : ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ ≤ Λ) (U : Field (Torus L) (SU N)) :
    M2.HSForm.covDerivSq (Vf (Real.sqrt α)⁻¹ z r (torusF z r f)) U +
        HS.vHess H U (Vf (Real.sqrt α)⁻¹ z r (torusF z r f) U) +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (Vf (Real.sqrt α)⁻¹ z r (torusF z r f) U) ≤
      ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, k e e' * inner ℝ (f e) (f e') +
        ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, ∑ e' ∈ YMFlow.Lib.Misc.boxLinks r, ‖f e‖ * ‖f e'‖ *
          matOpNorm (blockOf (α⁻¹ • formMat (Mq (rootedField z r U))) (linkAt z e) (linkAt z e') -
            k e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) +
        (cdC N * (1 + r) ^ 2 + (N : ℝ) ^ 2 / 2) * α⁻¹ * Λ ^ 2 := by
  set c := (Real.sqrt α)⁻¹
  set F := torusF z r f
  have hc2 : c ^ 2 = α⁻¹ := by rw [inv_pow, Real.sq_sqrt hα.le]
  have hS := sum_sq_torusF_le z hr f hΛ
  have hS0 : 0 ≤ ∑ t, ‖F t‖ ^ 2 := Finset.sum_nonneg fun t _ => sq_nonneg _
  have hai : 0 ≤ α⁻¹ := (inv_pos.mpr hα).le
  have h1 := covDerivSq_Vf_le hN c z r F U
  have h3 := vNormSq_Vf c z r F U
  have h2 : HS.vHess H U (Vf c z r F U) = ∑ a, ∑ b, cmp F a * cmp F b *
      (α⁻¹ • formMat (Mq (rootedField z r U))) a b := by
    rw [vHess_Vf_eq hH hG c z r F U, hc2]
    have : (fun B => HS.vHess H (rootedField z r U) B) = Mq (rootedField z r U) :=
      funext fun B => (hM _ B).symm
    rw [this]
  have h4 := abs_quad_box_sub_le z hr (α⁻¹ • formMat (Mq (rootedField z r U))) k f
  rw [← h2] at h4
  have h5 := (abs_le.mp h4).2
  rw [hc2] at h1 h3
  have hcd := cdC_nonneg (N := N)
  have h6 : cdC N * α⁻¹ * (1 + r) ^ 2 * ∑ t, ‖F t‖ ^ 2 ≤ cdC N * (1 + r) ^ 2 * α⁻¹ * Λ ^ 2 := by
    rw [show cdC N * α⁻¹ * (1 + r) ^ 2 * ∑ t, ‖F t‖ ^ 2 = cdC N * (1 + r) ^ 2 * α⁻¹ * ∑ t, ‖F t‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  have h7 : (N : ℝ) ^ 2 / 2 * (α⁻¹ * ∑ t, ‖F t‖ ^ 2) ≤ (N : ℝ) ^ 2 / 2 * α⁻¹ * Λ ^ 2 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  rw [h3]
  nlinarith

end YMFlow.M456.Proofs.MovingMoments
