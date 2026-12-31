module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Taylor remainder in the variance increment

For (2.5), the normalized noise increment is considered under its fixed law. The derivative
need only vary continuously on each fixed direction in the time variable.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} {b : Filter ι} {c : ι → ℝ} {U : ι → E → ℝ}
variable {D : ι → E → E →L[ℝ] ℝ}

private theorem taylorBound (F : E → ℝ) (N : E → E →L[ℝ] ℝ) (x z : E) (a e : ℝ)
    (ha : 0 < a) (hF : ∀ y, HasFDerivAt F (N y) y)
    (hN : ∀ θ ∈ Ico (0 : ℝ) 1, ‖N (x + θ • (a • z)) - N x‖ ≤ e) :
    ‖(F (x + a • z) - F x) / a - N x z‖ ≤ e * ‖z‖ := by
  let G (θ : ℝ) := F (x + θ • (a • z)) - θ * N x (a • z)
  have hG (θ : ℝ) : HasDerivAt G
      ((N (x + θ • (a • z)) - N x) (a • z)) θ := by
    have hline : HasDerivAt (fun s : ℝ => x + s • (a • z)) (a • z) θ := by
      simpa only [one_smul] using ((hasDerivAt_id' θ).smul_const (a • z)).const_add x
    simpa only [G, Function.comp_def, Pi.sub_def, sub_apply, one_mul] using
      ((hF _).comp_hasDerivAt θ hline).sub ((hasDerivAt_id' θ).mul_const (N x (a • z)))
  have hb : ‖G 1 - G 0‖ ≤ e * ‖a • z‖ :=
    norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun θ _ => (hG θ).hasDerivWithinAt)
      (fun θ hθ => ((N (x + θ • (a • z)) - N x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hN θ hθ) (norm_nonneg _)))
  have hGdiff : G 1 - G 0 = a * ((F (x + a • z) - F x) / a - N x z) := by
    simp only [G, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero, map_smul,
      smul_eq_mul]
    field_simp
    ring
  rw [hGdiff, norm_mul, norm_smul, Real.norm_of_nonneg ha.le,
    ← mul_left_comm] at hb
  exact le_of_mul_le_mul_left hb ha

private theorem taylorLimit (x z : E) (N : E →L[ℝ] ℝ) (hc : Tendsto c b (𝓝 0))
    (hpos : ∀ᶠ i in b, 0 < c i)
    (hU : ∀ᶠ i in b, ∀ y, HasFDerivAt (U i) (D i y) y)
    (hnear : ∀ e > 0, ∃ δ > 0, ∀ᶠ i in b, ∀ y, ‖y - x‖ < δ → ‖D i y - D i x‖ ≤ e)
    (hdir : Tendsto (fun i => D i x z) b (𝓝 (N z))) :
    Tendsto (fun i => (U i (x + c i • z) - U i x) / c i - N z) b (𝓝 0) := by
  have hlim : Tendsto (fun i => (U i (x + c i • z) - U i x) / c i - D i x z) b (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let e := ε / (‖z‖ + 1)
    have he : 0 < e := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hloc⟩ := hnear e he
    have hsmall : ∀ᶠ i in b, ‖c i • z‖ < δ := by
      have ht : Tendsto (fun i => ‖c i • z‖) b (𝓝 0) := by
        simpa only [zero_smul, norm_zero] using (hc.smul (tendsto_const_nhds (x := z))).norm
      exact ht.eventually_lt_const hδ
    filter_upwards [hpos, hU, hloc, hsmall] with i hi hUi hNi hsi
    rw [dist_zero_right]
    refine (taylorBound (U i) (D i) x z (c i) e hi hUi (fun θ hθ => hNi _ ?_)).trans_lt ?_
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2.le).trans_lt hsi
    · exact (mul_lt_mul_of_pos_left (lt_add_one ‖z‖) he).trans_eq
        (div_mul_cancel₀ _ (by positivity))
  convert hlim.add (hdir.sub (tendsto_const_nhds (x := N z))) using 1
  · ext i
    ring
  · simp only [sub_self, add_zero]

/-- For uniformly Lipschitz `U_i` with derivatives `D_i` equicontinuous in height at `x` and
`D_i(x) z → N(x) z`, the error `(U_i(x + c_i z) - U_i(x))/c_i - N(x) z` tends to zero in `L²`
of any law of `(x, z)` with `E‖z‖² < ∞`, as the positive scales `c_i` tend to zero. -/
public theorem lintegral_taylor_sq_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [b.IsCountablyGenerated]
    (X Z : Ω → E) (N : E → E →L[ℝ] ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hc : Tendsto c b (𝓝 0)) (hpos : ∀ᶠ i in b, 0 < c i)
    (hU : ∀ᶠ i in b, ∀ y, HasFDerivAt (U i) (D i y) y)
    (hLip : ∀ᶠ i in b, ∀ x y, ‖U i y - U i x‖ ≤ K * ‖y - x‖)
    (hN : ∀ᵐ ω ∂μ, ‖N (X ω)‖ ≤ K)
    (hnear : ∀ᵐ ω ∂μ, ∀ e > 0, ∃ δ > 0, ∀ᶠ i in b,
      ∀ y, ‖y - X ω‖ < δ → ‖D i y - D i (X ω)‖ ≤ e)
    (hdir : ∀ᵐ ω ∂μ, Tendsto (fun i => D i (X ω) (Z ω)) b (𝓝 (N (X ω) (Z ω))))
    (hm : ∀ᶠ i in b, AEMeasurable
      (fun ω => (U i (X ω + c i • Z ω) - U i (X ω)) / c i - N (X ω) (Z ω)) μ)
    (hZ : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂μ < ⊤) :
    Tendsto (fun i => ∫⁻ ω,
      ‖(U i (X ω + c i • Z ω) - U i (X ω)) / c i - N (X ω) (Z ω)‖ₑ ^ 2 ∂μ)
      b (𝓝 0) := by
  let B (ω : Ω) := (ENNReal.ofReal (K + K)) ^ 2 * ‖Z ω‖ₑ ^ 2
  have hB : ∫⁻ ω, B ω ∂μ ≠ ⊤ := by
    rw [show (fun ω => B ω) = (fun ω => ENNReal.ofReal (K + K) ^ 2 * ‖Z ω‖ₑ ^ 2)
      from rfl, lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp) hZ.ne
  have hzero : (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂μ) = 0 := lintegral_zero
  rw [← hzero]
  refine tendsto_lintegral_filter_of_dominated_convergence' B ?_ ?_ hB ?_
  · filter_upwards [hm] with i hi
    exact hi.enorm.pow_const _
  · filter_upwards [hLip, hpos] with i hi hp
    filter_upwards [hN] with ω hn
    have hle : ‖(U i (X ω + c i • Z ω) - U i (X ω)) / c i‖ ≤ K * ‖Z ω‖ := by
      rw [norm_div, Real.norm_of_nonneg hp.le, div_le_iff₀ hp]
      simpa only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp.le, mul_left_comm,
        mul_comm (c i), ← mul_assoc] using hi (X ω) (X ω + c i • Z ω)
    have htotal : ‖(U i (X ω + c i • Z ω) - U i (X ω)) / c i - N (X ω) (Z ω)‖ ≤
        (K + K) * ‖Z ω‖ := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add hle
        (((N (X ω)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))))
    dsimp only [B]
    rw [← mul_pow, ← ofReal_norm (Z ω), ← ENNReal.ofReal_mul (add_nonneg hK hK), ← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal htotal) _
  · filter_upwards [hnear, hdir] with ω hω hδ
    have ht := ((taylorLimit (X ω) (Z ω) (N (X ω)) hc hpos hU hω hδ).norm.pow 2)
    simpa only [Function.comp_def, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      ENNReal.ofReal_zero, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using
      (ENNReal.continuous_ofReal.tendsto _).comp ht

end KPZ.HelfferSjostrand.Energy
