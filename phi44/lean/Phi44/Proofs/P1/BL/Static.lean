module

public import Phi44.Proofs.P1.MobLim.SpinSpan
import Phi44.Proofs.P1.MobLim.Form
import Phi44.Proofs.P1.MobLim.Spin

/-!
# Sharp gradient inequalities from the static mobility

The two constants of Theorem E (paper lines 260–265) are related by the
orthogonal decomposition in (e.BLparts), lines 5021–5024.
-/

open Filter MeasureTheory
open scoped InnerProductSpace

namespace Phi44.Proofs.BL

variable {μ : Measure Field} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
public theorem graph_unique (hc : GradientClosable μ) {F : L2 μ} {V W : VecL2 μ}
    (hV : (F, V) ∈ gradGraph μ) (hW : (F, W) ∈ gradGraph μ) : V = W := by
  apply sub_eq_zero.mp
  apply hc
  have h := (gradGraph μ).sub_mem hV hW
  change (F - F, V - W) ∈ gradGraph μ at h
  rwa [sub_self] at h

private theorem norm_const (f : Ell2) : ‖Lp.const 2 μ f‖ = ‖f‖ := by
  rw [Lp.norm_const 2 μ _ (by norm_num : (2 : ENNReal) ≠ 0)]
  simp [measureReal_def]

private theorem mean_add_const (f : Ell2) (V : VecL2 μ) :
    meanGrad μ (Lp.const 2 μ f + V) = f + meanGrad μ V := by
  rw [meanGrad, integral_congr_ae (Lp.coeFn_add _ _)]
  change (∫ x, (Lp.const 2 μ f) x + V x ∂μ) = _
  rw [integral_add]
  · change meanGrad μ (Lp.const 2 μ f) + meanGrad μ V = _
    rw [MobLim.meanGrad_const]
  · exact (Lp.memLp _).integrable (by norm_num)
  · exact (Lp.memLp _).integrable (by norm_num)

private theorem decomposition (f : Ell2) (V : VecL2 μ) :
    let U := Lp.const 2 μ f + V
    ‖Lp.const 2 μ (meanGrad μ U) - Lp.const 2 μ f‖ = ‖meanGrad μ V‖ ∧
    centredField μ U = centredField μ V := by
  dsimp only
  have hAdd (x y : Ell2) : Lp.const 2 μ (x + y) = Lp.const 2 μ x + Lp.const 2 μ y :=
    (Lp.constₗ 2 μ ℝ).map_add x y
  constructor
  · rw [mean_add_const, hAdd, add_sub_cancel_left, norm_const]
  rw [centredField, centredField, mean_add_const, hAdd]
  abel

variable {C : ℝ} (hc : GradientClosable μ)
    (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)
    (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ)

include hc hC hspin in
public theorem projection_domain (F : L2 μ) :
    linearPart μ F ∈ gradDomain μ :=
  ⟨_, MobLim.spinGradient_graph hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F), rfl⟩

include hspin in
private theorem ratios_nonempty : (mobilityRatios μ).Nonempty := by
  let S := (hspin 0).toLp (fun ψ : Field => ψ 0)
  let W := Lp.const 2 μ (lp.single 2 0 1 : Ell2)
  have h := MobLim.spin_mem_gradGraph 0 (hspin 0)
  have hS : S ∈ spinSpan μ := (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨0, (hspin 0).coeFn_toLp⟩)
  have he : linearPart μ S = S := Submodule.starProjection_eq_self_iff.mpr hS
  have hn : ‖W‖ = 1 := by
    rw [show W = Lp.const 2 μ (lp.single 2 0 1 : Ell2) from rfl, norm_const,
      lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  refine ⟨_, S, W, W, h, he.symm ▸ h, ?_, rfl⟩
  exact norm_ne_zero_iff.mp (hn.symm ▸ one_ne_zero)

omit [IsProbabilityMeasure μ] in
private theorem ratios_bddBelow : BddBelow (mobilityRatios μ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, V, W, _, _, _, rfl⟩
  positivity

omit [IsProbabilityMeasure μ] in
public theorem gradient_project_le (hη : 0 < mobility μ) {F : L2 μ} {V W : VecL2 μ}
    (hV : (F, V) ∈ gradGraph μ) (hW : (linearPart μ F, W) ∈ gradGraph μ) :
    ‖W‖ ^ 2 ≤ (mobility μ)⁻¹ * ‖V‖ ^ 2 := by
  by_cases hn : W = 0
  · rw [hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have h := csInf_le (ratios_bddBelow (μ := μ)) ⟨F, V, W, hV, hW, hn, rfl⟩
  have h' := (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn))).mp h
  rwa [inv_mul_eq_div, le_div_iff₀ hη, mul_comm]

include hspin in
public theorem gradient_project_optimal {a : ℝ} (ha : a < (mobility μ)⁻¹) :
    ∃ F V W, (F, V) ∈ gradGraph μ ∧ (linearPart μ F, W) ∈ gradGraph μ ∧
      a * ‖V‖ ^ 2 < ‖W‖ ^ 2 := by
  by_contra! h
  have hb : ∀ r ∈ mobilityRatios μ, 1 ≤ a * r := by
    rintro _ ⟨F, V, W, hV, hW, hn, rfl⟩
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hn)), one_mul]
    exact h F V W hV hW
  obtain ⟨r, hr⟩ := ratios_nonempty hspin
  have ha₀ : 0 < a := by
    have hr₀ : 0 ≤ r := by
      obtain ⟨F, V, W, _, _, _, rfl⟩ := hr
      positivity
    by_contra! han
    have hh := mul_nonpos_of_nonpos_of_nonneg han hr₀
    linarith only [hb r hr, hh]
  have hη : a⁻¹ ≤ mobility μ := le_csInf ⟨r, hr⟩ (fun b hb' => by
    rw [inv_eq_one_div, div_le_iff₀ ha₀, mul_comm]
    exact hb b hb')
  exact ha.not_ge (by
    rw [← inv_inv a]
    exact (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr ha₀) hη) (inv_pos.mpr ha₀)).2 hη)

private theorem project_graph (F : L2 μ) :
    (linearPart μ F, Lp.const 2 μ
      (MobLim.spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F))) ∈
        gradGraph μ :=
  MobLim.spinGradient_graph hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F)

include hc hC hspin in
private theorem constant_gradient_test {G : L2 μ} {V : VecL2 μ} {a : ℝ}
    (hG : (G, V) ∈ gradGraph μ) (hperp : G ∈ (spinSpan μ).toSubmoduleᗮ)
    (h : ∀ F U W, (F, U) ∈ gradGraph μ → (linearPart μ F, W) ∈ gradGraph μ →
      ‖W‖ ^ 2 ≤ a * ‖U‖ ^ 2) (f : Ell2) :
    ‖f‖ ^ 2 ≤ a * (‖f + meanGrad μ V‖ ^ 2 + ‖centredField μ V‖ ^ 2) := by
  have hh : IsClosed {v : Ell2 | ‖v‖ ^ 2 ≤ a * (‖v + meanGrad μ V‖ ^ 2 + ‖centredField μ V‖ ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal ?_ hh (MobLim.spinGradient_dense hc hC hspin f)
  rintro _ ⟨S, rfl⟩
  have hS := MobLim.spinGradient_graph hc hC hspin S
  have hz : linearPart μ G = 0 := by
    exact (Submodule.eq_starProjection_of_mem_orthogonal
      ((spinSpan μ).toSubmodule.zero_mem) (show G - 0 ∈ (spinSpan μ).toSubmoduleᗮ by
        simpa only [sub_zero] using hperp))
  have hp : linearPart μ ((S : L2 μ) + G) = S := by
    rw [map_add, hz, add_zero]
    exact Submodule.starProjection_eq_self_iff.mpr S.property
  have ht := h _ _ _ ((gradGraph μ).add_mem hS hG) (hp.symm ▸ hS)
  rw [norm_const, MobLim.gradient_sq_split] at ht
  exact ht

include hc hC hspin in
public theorem centred_gradient_le (hη : 0 < mobility μ) (hη' : 1 < (mobility μ)⁻¹)
    {F : L2 μ} {V W : VecL2 μ} (hV : (F, V) ∈ gradGraph μ)
    (hW : (linearPart μ F, W) ∈ gradGraph μ) :
    ‖Lp.const 2 μ (meanGrad μ V) - W‖ ^ 2 ≤
      ((mobility μ)⁻¹ - 1) * ‖centredField μ V‖ ^ 2 := by
  let f := MobLim.spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F)
  have hW' : W = Lp.const 2 μ f := graph_unique hc hW (project_graph hc hC hspin F)
  let U := V - Lp.const 2 μ f
  have hU : (F - linearPart μ F, U) ∈ gradGraph μ :=
    (gradGraph μ).sub_mem hV (project_graph hc hC hspin F)
  have he : Lp.const 2 μ f + U = V := by dsimp only [U]; abel
  have hd := decomposition f U
  rw [he, ← hW'] at hd
  rw [hd.1, hd.2]
  let a := (mobility μ)⁻¹
  let k := a / (a - 1)
  have hk : 0 < k := div_pos (zero_lt_one.trans hη') (sub_pos.mpr hη')
  have hk' : 1 ≤ k := (le_div_iff₀ (sub_pos.mpr hη')).2 (by linarith only)
  let e := meanGrad μ U
  have ht := constant_gradient_test hc hC hspin hU
    ((spinSpan μ).toSubmodule.sub_starProjection_mem_orthogonal F)
    (fun _ _ _ => gradient_project_le hη) ((-k) • e)
  have hsum : (-k) • e + e = (-k + 1) • e := by
    rw [add_smul, one_smul]
  change ‖(-k) • e‖ ^ 2 ≤ a * (‖(-k) • e + e‖ ^ 2 + ‖centredField μ U‖ ^ 2) at ht
  rw [hsum, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (neg_nonpos.mpr hk.le), abs_of_nonpos (by linarith only [hk']), neg_neg] at ht
  have hka : k * (a - 1) = a := div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hη'))
  have hke : a * (k - 1) = k := by linarith only [hka]
  have hcoef : k ^ 2 - a * (-(-k + 1)) ^ 2 = k := by
    calc
      _ = k + (k - 1) * (k - a * (k - 1)) := by ring
      _ = k := by rw [hke, sub_self, mul_zero, add_zero]
  have hh : k * ‖e‖ ^ 2 ≤ a * ‖centredField μ U‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_add, ← mul_assoc a] at ht
    rw [← hcoef, sub_mul]
    linarith only [ht]
  apply (mul_le_mul_iff_of_pos_left hk).mp
  rwa [← mul_assoc, hka]

include hc hC hspin in
public theorem centred_gradient_optimal (hη' : 1 < (mobility μ)⁻¹) {c : ℝ}
    (hc' : c < (mobility μ)⁻¹ - 1) :
    ∃ F V W, (F, V) ∈ gradGraph μ ∧ (linearPart μ F, W) ∈ gradGraph μ ∧
      c * ‖centredField μ V‖ ^ 2 < ‖Lp.const 2 μ (meanGrad μ V) - W‖ ^ 2 := by
  by_contra! h
  let d := max c 0
  have hd : 0 ≤ d := le_max_right _ _
  have hd' : 1 + d < (mobility μ)⁻¹ := by
    have hlt : d < (mobility μ)⁻¹ - 1 := max_lt hc' (sub_pos.mpr hη')
    linarith only [hlt]
  obtain ⟨F, V, W, hV, hW, hbad⟩ := gradient_project_optimal hspin hd'
  let f := MobLim.spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F)
  have hW' : W = Lp.const 2 μ f := graph_unique hc hW (project_graph hc hC hspin F)
  let U := V - Lp.const 2 μ f
  have he : Lp.const 2 μ f + U = V := by dsimp only [U]; abel
  have hdec := decomposition f U
  rw [he, ← hW'] at hdec
  have hb : ‖meanGrad μ U‖ ^ 2 ≤ d * ‖centredField μ U‖ ^ 2 := by
    rw [← hdec.1, ← hdec.2]
    exact (h F V W hV hW).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hs := MobLim.gradient_sq_split f U
  rw [he] at hs
  rw [hW', norm_const, hs] at hbad
  let a := ‖f + meanGrad μ U‖
  let b := ‖meanGrad μ U‖
  let z := ‖centredField μ U‖
  have ht : ‖f‖ ≤ a + b := by
    simpa only [add_sub_cancel_right] using norm_sub_le (f + meanGrad μ U) (meanGrad μ U)
  have ht' := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hcross : 2 * a * b ≤ 2 * a * (Real.sqrt d * z) := by
    have hb' : b ≤ Real.sqrt d * z := by
      apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      rw [mul_pow, Real.sq_sqrt hd]
      exact hb
    exact mul_le_mul_of_nonneg_left hb' (mul_nonneg (by norm_num) (norm_nonneg _))
  have hsq := sq_nonneg (Real.sqrt d * a - z)
  have heq : (Real.sqrt d * a) ^ 2 = d * a ^ 2 := by rw [mul_pow, Real.sq_sqrt hd]
  rw [sub_sq, heq] at hsq
  change (1 + d) * (a ^ 2 + z ^ 2) < ‖f‖ ^ 2 at hbad
  change b ^ 2 ≤ d * z ^ 2 at hb
  nlinarith only [ht', hbad, hb, hcross, hsq]

end Phi44.Proofs.BL
