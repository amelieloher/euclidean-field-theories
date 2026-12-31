module

public import Phi44.Proofs.P1.MobLim.Slow
public import Phi44.Proofs.P1.MobLim.SpinSpan
import Phi44.Proofs.P1.MobLim.Form

/-!
# The static mobility and the slow-compression norm

The shifted spin energy and the two inequalities for the mobility infimum
(Theorem E, paper lines 5029–5031 and 5049–5053).
-/

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace Phi44.Proofs.MobLim

variable {μ : Measure Field} [IsProbabilityMeasure μ]
variable {C : ℝ} (hC : ∀ F V, (F, V) ∈ gradGraph μ → ‖meanGrad μ V‖ ≤ C * ‖F‖)

/-- The shifted gradient energy minimized over fluctuations at fixed deterministic gradient. -/
public theorem spinEnergy_isLeast {s : ℝ} (hs : 0 < s) (f : Ell2) :
    IsLeast {e : ℝ | ∃ (G : L2 μ) (W : VecL2 μ), (G, W) ∈ gradGraph μ ∧
        G ∈ (spinSpan μ).toSubmoduleᗮ ∧
        e = ‖Lp.const 2 μ f + W‖ ^ 2 + s * ‖G‖ ^ 2} ⟪f, spinEnergyInv hs hC f⟫_ℝ := by
  let y := spinEnergyInv hs hC f
  let r := slowResponseGraph hs hC (-y)
  obtain ⟨hr, hperp, hform⟩ := slowResponseGraph_spec hs hC (-y)
  refine slow_energy_isLeast hs.le hr hperp ?_ ?_
  · change f + meanGrad μ r.2 = y
    rw [show r = slowResponseGraph hs hC (-y) from rfl, ← slowCompression_apply, map_neg]
    have he := spinEnergyResponse_inv hs hC f
    rw [spinEnergyResponse_apply] at he
    rw [← he]
    abel
  · intro G W hW hG
    change ⟪centredField μ r.2, centredField μ W⟫_ℝ + s * ⟪r.1, G⟫_ℝ = -⟪y, meanGrad μ W⟫_ℝ
    simpa only [inner_neg_left] using hform G W hW hG

private theorem response_inner_self_nonneg {s : ℝ} (hs : 0 < s) (v : Ell2) :
    0 ≤ ⟪v, spinEnergyResponse hs hC v⟫_ℝ := by
  rw [spinEnergyResponse_apply, inner_add_right, real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (slowCompression_nonneg hs hC v)

private theorem response_symm {s : ℝ} (hs : 0 < s) (f g : Ell2) :
    ⟪f, spinEnergyResponse hs hC g⟫_ℝ = ⟪spinEnergyResponse hs hC f, g⟫_ℝ := by
  rw [spinEnergyResponse_apply, spinEnergyResponse_apply, inner_add_right, inner_add_left, slowCompression_symmetric]

private theorem inverse_quadratic_lower {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hbound : ‖spinEnergyResponse hs hC‖ ≤ L) (f : Ell2) :
    L⁻¹ * ‖f‖ ^ 2 ≤ ⟪f, spinEnergyInv hs hC f⟫_ℝ := by
  let A := spinEnergyResponse hs hC
  let y := spinEnergyInv hs hC f
  let z := L⁻¹ • f
  have hy : A y = f := spinEnergyResponse_inv hs hC f
  have hz : ⟪z, A z⟫_ℝ ≤ L * ‖z‖ ^ 2 := calc
    _ ≤ ‖z‖ * ‖A z‖ := real_inner_le_norm _ _
    _ ≤ ‖z‖ * (L * ‖z‖) :=
      mul_le_mul_of_nonneg_left ((A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring
  have he : L * ‖z‖ ^ 2 = L⁻¹ * ‖f‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
    field_simp
  have hfz : ⟪f, z⟫_ℝ = L⁻¹ * ‖f‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : 0 ≤ ⟪y - z, A (y - z)⟫_ℝ := response_inner_self_nonneg hC hs _
  have hsym : ⟪y, A z⟫_ℝ = ⟪f, z⟫_ℝ := by
    rw [response_symm, hy]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hy, hsym,
    real_inner_comm f y, real_inner_comm f z, hfz] at hpos
  rw [he] at hz
  change _ ≤ ⟪f, y⟫_ℝ
  linarith only [hpos, hz]

private theorem response_norm_le_of_inverse_lower {s a : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hlower : ∀ f : Ell2, a * ‖f‖ ^ 2 ≤ ⟪f, spinEnergyInv hs hC f⟫_ℝ) :
    ‖spinEnergyResponse hs hC‖ ≤ a⁻¹ := by
  let A := spinEnergyResponse hs hC
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 ha.le)
  intro x
  have hh := hlower (A x)
  change a * ‖A x‖ ^ 2 ≤ ⟪A x, spinEnergyInv hs hC (spinEnergyResponse hs hC x)⟫_ℝ at hh
  rw [spinEnergyInv_response] at hh
  by_cases hx : ‖A x‖ = 0
  · rw [hx]
    positivity
  have hh' : (a * ‖A x‖) * ‖A x‖ ≤ ‖x‖ * ‖A x‖ := by
    rw [mul_assoc, ← sq, mul_comm ‖x‖]
    exact hh.trans (real_inner_le_norm _ _)
  have he := (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))).mp hh'
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ ha).2 (by simpa only [mul_comm] using he)

variable (hc : GradientClosable μ) (hspin : ∀ x : Site, MemLp (fun ψ : Field => ψ x) 2 μ)

include hc hC hspin in
private theorem mobilityRatios_nonempty : (mobilityRatios μ).Nonempty := by
  let J := spinGradient hc hC hspin
  have hJ : ∃ U, J U ≠ 0 := by
    by_contra! hz
    have hsub : Set.range J ⊆ {0} := by
      rintro _ ⟨U, rfl⟩
      exact hz U
    let e : Ell2 := lp.single 2 0 1
    have he : e ∈ closure (Set.range J) := spinGradient_dense hc hC hspin e
    have hz' : e = 0 := closure_minimal hsub isClosed_singleton he
    have hnorm : ‖e‖ = 1 := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
    rw [hz', norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨U, hU⟩ := hJ
  let W := Lp.const 2 μ (J U)
  have hG := spinGradient_graph hc hC hspin U
  have he : linearPart μ (U : L2 μ) = U := Submodule.starProjection_eq_self_iff.mpr U.property
  have hW : W ≠ 0 := by
    intro hz
    have hh := congrArg (meanGrad μ) hz
    change meanGrad μ (Lp.const 2 μ (J U)) = meanGrad μ 0 at hh
    rw [meanGrad_const, ← (Lp.constₗ 2 μ ℝ).map_zero, Lp.constₗ_apply, meanGrad_const] at hh
    exact hU hh
  exact ⟨‖W‖ ^ 2 / ‖W‖ ^ 2, U, W, W, hG, he.symm ▸ hG, hW, rfl⟩

omit [IsProbabilityMeasure μ] in
private theorem mobilityRatios_bddBelow : BddBelow (mobilityRatios μ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨F, V, W, _, _, _, rfl⟩
  positivity

private theorem unshifted_lower {L : ℝ} (hL : 0 < L)
    (hupper : ∀ s (hs : 0 < s), ‖spinEnergyResponse hs hC‖ ≤ L) {F : L2 μ} {V : VecL2 μ}
    (hFV : (F, V) ∈ gradGraph μ) :
    L⁻¹ * ‖spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F)‖ ^ 2 ≤ ‖V‖ ^ 2 := by
  let J := spinGradient hc hC hspin
  let f := J ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F)
  let G := F - linearPart μ F
  let W := V - Lp.const 2 μ f
  obtain ⟨hGW, hG⟩ := gradient_split hc hC hspin hFV
  have hshift (s : ℝ) (hs : 0 < s) : L⁻¹ * ‖f‖ ^ 2 ≤ ‖V‖ ^ 2 + s * ‖G‖ ^ 2 := by
    have hh := (spinEnergy_isLeast hC hs f).2 ⟨G, W, hGW, hG, rfl⟩
    change ⟪f, spinEnergyInv hs hC f⟫_ℝ ≤ ‖Lp.const 2 μ f + W‖ ^ 2 + s * ‖G‖ ^ 2 at hh
    have he : Lp.const 2 μ f + W = V := by dsimp only [W]; abel
    rw [he] at hh
    exact (inverse_quadratic_lower hC hs hL (hupper s hs) f).trans hh
  have hlim : Tendsto (fun s : ℝ => ‖V‖ ^ 2 + s * ‖G‖ ^ 2) (𝓝[>] 0) (𝓝 (‖V‖ ^ 2)) := by
    have hh : Continuous (fun s : ℝ => ‖V‖ ^ 2 + s * ‖G‖ ^ 2) := by fun_prop
    have hh' := hh.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [zero_mul, add_zero] using hh'
  exact ge_of_tendsto hlim ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono hshift)

include hc hspin in
private theorem inverse_ge_mobility {s : ℝ} (hs : 0 < s) :
    ∀ f : Ell2, mobility μ * ‖f‖ ^ 2 ≤ ⟪f, spinEnergyInv hs hC f⟫_ℝ := by
  let J := spinGradient hc hC hspin
  have hd := spinGradient_dense hc hC hspin
  have hc' : IsClosed {f : Ell2 | mobility μ * ‖f‖ ^ 2 ≤ ⟪f, spinEnergyInv hs hC f⟫_ℝ} :=
    isClosed_le (continuous_const.mul (continuous_norm.pow 2))
      (continuous_id.inner (spinEnergyInv hs hC).continuous)
  suffices hh : Set.range J ⊆ {f : Ell2 | mobility μ * ‖f‖ ^ 2 ≤ ⟪f, spinEnergyInv hs hC f⟫_ℝ} by
    exact fun f => closure_minimal hh hc' (hd f)
  rintro _ ⟨U, rfl⟩
  let f := J U
  change mobility μ * ‖f‖ ^ 2 ≤ ⟪f, spinEnergyInv hs hC f⟫_ℝ
  obtain ⟨G, W, hGW, hG, he⟩ := (spinEnergy_isLeast hC hs f).1
  rw [he]
  by_cases hf : f = 0
  · simp only [hf, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    positivity
  let V := Lp.const 2 μ f + W
  let F : L2 μ := U + G
  have hFV : (F, V) ∈ gradGraph μ := (gradGraph μ).add_mem (spinGradient_graph hc hC hspin U) hGW
  have hproj : linearPart μ F = U := by
    change linearPart μ ((U : L2 μ) + G) = U
    rw [map_add, linearPart, Submodule.starProjection_eq_self_iff.mpr U.property,
      ((spinSpan μ).toSubmodule.starProjection_apply_eq_zero_iff).mpr hG, add_zero]
  have hnorm : ‖Lp.const 2 μ f‖ = ‖f‖ := by
    rw [Lp.norm_const 2 μ f (by norm_num)]
    simp [measureReal_def]
  have hf' : Lp.const 2 μ f ≠ 0 := by
    intro h
    apply hf
    apply norm_eq_zero.mp
    rwa [h, norm_zero, eq_comm] at hnorm
  have hratio : ‖V‖ ^ 2 / ‖f‖ ^ 2 ∈ mobilityRatios μ := by
    refine ⟨F, V, Lp.const 2 μ f, hFV, ?_, hf', by rw [hnorm]⟩
    rw [hproj]
    exact spinGradient_graph hc hC hspin U
  exact ((le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf))).mp
    (csInf_le mobilityRatios_bddBelow hratio)).trans
      (le_add_of_nonneg_right (mul_nonneg hs.le (sq_nonneg _)))

include hc hspin in
/-- The static infimum is the reciprocal of the supremum of the shifted spin-energy
response norms. This uses the best constant in both directions. -/
public theorem mobility_eq_inv_of_response_norm_lub {L : ℝ} (hL : 0 < L)
    (hLUB : IsLUB (Set.range fun s : Set.Ioi (0 : ℝ) => ‖spinEnergyResponse s.property hC‖) L) :
    mobility μ = L⁻¹ := by
  have hlow : L⁻¹ ≤ mobility μ := by
    apply le_csInf (mobilityRatios_nonempty hC hc hspin)
    rintro a ⟨F, V, W, hFV, hFW, hW, rfl⟩
    apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hW))).2
    let f := spinGradient hc hC hspin ((spinSpan μ).toSubmodule.orthogonalProjectionOnto F)
    have hW' : (linearPart μ F, Lp.const 2 μ f) ∈ gradGraph μ :=
      spinGradient_graph hc hC hspin _
    have he : W = Lp.const 2 μ f := by
      apply sub_eq_zero.mp
      apply hc
      have hh := (gradGraph μ).sub_mem hFW hW'
      change (linearPart μ F - linearPart μ F, W - Lp.const 2 μ f) ∈ gradGraph μ at hh
      rwa [sub_self] at hh
    rw [he, Lp.norm_const 2 μ f (by norm_num)]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one]
    exact unshifted_lower hC hc hspin hL (fun s hs => hLUB.1 ⟨⟨s, hs⟩, rfl⟩) hFV
  apply le_antisymm _ hlow
  have hpos : 0 < mobility μ := (inv_pos.mpr hL).trans_le hlow
  have hL' : L ≤ (mobility μ)⁻¹ := by
    apply hLUB.2
    rintro _ ⟨s, rfl⟩
    exact response_norm_le_of_inverse_lower hC s.property hpos
      (inverse_ge_mobility hC hc hspin s.property)
  simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hpos) hL).2 hL'

end Phi44.Proofs.MobLim
