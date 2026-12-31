module

public import SigmaModel.Proofs.Stiff.Convexity.Spin
public import SigmaModel.Proofs.Stiff.Convexity.Blocks
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# `PoleCoreJets`: the derivatives of the logarithms of the area
P2:L2708–2714. The part without the area terms is the potential in the pole chart minus the
logarithms of the area of the truncated coordinates. A logarithm at one site has derivatives of
order at most eight bounded by a constant where the cutoff is the identity, and by a constant
times the power `τ^(-m)` elsewhere.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalConvexity Filter Set
open scoped Topology

namespace SigmaModel.PoleCoreJets

variable {d : ℕ} (χ : PassProfile (1/32) (1/16))

/-- The logarithm of the area at one site. -/
@[expose] noncomputable def siteArea (τ : ℝ) (a : Amb d) : ℝ :=
  Real.log (1 - ‖cutCoord χ τ a‖^2)

/-- The logarithm of the area at radius one, with the radius as the variable `sin p.1`. -/
private noncomputable def unitArea (p : ℝ × Amb d) : ℝ :=
  Real.log (1 - Real.sin p.1 ^ 2 * ‖cutCoord χ 1 p.2‖^2)

private theorem unitArea_contDiff : ContDiff ℝ (⊤ : ℕ∞) (unitArea (d := d) χ) := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Amb d => cutCoord χ 1 p.2) :=
    (cut_contDiff χ one_pos).comp contDiff_snd
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Amb d => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  refine (contDiff_const.sub ((hs.pow 2).mul (hc.norm_sq ℝ))).log fun p => ?_
  have h1 : ‖cutCoord χ 1 p.2‖ ≤ 1/16 := norm_cut_le χ one_pos p.2
  have h2 : ‖cutCoord χ 1 p.2‖^2 ≤ 1/256 := by
    nlinarith [norm_nonneg (cutCoord χ 1 p.2)]
  have h3 : Real.sin p.1 ^ 2 * ‖cutCoord χ 1 p.2‖^2 ≤ 1 * (1/256) :=
    mul_le_mul (Real.sin_sq_le_one _) h2 (sq_nonneg _) zero_le_one
  intro h
  linarith

private theorem slice_contDiff (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : Amb d => unitArea χ (s, y)) :=
  (unitArea_contDiff χ).comp (contDiff_const.prodMk contDiff_id)

private theorem slice_le (s : ℝ) (y : Amb d) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y : Amb d => unitArea χ (s, y)) y‖ ≤
      ‖iteratedFDeriv ℝ n (unitArea χ) (s, y)‖ := by
  set H : ℝ × Amb d → ℝ := fun q => unitArea χ ((s, 0) + q) with hH
  have hHs : ContDiff ℝ (⊤ : ℕ∞) H :=
    (unitArea_contDiff χ).comp (contDiff_const.add contDiff_id)
  have he : (fun y : Amb d => unitArea χ (s, y)) = H ∘ ContinuousLinearMap.inr ℝ ℝ (Amb d) := by
    funext w
    simp [hH]
  have hp : (s, (0 : Amb d)) + ContinuousLinearMap.inr ℝ ℝ (Amb d) y = (s, y) := by
    simp
  rw [he, (ContinuousLinearMap.inr ℝ ℝ (Amb d)).iteratedFDeriv_comp_right hHs y
    (i := n) (by exact_mod_cast le_top), hH, iteratedFDeriv_comp_add_left, hp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [Prod.norm_def]

private theorem slice_bound (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ n, 1 ≤ n → n ≤ 8 → ∀ s ∈ Icc 0 (Real.pi/2), ∀ y : Amb d,
      ‖iteratedFDeriv ℝ n (fun y : Amb d => unitArea χ (s, y)) y‖ ≤ Γ := by
  have hK : IsCompact (Icc 0 (Real.pi/2) ×ˢ Metric.closedBall (0 : Amb d) (1/8)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have h (n : ℕ) : ∃ C : ℝ, ∀ p ∈ Icc 0 (Real.pi/2) ×ˢ Metric.closedBall (0 : Amb d) (1/8),
      ‖iteratedFDeriv ℝ n (unitArea χ) p‖ ≤ C :=
    hK.exists_bound_of_continuousOn
      ((unitArea_contDiff χ).continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose C hC using h
  refine ⟨∑ n ∈ Finset.range 9, |C n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  intro n hn hn8 s hs y
  have hsum : |C n| ≤ ∑ n ∈ Finset.range 9, |C n| :=
    Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  by_cases hy : ‖y‖ ≤ 1/8
  · exact (slice_le χ s y n).trans ((hC n (s, y) ⟨hs, by simpa using hy⟩).trans
      ((le_abs_self _).trans hsum))
  · have he : (fun y : Amb d => unitArea χ (s, y)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      have h : ∀ᶠ w : Amb d in 𝓝 y, 1/8 < ‖w‖ :=
        (continuous_norm.tendsto y).eventually (Ioi_mem_nhds (lt_of_not_ge hy))
      filter_upwards [h] with w hw
      have h0 : cutCoord χ 1 w = 0 := cut_eq_zero χ one_pos (by linarith)
      simp [unitArea, h0]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    simpa using Finset.sum_nonneg (s := Finset.range 9) fun n _ => abs_nonneg (C n)

private theorem siteArea_eq {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    siteArea (d := d) χ τ = (fun y => unitArea χ (Real.arcsin τ, y)) ∘
      (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)) := by
  funext a
  have hn : ‖τ⁻¹ • a‖ / 1 = ‖a‖ / τ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, div_one, inv_mul_eq_div]
  have hc : cutCoord χ 1 (τ⁻¹ • a) = τ⁻¹ • cutCoord χ τ a := by
    unfold cutCoord
    rw [hn, smul_comm]
  have hsin : Real.sin (Real.arcsin τ) = τ := Real.sin_arcsin (by linarith) hτ1
  change siteArea χ τ a = unitArea χ (Real.arcsin τ, τ⁻¹ • a)
  unfold siteArea unitArea
  dsimp only
  rw [hc, hsin, norm_smul, norm_inv, Real.norm_of_nonneg hτ.le, mul_pow, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hτ.ne', one_pow, one_mul]

theorem siteArea_contDiff {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (siteArea (d := d) χ τ) := by
  rw [siteArea_eq χ hτ hτ1]
  exact (slice_contDiff χ _).comp (τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d)).contDiff

/-- The derivatives of the logarithm of the area at one site, with the loss from the cutoff. -/
theorem siteArea_jets (d : ℕ) (χ : PassProfile (1/32) (1/16)) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ n, 1 ≤ n → n ≤ 8 → ∀ a : Amb d,
      ‖iteratedFDeriv ℝ n (siteArea χ τ) a‖ ≤ Γ * (if τ/32 ≤ ‖a‖ then (τ^n)⁻¹ else 1) := by
  obtain ⟨Γ, hΓ, h⟩ := slice_bound d χ
  refine ⟨Γ, hΓ, fun τ hτ hτ1 n hn hn8 a => ?_⟩
  have hpi := Real.pi_pos
  split_ifs with ha
  · have hs : Real.arcsin τ ∈ Icc 0 (Real.pi/2) :=
      ⟨Real.arcsin_nonneg.mpr hτ.le, Real.arcsin_le_pi_div_two τ⟩
    set L : Amb d →L[ℝ] Amb d := τ⁻¹ • ContinuousLinearMap.id ℝ (Amb d) with hL
    have hLn : ‖L‖ ≤ τ⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hτ.le) fun w => ?_
      simp [hL, norm_smul, abs_of_pos hτ]
    rw [siteArea_eq χ hτ hτ1, ← hL, L.iteratedFDeriv_comp_right (slice_contDiff χ _) a
      (i := n) (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow]
    exact mul_le_mul (h n hn hn8 _ hs _) (pow_le_pow_left₀ (norm_nonneg _) hLn n)
      (by positivity) hΓ
  · have he : siteArea (d := d) χ τ =ᶠ[𝓝 a] fun y => unitArea χ (Real.pi/2, y) := by
      have h : ∀ᶠ w : Amb d in 𝓝 a, ‖w‖ < τ/32 :=
        (continuous_norm.tendsto a).eventually (Iio_mem_nhds (lt_of_not_ge ha))
      filter_upwards [h] with w hw
      have h1 : cutCoord χ 1 w = w := cut_eq_self χ one_pos (by linarith)
      simp [siteArea, unitArea, cut_eq_self χ hτ hw.le, h1]
    rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, mul_one]
    exact h n hn hn8 _ ⟨by positivity, le_rfl⟩ _

variable {X : Type} [Fintype X]

/-- The sum of the logarithms of the area of all sites. -/
@[expose] noncomputable def areaSum (τ : ℝ) (z : EuclidCoords X d) : ℝ :=
  ∑ x, siteArea χ τ (euclidSite z x)

theorem areaSum_contDiff {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ContDiff ℝ (⊤ : ℕ∞) (areaSum (d := d) (X := X) χ τ) :=
  ContDiff.sum fun x _ => (siteArea_contDiff χ hτ hτ1).comp (siteL x).contDiff

variable [DecidableEq X]

omit [Fintype X] in
private theorem siteL_single (x : X) (c : X × Fin d) :
    siteL x (Pi.single c (1 : ℝ)) =
      if c.1 = x then EuclideanSpace.single c.2 (1 : ℝ) else 0 := by
  ext a
  split_ifs with h
  · simp [siteL, Pi.single_apply, Prod.ext_iff, h]
  · simp [siteL, Prod.ext_iff, Ne.symm h]

private theorem areaSum_iterated {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (z : EuclidCoords X d)
    (n : ℕ) (c : Fin n → X × Fin d) :
    iteratedFDeriv ℝ n (areaSum χ τ) z (fun i => Pi.single (c i) 1) =
      ∑ x, iteratedFDeriv ℝ n (siteArea χ τ) (euclidSite z x)
        (fun i => if (c i).1 = x then EuclideanSpace.single (c i).2 (1 : ℝ) else 0) := by
  have hs (x : X) : ContDiff ℝ (n : ℕ∞) (siteArea (d := d) χ τ ∘ siteL x) :=
    ((siteArea_contDiff χ hτ hτ1).comp (siteL x).contDiff).of_le (by exact_mod_cast le_top)
  have he : areaSum (d := d) (X := X) χ τ = fun z => ∑ x, (siteArea χ τ ∘ siteL x) z := rfl
  rw [he, iteratedFDeriv_fun_sum_apply (fun x _ => (hs x).contDiffAt), _root_.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(siteL x).iteratedFDeriv_comp_right (siteArea_contDiff χ hτ hτ1) z (i := n)
    (by exact_mod_cast le_top), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [siteL_single]
  rfl

/-- Derivatives in coordinates of two different sites vanish. -/
theorem areaSum_iterated_mixed {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (z : EuclidCoords X d)
    {n : ℕ} (c : Fin n → X × Fin d) (i j : Fin n) (hij : (c i).1 ≠ (c j).1) :
    iteratedFDeriv ℝ n (areaSum χ τ) z (fun i => Pi.single (c i) 1) = 0 := by
  rw [areaSum_iterated χ hτ hτ1]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : (c i).1 = x
  · exact ContinuousMultilinearMap.map_coord_zero _ j
      (ite_eq_right fun h' => hij (h.trans h'.symm))
  · exact ContinuousMultilinearMap.map_coord_zero _ i (ite_eq_right h)

/-- Derivatives in coordinates of one site are those of the logarithm of that site. -/
theorem areaSum_iterated_site {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (z : EuclidCoords X d)
    {n : ℕ} (hn : 0 < n) (c : Fin n → X × Fin d) (x : X) (hc : ∀ i, (c i).1 = x) :
    |iteratedFDeriv ℝ n (areaSum χ τ) z (fun i => Pi.single (c i) 1)| ≤
      ‖iteratedFDeriv ℝ n (siteArea χ τ) (euclidSite z x)‖ := by
  rw [areaSum_iterated χ hτ hτ1, Finset.sum_eq_single x, ← Real.norm_eq_abs]
  · refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) fun i _ => ?_)
    simp [hc i]
  · intro y _ hy
    exact ContinuousMultilinearMap.map_coord_zero _ ⟨0, hn⟩
      (ite_eq_right fun h => hy ((hc _).symm.trans h).symm)
  · exact fun h => (h (Finset.mem_univ x)).elim

end SigmaModel.PoleCoreJets
