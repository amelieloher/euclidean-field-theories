module

public import Phi44.Statements.S7.WeightRenewal
public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.Foundations.S7.CapacityNormalization
public import Phi44.Statements.S7.ReferenceInequalities
public import Phi44.Proofs.S7.Capacity.SlabOscillation
public import Phi44.Proofs.S7.Capacity.EnergyData
import Phi44.Proofs.S7.Capacity.RenewalLower
import Phi44.Proofs.S7.Capacity.NearExtension
import Phi44.Proofs.S7.Capacity.Sobolev
import Phi44.Proofs.S7.Capacity.Matrix
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-!
# Lower curvature renewal at the thresholds

Combine the energy comparison and the slab bound in the order
of constants of paper lines 1126–1158.
-/

open Filter Matrix Finset
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem capacity_lower_eventually_pos :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem capacity_eventually_Ioo {u : ℝ} (hu : 0 < u) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo 0 u :=
  mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨u, hu, Set.Subset.rfl⟩

private theorem capacity_lower_zero_curvature {N : ℕ} [NeZero N] (γ δ Λ ϱ : ℝ) :
    CurvatureBounds γ δ Λ ϱ (0 : Matrix (TorusSite N) (TorusSite N) ℝ) 0 := by
  have hw : weightedLaplacian ϱ (0 : TorusField N) = 0 := by
    ext x y
    simp [weightedLaplacian]
  have hdiag : Matrix.diagonal (0 : TorusField N) = 0 := by
    ext x y
    simp [Matrix.diagonal]
  constructor
  · intro f
    simp only [hw, hdiag, smul_zero, add_zero, zero_mulVec, dotProduct_zero, le_refl]
  · intro x y
    simp [env]

/-- Lower half of curvature renewal, along with invertibility and the
block-mean estimate needed for the column comparison. -/
public theorem capacity_lower_bound_of (hCo : CoercivityWithMultiplier.Stmt)
    (hΔ : BoundsAtEveryField.deltaw.Stmt) (hR : GaussianReference.Stmt)
    (hT : GaussianReference.planeWave.Stmt) (hSob : GaussianReference.inequalities.Stmt)
    (hNorm : CapacityNormalization.Stmt) (hSq : CompletingSquare.Stmt)
    (hP : NeumannPoincare.box.Stmt) (hTT : BlockAverage.adjointPlaneWave.Stmt) :
    ∃ M > (0 : ℝ),
    ∀ᶠ ϱ in 𝓝[>] (0 : ℝ), ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ Λ in atTop,
    ∀ ϱ' ∈ Set.Ioo (0 : ℝ) ϱ, ∀ᶠ (b : ℕ) in atTop,
    ∃ θ₀ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ ε₀max > (0 : ℝ),
    ∀ θ ∈ Set.Ioc (0 : ℝ) θ₀, ∀ ε₀ ∈ Set.Ioc (0 : ℝ) ε₀max,
    ∀ [NeZero b], Odd b → ∀ (N : ℕ) [NeZero N], Even N → ∀ m : ℕ,
    ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t ∈ Set.Ioc (0 : ℝ) (θ / (b : ℝ) ^ 2),
    ∀ S : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ, S.IsSymm → IsConvolution S →
    (∀ x y, |S x y - (refCov b m (b * N) ν t)⁻¹ x y| ≤ ε₀ * env ϱ' 1 ![x, y]) →
    ∀ (D : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ) (w : TorusField (b * N)),
      D.IsSymm → IsWeight w → CurvatureBounds (κ * δ) δ Λ ϱ D w →
      let Θ := S + (blockAvg b N)ᵀ * blockAvg b N
      let W := capacityWeight b ϱ δ D w
      Θ.PosDef ∧ (Θ + D).PosDef ∧ CapacityAttained b ϱ δ D w ∧
      (∀ y : TorusSite N, ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤ M * W y) ∧
      FormLE ((2 * (κ * δ)) • Matrix.diagonal W + (δ / 2) • weightedLaplacian ϱ W)
        (renewedCurvature b S D) := by
  obtain ⟨M, hM, hMean⟩ := capacity_block_mean_of hSob
  obtain ⟨c₁, hc₁, _, _, hCo⟩ := hCo
  obtain ⟨c₀, hc₀, hCo⟩ := (capacity_lower_eventually_pos.and hCo).exists
  obtain ⟨a, K, ha, hK, hExt⟩ := capacity_extension_estimates_of hR hT hTT
  obtain ⟨C, η, hC, hη, hη', hEnergy⟩ := capacity_extension_energy_lower_of hSq hT hΔ hSob ha hK hM
  obtain ⟨θ₀, hθ₀, σ, hσ, hExt⟩ := hExt η ⟨hη, hη'⟩
  obtain ⟨c, hc, hSobolev⟩ := capacity_sobolev_of hSob
  let cN := min (c₁ / 2) (1 / 2)
  have hcN : 0 < cN := lt_min (half_pos hc₁) (by norm_num)
  refine ⟨M, hM, ?_⟩
  filter_upwards [capacity_eventually_Ioo ha, hCo] with ϱ hϱ hCo
  obtain ⟨B, hB, hComp⟩ := capacity_compensated_envelope hϱ.1
  filter_upwards [capacity_eventually_Ioo (show 0 < 1 / (16 * C) by positivity), hCo] with κ hκ hCo
  obtain ⟨L, T, bmin, hL, hT₀, hSlab⟩ := capacity_slab_oscillation_of hT hΔ hP hϱ.1 ha hK hc hκ.1
  filter_upwards [capacity_eventually_Ioo (lt_min (show 0 < 8 * cN by positivity)
    (div_pos hcN hL)), hCo] with δ hδ hCo
  have hδ₁ := (hδ.2.trans_le (min_le_left _ _)).le
  have hδ₂ := (lt_div_iff₀ hL).mp (hδ.2.trans_le (min_le_right _ _)) |>.le
  let γ := κ * δ
  have hγ : 0 < γ := mul_pos hκ.1 hδ.1
  filter_upwards [eventually_ge_atTop (0 : ℝ), hCo] with Λ hΛ hCo
  obtain ⟨ζ, hζ, hCo⟩ := (capacity_lower_eventually_pos.and hCo).exists
  intro r hr
  obtain ⟨K', hK', hExt⟩ := hExt r hr.1
  let A := Λ + δ * B
  have hA : 0 ≤ A := add_nonneg hΛ (mul_nonneg hδ.1.le hB.le)
  filter_upwards [hCo r hr, hEnergy (ϱ / 2) (half_pos hϱ.1) γ hγ A hA,
    eventually_ge_atTop (max 3 bmin),
    capacity_eventually_le_scaled (s := c * (1 / 8) * γ) (A := 2 * T) (by positivity) (by decide : 2 ≠ 0),
    capacity_eventually_le_scaled (s := γ) (A := 1) hγ (by decide : 2 ≠ 0),
    capacity_eventually_le_scaled (s := ϱ / 32) (A := 2 * a) (div_pos hϱ.1 (by norm_num)) (by decide : 1 ≠ 0),
    capacity_eventually_le_scaled (s := r) (A := 8 * (1 / 256 : ℝ)) hr.1 (by decide : 1 ≠ 0)]
    with b hb hEnergy hbmin hbγ' hbγ hscale hstrip
  obtain ⟨ε₁, hε₁, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
  let E := min (ε₁ / 2) (σ / (((b : ℝ) ^ 2 + 1) * K'))
  have hE : 0 < E := lt_min (half_pos hε₁) (by positivity)
  refine ⟨θ₀, hθ₀, E, hE, ?_⟩
  intro θ hθ ε hε _ hOdd N _ hEven m ν hν t ht S hS hConv hPert D w hD hw hCurv Θ W
  have hb₃ : 3 ≤ b := (le_max_left 3 bmin).trans hbmin
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne b)
  have hscale' : 2 * a / (b : ℝ) ≤ (ϱ / 2) / 16 := by
    apply (div_le_iff₀ hb₀).mpr
    simpa only [pow_one, show ϱ / 2 / 16 = ϱ / 32 by ring] using hscale
  have hm : (b : ℝ) ^ 2 * t ≤ θ₀ :=
    ((mul_comm _ _).le.trans ((le_div_iff₀ (pow_pos hb₀ 2)).mp ht.2)).trans hθ.2
  have ht₁ : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨ht.1, (le_mul_of_one_le_left ht.1.le (one_le_pow₀ hb₁)).trans
      (hm.trans (hθ₀.2.trans (by norm_num)))⟩
  have hε₁' : ε ∈ Set.Ioo 0 ε₁ :=
    ⟨hε.1, ((hε.2.trans (min_le_left _ _)).trans_lt (half_lt_self hε₁))⟩
  have hεσ : (b : ℝ) ^ 2 * (K' * ε) ≤ σ := by
    have hh := (le_div_iff₀ (show 0 < (((b : ℝ) ^ 2 + 1) * K') by positivity)).mp
      (hε.2.trans (min_le_right _ _))
    nlinarith only [hh, mul_nonneg hK'.le hε.1.le]
  have hCo' := (hb hε₁') hOdd N hEven m ν hν t ht₁ S hS hConv hPert
  have hΘs : Θ.IsSymm := hS.add (by
    change ((blockAvg b N)ᵀ * blockAvg b N)ᵀ = _
    rw [transpose_mul, transpose_transpose])
  have hCo0 := (hCo' 0 0 Matrix.isSymm_zero (fun _ => ⟨le_rfl, zero_le_one⟩)
    (capacity_lower_zero_curvature γ δ Λ ϱ)).1
  have hCoD := (hCo' D w hD hw hCurv).1
  have hΘ : Θ.PosDef := by
    simpa only [add_zero] using (capacity_posDef_attained_of hSob hNorm hb₃ hOdd hEven hc₁ hc₀.le hζ.le
      hγ.le hΘs Matrix.isSymm_zero (fun _ => ⟨le_rfl, zero_le_one⟩)
      (capacity_lower_zero_curvature γ δ Λ ϱ) hCo0).1
  obtain ⟨hΘD, hAtt⟩ := capacity_posDef_attained_of hSob hNorm hb₃ hOdd hEven
    hc₁ hc₀.le hζ.le hγ.le hΘs hD hw hCurv hCoD
  have hΘq (z : TorusField (b * N)) : (2 * cN) * coerciveEnergy b z ≤ z ⬝ᵥ (Θ *ᵥ z) := by
    have hone : IsMultiplier b c₀ ζ (fun _ : TorusSite (b * N) => 1) := by
      refine ⟨fun _ => 0, 0, 0, ?_, le_rfl, hζ.le, ?_⟩
      · intro x y
        simpa only [sub_self, abs_zero] using
          div_nonneg (mul_nonneg hc₀.le (coercive_dist_nonneg x y)) hb₀.le
      · intro x
        rw [Real.exp_zero, Real.rpow_zero, one_mul]
    have hh := hCo0 _ hone z
    have hz : weightedLaplacian ϱ (0 : TorusField (b * N)) = 0 := by
      ext x y
      simp [weightedLaplacian]
    rw [hz] at hh
    simp only [smul_zero, sub_zero, zero_mulVec, dotProduct_zero, mul_zero, add_zero, one_mul, div_one] at hh
    have hc' : cN ≤ c₁ / 2 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc']) (coercive_energy_nonneg b z)).trans hh
  have hW : ∀ y, 0 ≤ W y := by
    intro y
    have hcomp (v : TorusField (b * N)) : 0 ≤ v ⬝ᵥ ((D - δ • weightedLaplacian ϱ w) *ᵥ v) :=
      (mul_nonneg hγ.le (sum_nonneg fun x _ => mul_nonneg (hw x).1 (sq_nonneg _))).trans
        (capacity_compensated_form_lower hCurv v)
    exact ((hNorm b hb₃ hOdd N hEven ϱ δ D w (fun v => by
      simpa only [zero_mulVec, dotProduct_zero] using hcomp v)).2.1 y).1
  have hmean := hMean b N hOdd γ δ Λ ϱ hγ hbγ D w hw hCurv hAtt
  have hStrip : 8 * (1 / 256 : ℝ) ≤ r * b := by simpa only [pow_one] using hstrip
  have hExt' := hExt b N hb₃ hOdd hEven hStrip m ν hν t ht.1 hm S hConv
    ((Matrix.isUnit_iff_isUnit_det Θ).mp hΘ.isUnit) ε hε.1.le hεσ (hPert 0)
  refine ⟨hΘ, hΘD, hAtt, hmean, ?_⟩
  refine capacity_absorb_renewal_lower_of hSq hδ.1 hκ.1.le hcN (min_le_right _ _) hδ₁ hδ₂ hC
    hκ.2.le hϱ.2.le S D w hCurv hw hW hΘ hΘD hΘq ?_ ?_
  · intro h u
    let f := capacityExtensionMatrix S *ᵥ h
    obtain ⟨hv, hg⟩ := capacity_near_extension f h a K η fun y s hs =>
      ⟨(hExt' y s hs h).1, fun v hv => ((hExt' y s hs h).2 v hv).1⟩
    exact hEnergy N hOdd hscale' δ Λ ϱ D w hD hw hCurv hAtt
      (hComp (b * N) γ δ Λ hδ.1.le hΛ w D (fun x => (hw x).1) hCurv) hW hmean h f hv hg u
  · intro h u
    let f := capacityExtensionMatrix S *ᵥ h
    have hgrad := capacity_gradient_of_offset hOdd hT f (capacityOscillation a h) K
      (fun y s hs v hv => ((hExt' y s hs h).2 v hv).1)
    have hscale'' : 2 * a / (b : ℝ) ≤ ϱ / 8 := hscale'.trans (by linarith only [hϱ.1])
    exact hSlab hOdd ((le_max_right 3 bmin).trans hbmin) hscale'' γ hγ hbγ' w u f W h hw
      (hSobolev b N γ δ Λ ϱ hγ D w hw hCurv hAtt) hgrad
      (fun y s hs v hv v' hv' => ((hExt' y s hs h).2 v hv).2 v' hv')

end Phi44.Proofs
