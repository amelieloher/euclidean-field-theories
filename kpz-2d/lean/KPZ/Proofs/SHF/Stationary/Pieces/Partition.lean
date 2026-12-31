module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Approximation of an integral over a product by sums of products

A deterministic step of Lemma 4.5(iii) of the SHF paper
(`paper-shf/sections/04-stationary.tex:124`): a continuous compactly supported function `F(x, y)`
is approximated by `Σ_i θ_i(x) F(c_i, y)`, for a partition of unity `θ_i` subordinate to the
`r`-balls around points `c_i` of a compact set `K` that contains the `x`-support of `F`. Then
`|∫ F d(ν ⊗ ζ) - Σ_i ν(θ_i) ζ(F(c_i, ·))| ≤ δ ν(Σ_i θ_i) ζ(χ)` when
`|F(x, y) - F(x', y)| ≤ δ χ(y)` for `d(x, x') < r`.

* `exists_partition`: the finite partition of unity;
* `abs_sub_sum_le`, `abs_integral_sub_sum_le`: the pointwise and the integrated bound;
* `exists_modulus`: the modulus `r` for a continuous compactly supported `F`.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped CompactlySupported

namespace KPZ.SHF.PiecesProof

variable {X Y : Type*}

/-- A finite partition of unity on a compact set `K`, by compactly supported functions supported
in `r`-balls centred at points of `K`, with sum at most one everywhere. -/
theorem exists_partition [MetricSpace X] [ProperSpace X] {K : Set X} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) :
    ∃ (t : Finset X) (θ : t → C_c(X, ℝ)), (∀ i x, 0 ≤ θ i x) ∧ (∀ x, ∑ i, θ i x ≤ 1) ∧
      (∀ x ∈ K, ∑ i, θ i x = 1) ∧ (∀ i x, θ i x ≠ 0 → dist x i < r) ∧ (∀ i : t, (i : X) ∈ K) := by
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x r)
    (fun x _ => ball_mem_nhds x hr)
  have hU : K ⊆ ⋃ i : t, ball (i : X) r := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
  obtain ⟨f, hsub, hcs⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space hK
    (fun i : t => ball (i : X) r) (fun _ => isOpen_ball) (locallyFinite_of_finite _) hU
  refine ⟨t, fun i => ⟨f i, hcs i⟩, fun i x => f.nonneg i x, fun x => ?_, fun x hx => ?_,
    fun i x hx => ?_, fun i => htK i i.2⟩
  · have h := f.sum_le_one x
    rwa [finsum_eq_sum_of_fintype] at h
  · have h := f.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at h
  · exact mem_ball.1 (hsub i (subset_tsupport _ hx))

/-- The pointwise bound: `|F(x, y) - Σ_i θ_i(x) F(c_i, y)| ≤ δ (Σ_i θ_i(x)) χ(y)`. -/
theorem abs_sub_sum_le [PseudoMetricSpace X] {ι : Type*} [Fintype ι] {K : Set X} {r : ℝ}
    (c : ι → X) (θ : ι → X → ℝ) (hθ0 : ∀ i x, 0 ≤ θ i x) (hK1 : ∀ x ∈ K, ∑ i, θ i x = 1)
    (hθr : ∀ i x, θ i x ≠ 0 → dist x (c i) < r) {F : X → Y → ℝ}
    (hFK : ∀ x ∉ K, ∀ y, F x y = 0) {δ : ℝ} {χ : Y → ℝ}
    (hFc : ∀ x x' y, dist x x' < r → |F x y - F x' y| ≤ δ * χ y) (x : X) (y : Y) :
    |F x y - ∑ i, θ i x * F (c i) y| ≤ δ * (∑ i, θ i x) * χ y := by
  have hkey : F x y - ∑ i, θ i x * F (c i) y = ∑ i, θ i x * (F x y - F (c i) y) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    by_cases hx : x ∈ K
    · rw [hK1 x hx, one_mul]
    · simp [hFK x hx]
  rw [hkey]
  calc _ ≤ ∑ i, |θ i x * (F x y - F (c i) y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, θ i x * (δ * χ y) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hθ0 i x)]
        by_cases h : θ i x = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hFc x (c i) y (hθr i x h)) (hθ0 i x)
    _ = δ * (∑ i, θ i x) * χ y := by
        rw [← Finset.sum_mul]
        ring

/-- The integrated bound:
`|∫ F d(ν ⊗ ζ) - Σ_i ν(θ_i) ζ(F(c_i, ·))| ≤ δ ν(Σ_i θ_i) ζ(χ)`. -/
theorem abs_integral_sub_sum_le [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {ζ : Measure Y} [SFinite ν] [SFinite ζ] {ι : Type*} [Fintype ι] {K : Set X}
    {r : ℝ} (c : ι → X) (θ : ι → X → ℝ) (hθ0 : ∀ i x, 0 ≤ θ i x)
    (hK1 : ∀ x ∈ K, ∑ i, θ i x = 1) (hθr : ∀ i x, θ i x ≠ 0 → dist x (c i) < r)
    {F : X → Y → ℝ} (hFK : ∀ x ∉ K, ∀ y, F x y = 0) {δ : ℝ} {χ : Y → ℝ}
    (hFc : ∀ x x' y, dist x x' < r → |F x y - F x' y| ≤ δ * χ y)
    (hint : Integrable (fun u : X × Y => F u.1 u.2) (ν.prod ζ))
    (hθi : ∀ i, Integrable (θ i) ν) (hFi : ∀ i, Integrable (F (c i)) ζ)
    (hχ : Integrable χ ζ) :
    |∫ u, F u.1 u.2 ∂(ν.prod ζ) - ∑ i, (∫ x, θ i x ∂ν) * ∫ y, F (c i) y ∂ζ| ≤
      δ * (∫ x, ∑ i, θ i x ∂ν) * ∫ y, χ y ∂ζ := by
  have hprod (i : ι) : Integrable (fun u : X × Y => θ i u.1 * F (c i) u.2) (ν.prod ζ) :=
    (hθi i).mul_prod (hFi i)
  have hS : Integrable (fun x => ∑ i, θ i x) ν := integrable_finsetSum _ fun i _ => hθi i
  have h1 : ∑ i, (∫ x, θ i x ∂ν) * ∫ y, F (c i) y ∂ζ =
      ∫ u, ∑ i, θ i u.1 * F (c i) u.2 ∂(ν.prod ζ) := by
    rw [integral_finsetSum _ fun i _ => hprod i]
    exact Finset.sum_congr rfl fun i _ => (integral_prod_mul _ _).symm
  have h2 : δ * (∫ x, ∑ i, θ i x ∂ν) * ∫ y, χ y ∂ζ =
      ∫ u, δ * ((∑ i, θ i u.1) * χ u.2) ∂(ν.prod ζ) := by
    rw [integral_const_mul, integral_prod_mul (fun x => ∑ i, θ i x) χ, mul_assoc]
  rw [h1, h2, ← integral_sub hint (integrable_finsetSum _ fun i _ => hprod i)]
  refine abs_integral_le_integral_abs.trans (integral_mono (hint.sub
    (integrable_finsetSum _ fun i _ => hprod i)).abs ((hS.mul_prod hχ).const_mul δ) fun u => ?_)
  have := abs_sub_sum_le c θ hθ0 hK1 hθr hFK hFc u.1 u.2
  simp only at this ⊢
  calc _ ≤ δ * (∑ i, θ i u.1) * χ u.2 := this
    _ = δ * ((∑ i, θ i u.1) * χ u.2) := mul_assoc _ _ _

/-- The modulus of a continuous compactly supported `F` in its first variable, with a weight `χ`
that is at least one on the `y`-support of `F`. -/
theorem exists_modulus [PseudoMetricSpace X] [PseudoMetricSpace Y] {F : X × Y → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) {δ : ℝ} (hδ : 0 < δ) {χ : Y → ℝ}
    (hχ0 : ∀ y, 0 ≤ χ y) (hχ : ∀ x y, F (x, y) ≠ 0 → 1 ≤ χ y) :
    ∃ r : ℝ, 0 < r ∧ ∀ x x' y, dist x x' < r → |F (x, y) - F (x', y)| ≤ δ * χ y := by
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuous_iff.1
    (hFc.uniformContinuous_of_continuous hF) δ hδ
  refine ⟨r, hr, fun x x' y hxx' => ?_⟩
  have hd : dist (x, y) (x', y) < r := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hxx' hr
  by_cases h0 : F (x, y) = 0 ∧ F (x', y) = 0
  · rw [h0.1, h0.2, sub_zero, abs_zero]
    exact mul_nonneg hδ.le (hχ0 y)
  · have h1 : 1 ≤ χ y := by
      rcases not_and_or.1 h0 with h | h
      · exact hχ x y h
      · exact hχ x' y h
    have h2 : |F (x, y) - F (x', y)| < δ := by
      rw [← Real.dist_eq]
      exact hu hd
    nlinarith

end KPZ.SHF.PiecesProof
