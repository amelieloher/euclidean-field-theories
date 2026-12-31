module

public import KPZ.Proofs.Sec05.Gauss.Cutoff
public import KPZ.Proofs.Sec05.Gauss.Lattice
import KPZ.Proofs.Sanity

/-!
The periodic disk factor for one pair in configuration space.
-/

open Filter MeasureTheory Metric Laplacian
open scoped ENNReal ContDiff Topology

namespace KPZ

/-- All functions supported within radius three quarters use the same local
choice of translate. -/
public theorem gauss_lattice_local_translates {l : ℝ≥0∞} (hl : 2 ≤ l.toReal) (x : Plane) :
    (∃ β : lattice l, ∀ᶠ y in 𝓝 x, ∀ γ : lattice l, γ ≠ β → 3 / 4 ≤ ‖y - (γ : Plane)‖) ∨
      ∀ᶠ y in 𝓝 x, ∀ γ : lattice l, 3 / 4 ≤ ‖y - (γ : Plane)‖ := by
  classical
  by_cases hx : ∃ β : lattice l, ‖x - β‖ < 1
  · obtain ⟨β, hβ⟩ := hx
    refine Or.inl ⟨β, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    intro γ hγ
    have hsep := hl.trans (gauss_lattice_separated hl hγ.symm)
    have hyy := norm_add_le (β.1 - x) (x - y)
    rw [sub_add_sub_cancel, norm_sub_rev β.1 x, norm_sub_rev x y] at hyy
    have htri := norm_add_le (β.1 - y) (y - γ.1)
    rw [sub_add_sub_cancel] at htri
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith only [hsep, hyy, htri, hy, hβ]
  · push Not at hx
    right
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    intro γ
    have htri := norm_add_le (x - y) (y - γ.1)
    rw [sub_add_sub_cancel, norm_sub_rev x y] at htri
    rw [Metric.mem_ball, dist_eq_norm] at hy
    linarith only [htri, hy, hx γ]

/-- The locally finite sum uses the single translate on an open neighborhood. -/
public theorem gauss_periodize_eq_single {l : ℝ≥0∞} {β : lattice l} {x : Plane}
    (hβ : ∀ᶠ y in 𝓝 x, ∀ γ : lattice l, γ ≠ β → 3 / 4 ≤ ‖y - (γ : Plane)‖)
    {f : Plane → ℝ} (hf : ∀ x, 3 / 4 ≤ ‖x‖ → f x = 0) :
    periodize l f =ᶠ[𝓝 x] fun y => f (y - β) := by
  classical
  exact hβ.mono (fun _ hy => tsum_eq_single β fun γ hγ => hf _ (hy _ hγ))

/-- If the neighborhood meets no translate of the support, the sum is zero there. -/
public theorem gauss_periodize_eq_zero {l : ℝ≥0∞} {x : Plane}
    (hx : ∀ᶠ y in 𝓝 x, ∀ γ : lattice l, 3 / 4 ≤ ‖y - (γ : Plane)‖)
    {f : Plane → ℝ} (hf : ∀ x, 3 / 4 ≤ ‖x‖ → f x = 0) :
    periodize l f =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [hx] with y hy
  simp only [periodize, show ∀ γ : lattice l, f (y - γ) = 0 from fun γ => hf _ (hy γ), tsum_zero]

/-- A single factor in the periodic product. -/
@[expose] public noncomputable def gaussPeriodicFactor {n : ℕ} (l : ℝ≥0∞) (χ : Plane → ℝ)
    (i j : Fin n) (c : Plane) (x : GaussianConfigSpace n) : ℝ :=
  1 + periodize l (gaussProfileCorrection χ) (gaussPairDisplacement i j x - c)

private theorem gauss_correction_support (χ : Plane → ℝ) (z : Plane) (hz : 3 / 4 ≤ ‖z‖) :
    gaussProfileCorrection χ z = 0 :=
  gauss_profileCorrection_zero χ (by linarith)

private theorem gauss_potential_support (η : Mollifier) {d v : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1) (z : Plane) (hz : 3 / 4 ≤ ‖z‖) :
    pairPotential η d v z = 0 := by
  have hs : 1 / 4 < ‖d⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul, lt_div_iff₀ hd]
    linarith
  simp only [pairPotential, rescale, η.autocorr_eq_zero_of_lt hs, mul_zero]

/-- Smoothness and positivity of a periodized single-pair factor. -/
public theorem gauss_periodicFactor_smooth_pos {n : ℕ} {l : ℝ≥0∞}
    (hl : 2 ≤ l.toReal) {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : ∀ z, 0 ≤ gaussProfileCorrection χ z) (i j : Fin n) (c : Plane) :
    ContDiff ℝ ∞ (gaussPeriodicFactor l χ i j c) ∧
      ∀ x : GaussianConfigSpace n, 1 ≤ gaussPeriodicFactor l χ i j c x := by
  have hd : ContDiff ℝ ∞ (fun x : GaussianConfigSpace n => gaussPairDisplacement i j x - c) :=
    (gaussPairDisplacement i j).contDiff.sub contDiff_const
  have hs : ContDiff ℝ ∞ (periodize l (gaussProfileCorrection χ)) := by
    apply contDiff_iff_contDiffAt.2
    intro x
    rcases gauss_lattice_local_translates hl x with ⟨β, hβ⟩ | hX
    · have hloc := gauss_periodize_eq_single hβ (gauss_correction_support χ)
      exact ((gauss_profileCorrection_smooth hχ).comp (contDiff_id.sub
        (contDiff_const (c := (β : Plane))))).contDiffAt.congr_of_eventuallyEq hloc
    · exact contDiffAt_const.congr_of_eventuallyEq
        (gauss_periodize_eq_zero hX (gauss_correction_support χ))
  exact ⟨contDiff_const.add (hs.comp hd), fun _ =>
    le_add_of_nonneg_right (tsum_nonneg fun _ => hχ₀ _)⟩

/-- The single-pair residual in Step 1 is twice the planar residual. -/
public theorem gauss_periodicFactor_residual {n : ℕ} {l : ℝ≥0∞}
    (hl : 2 ≤ l.toReal) {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ} (hC : 0 ≤ C)
    (hres : ∀ z, |Δ (gaussProfileCorrection χ) z +
      pairPotential η d v z * (1 + gaussProfileCorrection χ z)| ≤ C)
    {i j : Fin n} (hij : i ≠ j) (c : Plane) (x : GaussianConfigSpace n) :
    |Δ (gaussPeriodicFactor l χ i j c) x +
      2 * periodize l (pairPotential η d v) (gaussPairDisplacement i j x - c) *
        gaussPeriodicFactor l χ i j c x| ≤ 2 * C := by
  let D := gaussPairDisplacement i j
  have hD : Continuous (fun y : GaussianConfigSpace n => D y - c) :=
    D.continuous.sub continuous_const
  have ht := hD.continuousAt (x := x).tendsto
  rcases gauss_lattice_local_translates hl (D x - c) with ⟨β, hβ⟩ | hX
  · have hψ := (gauss_periodize_eq_single hβ (gauss_correction_support χ)).comp_tendsto ht
    have hpot := (gauss_periodize_eq_single hβ (gauss_potential_support η (v := v) hd hd₁)).eq_of_nhds
    have hH : gaussPeriodicFactor l χ i j c =ᶠ[𝓝 x]
        fun y => (fun z => 1 + gaussProfileCorrection χ z) (D y - (c + β)) := by
      filter_upwards [hψ] with y hy
      change periodize l (gaussProfileCorrection χ) (D y - c) =
        gaussProfileCorrection χ (D y - c - β) at hy
      change 1 + periodize l (gaussProfileCorrection χ) (D y - c) =
        1 + gaussProfileCorrection χ (D y - (c + β))
      rw [hy, sub_sub]
    rw [(InnerProductSpace.laplacian_congr_nhds hH).eq_of_nhds, hH.eq_of_nhds, hpot, sub_sub]
    have h₂ : ContDiff ℝ 2 (gaussProfileCorrection χ) :=
      (contDiff_infty.mp (gauss_profileCorrection_smooth hχ)) 2
    rw [gauss_laplacian_pair hij (contDiff_const.add h₂)]
    have he := (contDiffAt_const (c := (1 : ℝ))).laplacian_add
      (h₂.contDiffAt (x := D x - (c + β)))
    change Δ (fun z => 1 + gaussProfileCorrection χ z) (D x - (c + β)) = _ at he
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add] at he
    rw [he]
    change |2 * Δ (gaussProfileCorrection χ) (D x - (c + β)) + _| ≤ _
    rw [mul_assoc (2 : ℝ), ← mul_add, abs_mul,
      abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (hres _) (by norm_num)
  · have hψ := (gauss_periodize_eq_zero hX (gauss_correction_support χ)).comp_tendsto ht
    have hpot := (gauss_periodize_eq_zero hX (gauss_potential_support η (v := v) hd hd₁)).eq_of_nhds
    have hH : gaussPeriodicFactor l χ i j c =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hψ] with y hy
      change periodize l (gaussProfileCorrection χ) (D y - c) = 0 at hy
      change 1 + periodize l (gaussProfileCorrection χ) (D y - c) = _
      rw [hy, add_zero]
    rw [(InnerProductSpace.laplacian_congr_nhds hH).eq_of_nhds,
      InnerProductSpace.laplacian_const, Pi.zero_apply, hpot, mul_zero, zero_mul,
      add_zero, abs_zero]
    positivity

end KPZ
