module

public import Phi44.Proofs.P1.OU.BackwardHeatBudget
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniformity on closed pieces of the backward heat profile

The derivatives of the Fourier coefficients are bounded by the annular
decay rate times the original coefficient budget. Equicontinuity and a
finite cover of a compact interval upgrade pointwise bracket estimates
to uniform ones, as required at paper line 4989.
-/

open Filter Set Topology

namespace Phi44.Proofs

/-- The Fourier coefficient distance of a piece is Lipschitz in time in
the squared coefficient norm, uniformly over modes with bounded decay
rate. -/
public theorem ou_heat_piece_difference_budget {ι : Type*} (J : Finset ι) (K : ℕ)
    (t : ℕ → ℝ) (ht : Monotone t) (d : ι → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ i ∈ J, d i ∈ Icc 0 D) (c : ℕ → ι → ℂ) (k : ℕ)
    {u v : ℝ} (hu : u ≤ t (k + 1)) (hv : v ≤ t (k + 1)) :
    ∑ i ∈ J, ‖ouHeatPiece t K (d i) (fun j => c j i) k u -
      ouHeatPiece t K (d i) (fun j => c j i) k v‖ ^ 2 ≤
        (D * |u - v|) ^ 2 * K * ∑ j ∈ Finset.range K, ∑ i ∈ J, ‖c j i‖ ^ 2 := by
  let B := fun i => ∑ j ∈ Finset.range K, ‖c j i‖
  have hB (i : ι) : 0 ≤ B i := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMode (i : ι) (hi : i ∈ J) :
      ‖ouHeatPiece t K (d i) (fun j => c j i) k u -
        ouHeatPiece t K (d i) (fun j => c j i) k v‖ ≤ D * B i * |u - v| := by
    let H := ouHeatPiece t K (d i) (fun j => c j i) k
    change ‖H u - H v‖ ≤ _
    have h' (w : ℝ) := ou_heat_piece_deriv t K (d i) (fun j => c j i) k w
    have hderiv (w : ℝ) (hw : w ∈ Iic (t (k + 1))) : ‖deriv H w‖ ≤ D * B i := by
      have he : deriv H w = d i • H w := (h' w).deriv
      rw [he, norm_smul, Real.norm_of_nonneg (hd i hi).1]
      exact mul_le_mul (hd i hi).2 (ou_heat_piece_norm_le t ht K (hd i hi).1 _ k hw)
        (norm_nonneg _) hD
    exact (convex_Iic (t (k + 1))).norm_image_sub_le_of_norm_deriv_le
      (fun w _ => (h' w).differentiableAt) hderiv hv hu
  have hCauchy (i : ι) : B i ^ 2 ≤ (K : ℝ) * ∑ j ∈ Finset.range K, ‖c j i‖ ^ 2 := by
    simpa only [B, one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one] using
      Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.range K) (fun _ => 1) (fun j => ‖c j i‖)
  calc
    _ ≤ ∑ i ∈ J, (D * |u - v|) ^ 2 * ((K : ℝ) * ∑ j ∈ Finset.range K, ‖c j i‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (pow_le_pow_left₀ (norm_nonneg _) (hMode i hi) 2).trans ?_
      rw [show (D * B i * |u - v|) ^ 2 = (D * |u - v|) ^ 2 * (B i) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (hCauchy i) (sq_nonneg _)
    _ = _ := by
      simp only [← mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Pointwise volume-then-scale convergence plus uniform equicontinuity
implies uniform volume-then-scale convergence on a compact test interval. -/
public theorem ou_two_limits_uniform_on_compact {X Y ι κ : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {l : Filter ι} {m : Filter κ} {S : Set X} (hS : IsCompact S)
    (F : ι → κ → X → Y) (f : X → Y) (hf : ContinuousOn f S)
    (hLim : ∀ x ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ j in m, dist (F i j x) (f x) < ε)
    (hOsc : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ j in m,
      ∀ x ∈ S, ∀ y ∈ S, dist x y < δ → dist (F i j x) (F i j y) < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ᶠ j in m, ∀ x ∈ S, dist (F i j x) (f x) < ε := by
  classical
  intro ε hε
  have hε₀ : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hF⟩ := hOsc (ε / 3) hε₀
  obtain ⟨r, hr, hR⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hf) (ε / 3) hε₀
  let d := min δ r
  have hd : 0 < d := lt_min hδ hr
  have hCover : S ⊆ ⋃ x ∈ S, Metric.ball x d := by
    intro x hx
    exact mem_iUnion₂_of_mem hx (Metric.mem_ball_self hd)
  obtain ⟨S', hJS, hJ, hCoverJ⟩ := hS.elim_finite_subcover_image (fun _ _ => Metric.isOpen_ball) hCover
  let J := hJ.toFinset
  have hAll : ∀ᶠ i in l, ∀ y ∈ J, ∀ᶠ j in m, dist (F i j y) (f y) < ε / 3 :=
    (eventually_all_finset J).mpr fun y hy => hLim y (hJS (hJ.mem_toFinset.mp hy)) (ε / 3) hε₀
  filter_upwards [hAll, hF] with i hi hFi
  filter_upwards [(eventually_all_finset J).mpr hi, hFi] with j hj hFij x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCoverJ hx)
  have he : dist x y < d := hxy
  have e₁ := hFij x hx y (hJS hy) (he.trans_le (min_le_left _ _))
  have e₂ := hj y (hJ.mem_toFinset.mpr hy)
  have e₃ := hR y (hJS hy) x hx ((dist_comm y x).trans_lt (he.trans_le (min_le_right _ _)))
  calc
    dist (F i j x) (f x) ≤ dist (F i j x) (F i j y) + dist (F i j y) (f y) + dist (f y) (f x) := by
      linarith only [dist_triangle (F i j x) (F i j y) (f x), dist_triangle (F i j y) (f y) (f x)]
    _ < ε := by linarith only [e₁, e₂, e₃]

end Phi44.Proofs
