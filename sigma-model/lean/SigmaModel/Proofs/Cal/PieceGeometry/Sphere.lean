module

public import SigmaModel.Proofs.Reflection.Neighbour.Local
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Two facts on the spin sphere for CalPieceGeometry, P2:L4596–4602

Balls of a fixed radius have uniform measure bounded below, and two spins are joined by a
chain of `a` steps along a great circle with chords at most `π/a`. Both are general.
-/

public section

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace SigmaModel.CalPieceGeometry

/-- The uniform measure of a closed ball of fixed positive radius is bounded below,
uniformly in the centre. -/
theorem exists_pos_le_sphUnif_closedBall {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : Sph n, c ≤ (sphUnif n).real (closedBall p r) := by
  have := isProbabilityMeasure_sphUnif hn
  have := ReflectionNeighbour.sphUnif_openPos hn
  have : Nonempty (Sph n) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact
    (isCompact_univ : IsCompact (Set.univ : Set (Sph n))) (half_pos hr)
  have hne : ht.toFinset.Nonempty := by
    obtain ⟨p⟩ := ‹Nonempty (Sph n)›
    obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1 (hcover (Set.mem_univ p))
    exact ⟨y, ht.mem_toFinset.2 hy⟩
  obtain ⟨y, -, hmin⟩ := ht.toFinset.exists_min_image
    (fun y => (sphUnif n).real (ball y (r / 2))) hne
  refine ⟨(sphUnif n).real (ball y (r / 2)), ?_, fun p => ?_⟩
  · exact ENNReal.toReal_pos (measure_ball_pos _ y (half_pos hr)).ne' (measure_ne_top _ _)
  · obtain ⟨z, hz, hp⟩ := Set.mem_iUnion₂.1 (hcover (Set.mem_univ p))
    refine (hmin z (ht.mem_toFinset.2 hz)).trans (measureReal_mono fun w hw => ?_)
    rw [mem_ball] at hw hp
    rw [mem_closedBall]
    linarith [dist_triangle_right w p z]

private theorem circle_dist_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u e : E} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫ = 0) (s t : ℝ) :
    ‖(Real.cos s • u + Real.sin s • e) - (Real.cos t • u + Real.sin t • e)‖ ≤ |s - t| := by
  have hsq : ‖(Real.cos s • u + Real.sin s • e) - (Real.cos t • u + Real.sin t • e)‖ ^ 2 =
      2 - 2 * Real.cos (s - t) := by
    have h : (Real.cos s • u + Real.sin s • e) - (Real.cos t • u + Real.sin t • e) =
        (Real.cos s - Real.cos t) • u + (Real.sin s - Real.sin t) • e := by
      rw [sub_smul, sub_smul]
      abel
    rw [h, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hue, norm_smul,
      norm_smul, hu, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
      Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq s + Real.sin_sq_add_cos_sq t
  have hcos := Real.one_sub_sq_div_two_le_cos (x := s - t)
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 ?_
  rw [hsq, sq_abs]
  linarith

/-- A unit vector orthogonal to `u` in whose plane with `u` the unit vector `w` lies. -/
private theorem exists_frame {n : ℕ} (hn : 2 ≤ n) (u w : Sph n) :
    ∃ e : Amb n, ‖e‖ = 1 ∧ ⟪(u : Amb n), e⟫ = 0 ∧
      (w : Amb n) = ⟪(u : Amb n), (w : Amb n)⟫ • (u : Amb n) +
        Real.sqrt (1 - ⟪(u : Amb n), (w : Amb n)⟫ ^ 2) • e := by
  have hu : ‖(u : Amb n)‖ = 1 := norm_eq_of_mem_sphere u
  have hw : ‖(w : Amb n)‖ = 1 := norm_eq_of_mem_sphere w
  have huu : ⟪(u : Amb n), (u : Amb n)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  set c := ⟪(u : Amb n), (w : Amb n)⟫ with hc
  set d := (w : Amb n) - c • (u : Amb n) with hd
  have hdu : ⟪(u : Amb n), d⟫ = 0 := by
    rw [hd, inner_sub_right, real_inner_smul_right, huu, ← hc, mul_one, sub_self]
  have hdn : ‖d‖ ^ 2 = 1 - c ^ 2 := by
    rw [hd, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ← hc, norm_smul, hu, hw,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hsqrt : Real.sqrt (1 - c ^ 2) = ‖d‖ := by rw [← hdn, Real.sqrt_sq (norm_nonneg _)]
  have hwd : (w : Amb n) = c • (u : Amb n) + d := by rw [hd]; abel
  by_cases h : d = 0
  · have hrank : 0 < Module.finrank ℝ (ℝ ∙ (u : Amb n))ᗮ := by
      have : Fact (Module.finrank ℝ (Amb n) = (n - 1) + 1) :=
        ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
      rw [Submodule.finrank_orthogonal_span_singleton (n := n - 1)
        (ne_zero_of_mem_unit_sphere u)]
      omega
    have := Module.nontrivial_of_finrank_pos hrank
    obtain ⟨e, he⟩ := exists_norm_eq (E := (ℝ ∙ (u : Amb n))ᗮ) zero_le_one
    refine ⟨e, he, Submodule.mem_orthogonal_singleton_iff_inner_right.1 e.2, ?_⟩
    rw [hsqrt, h, norm_zero, zero_smul, add_zero]
    rwa [h, add_zero] at hwd
  · have hd0 : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 h
    refine ⟨‖d‖⁻¹ • d, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd0]
    · rw [real_inner_smul_right, hdu, mul_zero]
    · rw [hsqrt, smul_smul, mul_inv_cancel₀ hd0, one_smul]
      exact hwd

/-- Two spins are joined by `a` steps along a great circle, each of chord at most `π/a`. -/
theorem exists_sphere_chain {n : ℕ} (hn : 2 ≤ n) (u w : Sph n) {a : ℕ} (ha : 0 < a) :
    ∃ γ : ℕ → Sph n, γ 0 = u ∧ γ a = w ∧
      ∀ i, dist (γ i) (γ (i + 1)) ≤ Real.pi / a := by
  obtain ⟨e, he, hue, hw⟩ := exists_frame hn u w
  have hu : ‖(u : Amb n)‖ = 1 := norm_eq_of_mem_sphere u
  set c := ⟪(u : Amb n), (w : Amb n)⟫ with hc
  have hcabs : |c| ≤ 1 := by
    simpa [hc, hu, norm_eq_of_mem_sphere w] using
      abs_real_inner_le_norm (u : Amb n) (w : Amb n)
  obtain ⟨hc1, hc2⟩ := abs_le.1 hcabs
  set θ := Real.arccos c with hθ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  let P (s : ℝ) : Amb n := Real.cos s • (u : Amb n) + Real.sin s • e
  have hP (s : ℝ) : P s ∈ sphere (0 : Amb n) 1 := by
    have h : ‖P s‖ ^ 2 = 1 := by
      dsimp only [P]
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hue, norm_smul,
        norm_smul, hu, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      linear_combination Real.sin_sq_add_cos_sq s
    rw [mem_sphere_zero_iff_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  refine ⟨fun i => ⟨P (i * θ / a), hP _⟩, ?_, ?_, fun i => ?_⟩
  · apply Subtype.ext
    simp [P]
  · apply Subtype.ext
    change P (a * θ / a) = w
    rw [mul_div_cancel_left₀ _ ha'.ne']
    dsimp only [P]
    rw [hθ, Real.cos_arccos hc1 hc2, Real.sin_arccos]
    exact hw.symm
  · change dist (P (i * θ / a)) (P ((i + 1 : ℕ) * θ / a)) ≤ _
    rw [dist_eq_norm]
    refine (circle_dist_le hu he hue _ _).trans ?_
    have h : (i : ℝ) * θ / a - (i + 1 : ℕ) * θ / a = -(θ / a) := by
      push_cast
      ring
    rw [h, abs_neg, abs_of_nonneg (div_nonneg (Real.arccos_nonneg c) ha'.le)]
    exact div_le_div_of_nonneg_right (Real.arccos_le_pi c) ha'.le

end SigmaModel.CalPieceGeometry
