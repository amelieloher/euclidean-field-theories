module

public import SigmaModel.Proofs.Spin.Contraction.ChartReadout
public import SigmaModel.Proofs.Spin.Contraction.Velocity

/-!
# Graph velocities for SpinCentredContraction

L3456–L3459. On the clipping plateau the graph derivative consists of the
projected Gaussian translation and the quadratic normal correction.
-/

public section

namespace SigmaModel.SpinContraction

open Filter Bg
open scoped Topology RealInnerProductSpace

private theorem normSq_affine_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z h : E) :
    HasDerivAt (fun t : ℝ => ‖z + t • h‖ ^ 2) (2 * inner ℝ z h) 0 := by
  have hc : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
  simpa only [zero_smul, add_zero, real_inner_comm h z, two_mul] using hc.norm_sq

/-- The correction to the linear tangent velocity comes entirely from the graph height. -/
theorem affine_graph_deriv {n : ℕ} (e : Sph n) (z h : Amb n) {g : ℝ}
    (hR : |g| * ‖z‖ ≤ 1 / 2) :
    let v := g • h -
      (g ^ 2 * inner ℝ z h / √(1 - g ^ 2 * ‖z‖ ^ 2)) • (e : Amb n)
    HasDerivAt (fun t : ℝ =>
      √(1 - g ^ 2 * ‖z + t • h‖ ^ 2) • (e : Amb n) + g • (z + t • h)) v 0 ∧
      ‖v - g • h‖ ≤ 2 * g ^ 2 * ‖z‖ * ‖h‖ := by
  intro v
  have hsq : g ^ 2 * ‖z‖ ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs g, ← mul_pow]
    nlinarith only [hR, mul_nonneg (abs_nonneg g) (norm_nonneg z)]
  have hr : 0 < 1 - g ^ 2 * ‖z‖ ^ 2 := by linarith
  have hs : (1 : ℝ) / 2 ≤ √(1 - g ^ 2 * ‖z‖ ^ 2) :=
    (Real.le_sqrt (by norm_num) hr.le).2 (by linarith)
  have hx := ((normSq_affine_deriv z h).const_mul (g ^ 2)).const_sub 1
  have hd : HasDerivAt (fun t : ℝ => √(1 - g ^ 2 * ‖z + t • h‖ ^ 2))
      (-(g ^ 2 * inner ℝ z h / √(1 - g ^ 2 * ‖z‖ ^ 2))) 0 := by
    have h := hx.sqrt (by simpa only [zero_smul, add_zero] using hr.ne')
    simp only [zero_smul, add_zero] at h
    convert h using 1
    field_simp
  have ha : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const h |>.const_add z
  refine ⟨?_, ?_⟩
  · have H := (hd.smul_const (e : Amb n)).add (ha.const_smul g)
    change HasDerivAt _ (-(g ^ 2 * inner ℝ z h / √(1 - g ^ 2 * ‖z‖ ^ 2)) • (e : Amb n) +
      g • h) 0 at H
    convert H using 1
    dsimp only [v]
    rw [neg_smul, sub_eq_add_neg, add_comm]
  · have hv : v - g • h =
        -(g ^ 2 * inner ℝ z h / √(1 - g ^ 2 * ‖z‖ ^ 2)) • (e : Amb n) := by
      dsimp only [v]
      rw [neg_smul]
      abel
    rw [hv, norm_smul, show ‖(e : Amb n)‖ = 1 by simp, mul_one,
      Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg g),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hr)).2
    calc
      _ ≤ g ^ 2 * (‖z‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg g)
      _ = (2 * g ^ 2 * ‖z‖ * ‖h‖) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- A common rotation removes the central velocity, with the chord as the only extra loss. -/
theorem centre_rotation_remainder {S : Finset Lattice} {n : ℕ} (q : Config S n) (o : S)
    (v u : S → Amb n) (hv : ∀ y, inner ℝ (q y : Amb n) (v y) = 0)
    {g C E H : ℝ} (hg : 0 ≤ g)
    (hu : ∀ y, ‖u y - u o‖ ≤ C * euclNorm (y.1 - o.1) ^ 2)
    (herr : ∀ y, ‖v y - g • u y‖ ≤ E)
    (hch : ∀ y ≠ o, ‖(q y : Amb n) - q o‖ ≤ H * euclNorm (y.1 - o.1) ^ 2)
    (hd : ∀ y ≠ o, 1 ≤ euclNorm (y.1 - o.1)) :
    let A := spinGenerator (q o : Amb n) (v o)
    SpinSkew A ∧ ‖A‖ = ‖v o‖ ∧
      ∀ y, inner ℝ (q y : Amb n) (v y - A (q y)) = 0 ∧
        ‖v y - A (q y)‖ ≤
          (g * C + 2 * E + ‖v o‖ * H) * euclNorm (y.1 - o.1) ^ 2 := by
  intro A
  obtain ⟨hA, hAo, hAn, hR⟩ := subtract_centre_rotation q o v hv
  refine ⟨hA, hAn, fun y => ⟨(hR y).1, ?_⟩⟩
  by_cases hy : y = o
  · subst y
    change ‖v o - spinGenerator (q o : Amb n) (v o) (q o)‖ ≤ _
    rw [hAo, sub_self, norm_zero, sub_self]
    simp [euclNorm]
  have hE : 0 ≤ E := (norm_nonneg _).trans (herr o)
  have hdd : 1 ≤ euclNorm (y.1 - o.1) ^ 2 := by nlinarith only [hd y hy]
  have hn : ‖v y - v o‖ ≤ g * (C * euclNorm (y.1 - o.1) ^ 2) + 2 * E := by
    have he : v y - v o = g • (u y - u o) + ((v y - g • u y) - (v o - g • u o)) := by
      rw [smul_sub]
      abel
    rw [he, show (2 : ℝ) * E = E + E by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_le _ _).trans
      (add_le_add (herr y) (herr o))))
    rw [norm_smul, Real.norm_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (hu y) hg
  calc
    _ ≤ ‖v y - v o‖ + ‖v o‖ * ‖(q y : Amb n) - q o‖ := (hR y).2
    _ ≤ g * (C * euclNorm (y.1 - o.1) ^ 2) + 2 * E +
          ‖v o‖ * (H * euclNorm (y.1 - o.1) ^ 2) :=
      add_le_add hn (mul_le_mul_of_nonneg_left (hch y hy) (norm_nonneg _))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hdd (show 0 ≤ 2 * E by positivity)
      linarith only [h]

end SigmaModel.SpinContraction
