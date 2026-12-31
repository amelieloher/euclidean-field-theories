module

public import SigmaModel.Statements.Stiff.Inverse
public import SigmaModel.Proofs.Compact.Minimum.Geometry
public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance

/-!
# ConditionalInverse: spatial sums
P2:L2542, P2:L2572 and P2:L2578–2586.
-/

public section

namespace SigmaModel.ConditionalInverse

open Compact Stiff Finset

noncomputable section

/-- A fine bond exponential sum with the distance measured in blocks. -/
theorem block_exp_sum {g : Grid} (hg : g.Legal) (r : ℝ) (hr : 0 < r) (Y : g.Y) :
    ∑ x : g.X, Real.exp (-r * siteDist Y (g.index x)) ≤
      ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r := by
  have hcard (Z : g.Y) : (g.block Z).card ≤ (g.L + 1)^2 :=
    CompactMinimumTools.block_card_le g (CompactMinimumComparison.partition_index g hg) Z
  simpa only [Nat.cast_pow, Bg.PathGeometry.dist_comm Y] using
    CompactMinimumTools.fine_exp_mass g _ hcard hr Y

/-- Conversion from fine coordinate decay to block decay, uniformly in the side. -/
theorem fine_exp_le_block_exp {g : Grid} (hg : g.Legal) {r : ℝ} (hr : 0 ≤ r)
    (x y : g.X) :
    Real.exp (-r * siteDist x y / g.L) ≤
      Real.exp (8*r) * Real.exp (-r * siteDist (g.index x) (g.index y)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL : (1 : ℝ) ≤ g.L := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hg.2.1)
  have hL0 : (0 : ℝ) < g.L := by positivity
  have hd := CompactMinimumComparison.coarse_dist_le_fine g hg x y
  have hd' : (g.L : ℝ) * siteDist (g.index x) (g.index y) ≤
      siteDist x y + 4 * ((g.L : ℝ) + 1) := by exact_mod_cast hd
  apply (div_le_iff₀ hL0).2
  have hD : g.L * (siteDist (g.index x) (g.index y) : ℝ) ≤
      siteDist x y + 8 * (g.L : ℝ) := hd'.trans (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hD hr]

/-- A kernel with an extra block exponential maps the variation envelope to itself. -/
theorem convolve_field_weight {g : Grid} {d : ℕ} (D : ConditionalData g d)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hg : g.Legal)
    (w : g.Y → Amb (d+1)) (x : g.X) :
    ∑ y : g.X, Real.exp (-(r+s) * siteDist (g.index x) (g.index y)) * D.H r w y ≤
      ((((g.L + 1 : ℕ) : ℝ)^2) * DriftHighPrediction.latticeExpSum s) * D.H r w x := by
  let K := fun y : g.X => Real.exp (-s * siteDist (g.index x) (g.index y))
  have h (y : g.X) :
      Real.exp (-(r+s) * siteDist (g.index x) (g.index y)) * D.H r w y ≤
        K y * D.H r w x := by
    unfold ConditionalData.H
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro Y _
    simp only [← mul_assoc, ← Real.exp_add]
    gcongr
    dsimp [K]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd : (siteDist (g.index x) Y : ℝ) ≤
        siteDist (g.index x) (g.index y) + siteDist (g.index y) Y := by
      exact_mod_cast Bg.PathGeometry.dist_triangle (g.index x) (g.index y) Y
    nlinarith [mul_le_mul_of_nonneg_right hd hr]
  refine (sum_le_sum fun y _ => h y).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (block_exp_sum hg s hs (g.index x))
    (sum_nonneg fun _ _ => by positivity)

/-- Fine inverse rate rescales exactly with the side length. -/
theorem rate_eq_div {a c B L : ℝ} (hL : 0 < L) :
    euclidRate (c/L^2) (a/L) B = euclidRate c a B / L := by
  unfold euclidRate
  rw [div_right_comm, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hL.le]
  exact min_div_div_right hL.le _ _

/-- The row mass of the fine Green kernel, independent of the torus side. -/
theorem kernel_exp_sum {g : Grid} (hg : g.Legal) {a c B : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hB : 0 ≤ B) (x : g.X) :
    let _ := CompactMinimumTools.siteMetric g.fine
    ∑ y, euclidKernel (c/(g.L : ℝ)^2) (a/g.L) B x y ≤
      (2/(c/(g.L : ℝ)^2)) * DriftHighPrediction.latticeExpSum (euclidRate c a B/g.L) := by
  let _ := CompactMinimumTools.siteMetric g.fine
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hg.2.1)
  have hrate : 0 < euclidRate c a B := by unfold euclidRate; positivity
  have hγ : 0 < c/(g.L : ℝ)^2 := by positivity
  dsimp only [euclidKernel]
  rw [rate_eq_div hL, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (CompactMinimumTools.site_exp_mass
    (div_pos hrate hL) g.fine x) (by positivity)

/-- The fine Green kernel maps the coarse field envelope at every smaller rate. -/
theorem kernel_field_sum {g : Grid} {d : ℕ} (D : ConditionalData g d) (hg : g.Legal)
    {a c B r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) (hr' : r < euclidRate c a B)
    (w : g.Y → Amb (d+1)) (x : g.X) :
    let _ := CompactMinimumTools.siteMetric g.fine
    let q := euclidRate c a B
    let S := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (q-r)
    ∑ y, euclidKernel (c/(g.L : ℝ)^2) (a/g.L) B x y * D.H r w y ≤
      (2/(c/(g.L : ℝ)^2) * Real.exp (8*q) * S) * D.H r w x := by
  let _ := CompactMinimumTools.siteMetric g.fine
  let q := euclidRate c a B
  let S := ((g.L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum (q-r)
  change ∑ y, euclidKernel (c/(g.L : ℝ)^2) (a/g.L) B x y * D.H r w y ≤
    (2/(c/(g.L : ℝ)^2) * Real.exp (8*q) * S) * D.H r w x
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hg.2.1)
  have hγ : 0 < c/(g.L : ℝ)^2 := by positivity
  have hq : 0 ≤ q := hr.trans hr'.le
  have hH (y : g.X) : 0 ≤ D.H r w y := Finset.sum_nonneg (fun _ _ => by positivity)
  have h := convolve_field_weight D hr (sub_pos.mpr hr') hg w x
  rw [show r + (q-r) = q by ring] at h
  calc
    _ ≤ ∑ y, (2/(c/(g.L : ℝ)^2) * Real.exp (8*q)) *
        (Real.exp (-q * siteDist (g.index x) (g.index y)) * D.H r w y) := by
      apply sum_le_sum
      intro y _
      simp only [euclidKernel, rate_eq_div hL]
      change 2/(c/(g.L : ℝ)^2) * Real.exp (-(q/g.L) * siteDist x y) * D.H r w y ≤ _
      rw [show -(q/(g.L : ℝ)) * siteDist x y = -q * siteDist x y / g.L by ring]
      have hh := mul_le_mul_of_nonneg_left (fine_exp_le_block_exp hg hq x y)
        (show 0 ≤ 2/(c/(g.L : ℝ)^2) by positivity)
      exact (mul_le_mul_of_nonneg_right hh (hH y)).trans_eq (by ring)
    _ = (2/(c/(g.L : ℝ)^2) * Real.exp (8*q)) * (∑ y,
        Real.exp (-q * siteDist (g.index x) (g.index y)) * D.H r w y) := by rw [mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [S]; ring)

end

end SigmaModel.ConditionalInverse
