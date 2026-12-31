module

public import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Order.Field

/-!
# `e.levels` and the long line of `e.long` on `ℤ⁴` (paper lines 730–744, 790)

The bounds of Proposition 7.2 on the torus hold with constants independent of the side; at `t ∈ (0, 1]` the kernels on `ℤ⁴`
are the limits of the torus entries at the residues of the sites (`ReferenceZ4.limit.Stmt`), and the distances of the
residues are those of `ℤ⁴` on large tori, so the bounds pass to `ℤ⁴`. At `t = 0` they pass by the limits `t → 0+`.
-/

open Filter Topology

namespace Phi44.Proofs

/-- `e.levels` on `ℤ⁴` at `t ∈ (0, 1]`, from `e.levels` on the tori of sides `b N'`, `N' = 2(n + 1)`. -/
public theorem refZ4_levels_pos (h1 : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b)
    {m : ℕ} {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) {c Cb : ℝ}
    (Hlev : ∀ (N' : ℕ) [NeZero N'], Even N' → ∀ (x y : TorusSite (b * N')) (y' : TorusSite N'),
      |(refCov b m (b * N') ν t)⁻¹ x y - (refCov b (m - 1) (b * N') ν t)⁻¹ x y| +
          |refGamma b m N' ν t x y - refGamma b (m - 1) N' ν t x y| +
          |refJ b m N' ν t x y' - refJ b (m - 1) N' ν t x y'| ≤
        Cb * ((b : ℝ) ^ m) ^ (-c) *
          (Real.exp (-c * torusDist x y / b) + Real.exp (-c * torusDist x (scaleSite b y') / b)))
    (x y y' : Site) :
    |refInvZ4 b m ν t (x - y) - refInvZ4 b (m - 1) ν t (x - y)| +
        |refGammaZ4 b m ν t x y - refGammaZ4 b (m - 1) ν t x y| +
        |refJZ4 b m ν t x y' - refJZ4 b (m - 1) ν t x y'| ≤
      Cb * ((b : ℝ) ^ m) ^ (-c) *
        (Real.exp (-c * siteNorm (x - y) / b) + Real.exp (-c * siteNorm (x - (b : ℤ) • y') / b)) := by
  have L := h1 b hb hodd m ν hν
  have L' := h1 b hb hodd (m - 1) ν hν
  have hS := refZ4_tendsto_side b
  have hS1 : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    (refZ4_tendsto_side 1).congr fun n => one_mul _
  have hE (n : ℕ) : Even (b * (2 * (n + 1))) := (refZ4_side_even n).mul_left b
  -- the six kernels as limits of the torus entries
  have tI := refZ4_tendsto_diffKernel (refInvZ4 b m ν t) (fun n => b * (2 * (n + 1))) hS
    (fun n x y => (refCov b m (b * (2 * (n + 1))) ν t)⁻¹ x y) (fun n => (L.2.1 _ (hE n) t ht).2.1) x y
  have tI' := refZ4_tendsto_diffKernel (refInvZ4 b (m - 1) ν t) (fun n => b * (2 * (n + 1))) hS
    (fun n x y => (refCov b (m - 1) (b * (2 * (n + 1))) ν t)⁻¹ x y) (fun n => (L'.2.1 _ (hE n) t ht).2.1) x y
  have tG := refZ4_tendsto_pairKernel (refGammaZ4 b m ν t) (fun n => b * (2 * (n + 1)))
    (fun n => b * (2 * (n + 1))) hS hS (fun n => refGamma b m (2 * (n + 1)) ν t)
    (fun n => (L.2.1 _ (refZ4_side_even n) t ht).2.2.1) x y
  have tG' := refZ4_tendsto_pairKernel (refGammaZ4 b (m - 1) ν t) (fun n => b * (2 * (n + 1)))
    (fun n => b * (2 * (n + 1))) hS hS (fun n => refGamma b (m - 1) (2 * (n + 1)) ν t)
    (fun n => (L'.2.1 _ (refZ4_side_even n) t ht).2.2.1) x y
  have tJ := refZ4_tendsto_pairKernel (refJZ4 b m ν t) (fun n => b * (2 * (n + 1)))
    (fun n => 2 * (n + 1)) hS hS1 (fun n => refJ b m (2 * (n + 1)) ν t)
    (fun n => (L.2.1 _ (refZ4_side_even n) t ht).2.2.2.1) x y'
  have tJ' := refZ4_tendsto_pairKernel (refJZ4 b (m - 1) ν t) (fun n => b * (2 * (n + 1)))
    (fun n => 2 * (n + 1)) hS hS1 (fun n => refJ b (m - 1) (2 * (n + 1)) ν t)
    (fun n => (L'.2.1 _ (refZ4_side_even n) t ht).2.2.2.1) x y'
  have hlhs := (((tI.sub tI').abs.add (tG.sub tG').abs).add (tJ.sub tJ').abs)
  -- the right side is eventually that of `ℤ⁴`
  have hrhs : ∀ᶠ n in atTop,
      Cb * ((b : ℝ) ^ m) ^ (-c) *
          (Real.exp (-c * torusDist (refZ4Reduce (b * (2 * (n + 1))) x) (refZ4Reduce _ y) / b) +
            Real.exp (-c * torusDist (refZ4Reduce (b * (2 * (n + 1))) x)
              (scaleSite b (refZ4Reduce (2 * (n + 1)) y')) / b)) =
        Cb * ((b : ℝ) ^ m) ^ (-c) *
          (Real.exp (-c * siteNorm (x - y) / b) + Real.exp (-c * siteNorm (x - (b : ℤ) • y') / b)) := by
    filter_upwards [refZ4_eventually_coord (x - y) hS, refZ4_eventually_coord (x - (b : ℤ) • y') hS]
      with n h₁ h₂
    rw [refZ4_torusDist_reduce x y (fun k => by simpa using h₁ k), refZ4_scaleSite_reduce,
      refZ4_torusDist_reduce x _ (fun k => by simpa using h₂ k)]
  refine le_of_tendsto_of_tendsto hlhs (tendsto_const_nhds.congr' (EventuallyEq.symm hrhs)) ?_
  exact Eventually.of_forall fun n => Hlev (2 * (n + 1)) (refZ4_side_even n) _ _ _

/-- The long line of `e.long` on `ℤ⁴` at `t ∈ (0, 1]`, from the tori of sides `N = 2(n + 1)`. -/
public theorem refZ4_long_pos (h1 : ReferenceZ4.limit.Stmt) {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b)
    {m : ℕ} {ν t : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) {B : ℝ}
    (Hlong : ∀ (N : ℕ) [NeZero N], Even N → ∀ x y : TorusSite N,
      |refCov b m N ν t x y - refCov b (m - 1) N ν t x y| ≤ B)
    (x : Site) :
    |refCovKernelZ4 b m ν t x - refCovKernelZ4 b (m - 1) ν t x| ≤ B := by
  have L := h1 b hb hodd m ν hν
  have L' := h1 b hb hodd (m - 1) ν hν
  have hS1 : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    (refZ4_tendsto_side 1).congr fun n => one_mul _
  have tC := refZ4_tendsto_diffKernel (refCovKernelZ4 b m ν t) (fun n => 2 * (n + 1)) hS1
    (fun n => refCov b m (2 * (n + 1)) ν t) (fun n => (L.2.1 _ (refZ4_side_even n) t ht).1) x 0
  have tC' := refZ4_tendsto_diffKernel (refCovKernelZ4 b (m - 1) ν t) (fun n => 2 * (n + 1)) hS1
    (fun n => refCov b (m - 1) (2 * (n + 1)) ν t) (fun n => (L'.2.1 _ (refZ4_side_even n) t ht).1) x 0
  rw [sub_zero] at tC tC'
  exact le_of_tendsto (tC.sub tC').abs (Eventually.of_forall fun n => Hlong _ (refZ4_side_even n) _ _)

/-- A bound at every `t ∈ (0, 1]` of a quantity continuous from the right at `t = 0` holds at `t = 0`. -/
public theorem refZ4_le_at_zero {f : ℝ → ℝ} {B : ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) 1, f t ≤ B) : f 0 ≤ B := by
  refine le_of_tendsto hf ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht using h t ht

end Phi44.Proofs
