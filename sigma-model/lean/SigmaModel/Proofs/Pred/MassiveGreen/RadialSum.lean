module

public import SigmaModel.Defs.Obs.Grid
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Radial polynomial sums on the square lattice
Uniform shell mass estimate used in P2:L2423–2427.
-/

public section

namespace SigmaModel.MassiveGreen

private theorem nat_inv_sq_mass {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Summable (fun n : ℕ => (1 + r * n)⁻¹ ^ 2) ∧
    (∑' n : ℕ, (1 + r * n)⁻¹ ^ 2) ≤ 2 / r := by
  let g (n : ℕ) := (1 + r * n)⁻¹
  have hg (n : ℕ) : 0 < 1 + r * n := by positivity
  have hstep (n : ℕ) : g n ^ 2 ≤ 2 / r * (g n - g (n+1)) := by
    dsimp only [g]
    rw [Nat.cast_add, Nat.cast_one]
    have h : 0 < 1 + r * ((n : ℝ) + 1) := by positivity
    field_simp [ne_of_gt (hg n), ne_of_gt h, ne_of_gt hr]
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) n)]
  have hsum (N : ℕ) : (∑ n ∈ Finset.range N, g n ^ 2) ≤ 2 / r := by
    calc
      _ ≤ ∑ n ∈ Finset.range N, 2 / r * (g n - g (n+1)) :=
        Finset.sum_le_sum fun n _ => hstep n
      _ = 2 / r * (g 0 - g N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := by
        have : 0 ≤ g N := inv_nonneg.mpr (hg N).le
        dsimp [g] at *
        simp
        exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hs := summable_of_sum_range_le (fun n => sq_nonneg (g n)) hsum
  exact ⟨hs, hs.tsum_le_of_sum_range_le hsum⟩

private theorem int_inv_sq_mass {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Summable (fun n : ℤ => (1 + r * (n.natAbs : ℝ))⁻¹ ^ 2) ∧
    (∑' n : ℤ, (1 + r * (n.natAbs : ℝ))⁻¹ ^ 2) ≤ 4 / r := by
  obtain ⟨hs, hb⟩ := nat_inv_sq_mass hr hr₁
  let f (n : ℤ) := (1 + r * (n.natAbs : ℝ))⁻¹ ^ 2
  have hpos : Summable (fun n : ℕ => f n) := by simpa [f] using hs
  have hneg : Summable (fun n : ℕ => f (-(n : ℤ))) := by simpa [f] using hs
  have hf := summable_int_iff_summable_nat_and_neg.mpr ⟨hpos,hneg⟩
  refine ⟨hf, ?_⟩
  rw [← tsum_nat_add_neg_add_one hf]
  calc
    _ ≤ ∑' n : ℕ, 2 * f n := by
      apply hf.nat_add_neg_add_one.tsum_le_tsum _ (hpos.mul_left 2)
      intro n
      have h : f (-(n+1 : ℤ)) ≤ f n := by
        have he : (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ) := by push_cast; rfl
        rw [he]
        simp only [f, Int.natAbs_neg, Int.natAbs_natCast, Nat.cast_add, Nat.cast_one]
        gcongr
        omega
      linarith
    _ = 2 * ∑' n : ℕ, f n := tsum_mul_left
    _ ≤ 4 / r := by
      have hbase : (∑' n : ℕ, f n) ≤ 2 / r := by simpa [f] using hb
      calc
        2 * (∑' n : ℕ, f n) ≤ 2 * (2/r) := by gcongr
        _ = _ := by ring

/-- The counting mass of a two-dimensional polynomial shell is bounded
by a constant times the square of its radius. -/
theorem lattice_inv_four_mass {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    Summable (fun x : Lattice => (1 + r * (stepNorm x : ℝ))⁻¹ ^ 4) ∧
    (∑' x : Lattice, (1 + r * (stepNorm x : ℝ))⁻¹ ^ 4) ≤ 16 / r ^ 2 := by
  let f (n : ℤ) := (1 + r * (n.natAbs : ℝ))⁻¹ ^ 2
  obtain ⟨hf, hb⟩ := int_inv_sq_mass hr hr₁
  have hpair := hf.mul_of_nonneg hf (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  let g (x : Lattice) := f (x 0) * f (x 1)
  have hg : Summable g := (finTwoArrowEquiv ℤ).summable_iff.mpr hpair
  have hle (x : Lattice) : (1 + r * (stepNorm x : ℝ))⁻¹ ^ 4 ≤ g x := by
    dsimp [g, f, stepNorm]
    push_cast
    have h₀ : 0 < 1 + r * ((x 0).natAbs : ℝ) := by positivity
    have h₁ : 0 < 1 + r * ((x 1).natAbs : ℝ) := by positivity
    have h₂ : 0 < 1 + r * ((x 0).natAbs + (x 1).natAbs : ℝ) := by positivity
    have hx : (1 + r * ((x 0).natAbs : ℝ)) ≤
        1 + r * ((x 0).natAbs + (x 1).natAbs : ℝ) := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    have hy : (1 + r * ((x 1).natAbs : ℝ)) ≤
        1 + r * ((x 0).natAbs + (x 1).natAbs : ℝ) := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)
    have ha := (inv_le_inv₀ h₂ h₀).mpr hx
    have hb := (inv_le_inv₀ h₂ h₁).mpr hy
    rw [show (4:ℕ) = 2+2 by decide, pow_add]
    gcongr
  have hs := hg.of_nonneg_of_le (fun _ => by positivity) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans ?_⟩
  have he : (∑' x, g x) = ∑' p : ℤ × ℤ, f p.1 * f p.2 :=
    (finTwoArrowEquiv ℤ).tsum_eq (fun p : ℤ × ℤ => f p.1 * f p.2)
  rw [he, ← tsum_mul_tsum_of_summable_norm hf.norm hf.norm, ← pow_two]
  have hun : 0 ≤ ∑' n, f n := tsum_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ (4 / r)^2 := by gcongr
    _ = _ := by ring

end SigmaModel.MassiveGreen
