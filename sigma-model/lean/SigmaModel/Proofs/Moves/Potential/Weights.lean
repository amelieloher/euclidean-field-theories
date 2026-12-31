module

public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Uniform exponential weights and finite increments, P2:L1243–1247, L1600–1604. -/

public section

namespace SigmaModel.MovePotential

open Bg Bg.PathGeometry

theorem exponential_mass {v : ℝ} (hv : 0 < v) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℕ) [NeZero R] (x : Site R R),
      ∑ z, Real.exp (-v * siteDist z x) ≤ B := by
  let f (j : ℕ) := Real.exp (-v * j)
  have hs₀ := Real.summable_pow_mul_exp_neg_nat_mul 0 hv
  have hs₁ := Real.summable_pow_mul_exp_neg_nat_mul 1 hv
  have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) * f j) := by
    simpa only [add_mul, one_mul, pow_zero, pow_one, f] using hs₁.add hs₀
  refine ⟨1 + 4 * ∑' j : ℕ, ((j : ℝ) + 1) * f j, ?_, ?_⟩
  · have : 0 ≤ ∑' j : ℕ, ((j : ℝ) + 1) * f j := tsum_nonneg fun _ => by positivity
    linarith
  · intro R _ x
    have h := (TorusShellSum.proof R R x f (fun _ => by positivity) hs).2
    rw [tsum_fintype] at h
    simp only [dist_comm x] at h
    linarith

theorem exists_small_rate (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ Real.exp (v * r) - 1 ≤ ε := by
  refine ⟨Real.log (1 + ε) / (r + 1), div_pos (Real.log_pos (by linarith)) (by positivity), ?_⟩
  have hh : Real.log (1 + ε) / ((r : ℝ) + 1) * r ≤ Real.log (1 + ε) := by
    have hp : 0 ≤ Real.log (1 + ε) := (Real.log_pos (by linarith)).le
    calc
      _ ≤ Real.log (1 + ε) / ((r : ℝ) + 1) * ((r : ℝ) + 1) := by
        gcongr
        linarith
      _ = _ := by field_simp
  have he := Real.exp_le_exp.mpr hh
  rw [Real.exp_log (by positivity)] at he
  linarith

theorem relative_weight_error {R : ℕ} (x y z : Site R R) (r : ℕ)
    {v : ℝ} (hv : 0 ≤ v) (hz : siteDist z y ≤ r) :
    |Real.exp (v * siteDist y x - v * siteDist z x) - 1| ≤ Real.exp (v * r) - 1 := by
  have h₁ := dist_triangle y z x
  rw [dist_comm y z] at h₁
  have h₂ := dist_triangle z y x
  have hb₁ : (siteDist y x : ℝ) ≤ r + (siteDist z x : ℝ) := by
    exact_mod_cast h₁.trans (Nat.add_le_add_right hz _)
  have hb₂ : (siteDist z x : ℝ) ≤ r + (siteDist y x : ℝ) := by
    exact_mod_cast h₂.trans (Nat.add_le_add_right hz _)
  have hhi := Real.exp_le_exp.mpr
    (show v * siteDist y x - v * siteDist z x ≤ v * r by nlinarith)
  have hlo := Real.exp_le_exp.mpr
    (show -(v * r) ≤ v * siteDist y x - v * siteDist z x by nlinarith)
  have hsym : 1 - Real.exp (-(v * r)) ≤ Real.exp (v * r) - 1 := by
    have hp : 0 < Real.exp (v * r) := Real.exp_pos _
    rw [Real.exp_neg]
    have he : 2 - Real.exp (v * r) ≤ 1 / Real.exp (v * r) := by
      apply (le_div_iff₀ hp).2
      nlinarith [sq_nonneg (Real.exp (v * r) - 1)]
    rw [one_div] at he
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Weighting a finite increment changes its normalized sum by at most the
relative weight error times its absolute variation. -/
theorem weighted_increment {R : ℕ} [NeZero R] (x y : Site R R) (r : ℕ)
    (A : Finset (Site R R)) (f : Site R R → ℝ) {v ε M : ℝ}
    (hv : 0 ≤ v) (he : Real.exp (v * r) - 1 ≤ ε)
    (hd : ∀ z ∈ A, siteDist z y ≤ r) (hf : ∀ z ∉ A, f z = 0)
    (hM : ∀ z ∈ A, |f z| ≤ M) :
    Real.exp (v * siteDist y x) * (∑ z, Real.exp (-v * siteDist z x) * f z) ≤
      (∑ z, f z) + A.card * (ε * M) := by
  have hε : 0 ≤ ε := (sub_nonneg.mpr (Real.one_le_exp (by positivity))).trans he
  rw [Finset.mul_sum]
  have hterm (z : Site R R) (hz : z ∈ A) :
      Real.exp (v * siteDist y x) * (Real.exp (-v * siteDist z x) * f z) ≤
        f z + ε * M := by
    rw [← mul_assoc, ← Real.exp_add, neg_mul, ← sub_eq_add_neg]
    have hh := (relative_weight_error x y z r hv (hd z hz)).trans he
    have h := mul_le_mul hh (hM z hz) (abs_nonneg _) hε
    rw [← abs_mul] at h
    linarith [le_abs_self ((Real.exp (v * siteDist y x - v * siteDist z x) - 1) * f z)]
  rw [← Finset.sum_subset (Finset.subset_univ A)
    (fun z _ hz => by rw [hf z hz, mul_zero, mul_zero])]
  calc
    _ ≤ ∑ z ∈ A, (f z + ε * M) := Finset.sum_le_sum hterm
    _ = (∑ z, f z) + A.card * (ε * M) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_subset (Finset.subset_univ A) (fun z _ hz => hf z hz)]

end SigmaModel.MovePotential
