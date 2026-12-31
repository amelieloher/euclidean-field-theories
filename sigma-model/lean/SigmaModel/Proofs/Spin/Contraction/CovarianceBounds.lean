module

public import SigmaModel.Defs.Obs.Torus
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Uniform covariance diagonals for SpinCentredContraction

L3445. At fixed side, covariance decay bounds the variance of every
auxiliary site independently of the period.
-/

public section

namespace SigmaModel.SpinContraction

private theorem folded_covariance_le {a B : ℝ} (ha : 0 < a) (C : Lattice → Lattice → ℝ)
    (hk : KernelLe (fun x y => euclNorm (x - y)) a C B B)
    {X : Type} [AddCommGroup X] (T : Periods X) (x : X) :
    |foldKernel T.lift T.proj C x x| ≤ B := by
  let f (y : Lattice) := Real.exp (a * euclNorm (T.lift x - y)) * ‖C (T.lift x) y‖
  have hfs : Summable f := (hk.1 (T.lift x)).1
  have hfb : ∑' y, f y ≤ B := (hk.1 (T.lift x)).2
  have hnon (y : Lattice) : 0 ≤ f y := by positivity
  have hle (y : Lattice) : ‖C (T.lift x) y‖ ≤ f y :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
      (mul_nonneg ha.le (ObsTorus.euclNorm_nonneg _)))
  have hsub := hfs.subtype (fun y => T.proj y = x)
  let I := {y : Lattice // T.proj y = x}
  have hi : Summable (fun y : I => ‖C (T.lift x) y.1‖) :=
    hsub.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => hle y.1
  unfold foldKernel
  calc
    |∑' y : I, C (T.lift x) y.1| ≤ ∑' y : I, ‖C (T.lift x) y.1‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hi
    _ ≤ ∑' y : I, f y.1 := Summable.tsum_le_tsum (fun y : I => hle y.1) hi hsub
    _ ≤ ∑' y : Lattice, f y := Summable.tsum_subtype_le f {y | T.proj y = x} hnon hfs
    _ ≤ B := hfb

/-- Uniform diagonal bounds of the periodized covariance. -/
theorem folded_covariance_diagonal (hCov : Covariance.Stmt)
    (A : ℕ → ℝ) (F : FormClass) (L : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : StepGrid), g.IsRegular A → g.side = L →
      ∀ (κ : Lattice → ℝ) (C : Lattice → Lattice → ℝ),
        IsForm F κ → g.IsCovariance κ C →
        ∀ {X : Type} [AddCommGroup X] (T : Periods X) (x : X),
          |foldKernel T.lift T.proj C x x| ≤ B := by
  obtain ⟨a, B, ha, hB, hcov⟩ := hCov A F L
  refine ⟨B, hB, fun g hg hs κ C hκ hC X _ T x => ?_⟩
  obtain ⟨_, C', _, heq, hbound, _⟩ := hcov g hg hs κ hκ
  rw [heq C hC]
  exact folded_covariance_le ha C' hbound T x

end SigmaModel.SpinContraction
