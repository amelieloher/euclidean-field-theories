module

public import YMFlow.M1.Defs.Gauge
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.SUChart.SUChart02
import YMFlow.Lib.SUChart.SUChart06

/-!
# SmallBall, helper: the Frobenius distance on `SU(N)`, `|·|`, and Lipschitz bounds of `exp` and `log`

`fd V W = ‖V - W‖` (Frobenius norm) is invariant under left and right multiplication by `SU(N)`, and
`|V| = fd V 1 / √N`. The exponential is Lipschitz near `0` (`hasStrictFDerivAt_exp_zero`) and the
logarithm `logMat` of `LogRadius` is Lipschitz near `1` (`ContDiffAt.exists_lipschitzOnWith`).
The lemmas `frob_sq`, `frob_sq_sub_one`, `absSU_eq`, `norm_mul_unitary`, `lie_norm_sq_frob` are copied
from M1 (`Proofs/SU/Norm.lean`), `rho_mem_Icc` from `tests/Tests.lean`, `continuousOn_logSU` from M1
(`Proofs/SmallFine/Meas.lean`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace YMFlow.M2.Proofs.SmallBall

variable {N : ℕ}

theorem norm_unitary_mul (M W : Matrix (Fin N) (Fin N) ℂ)
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) : ‖W * M‖ = ‖M‖ := by
  have h2 := Unitary.star_mul_self_of_mem hW
  have : ‖W * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [Matrix.star_eq_conjTranspose] at h2
    have e : (W * M)ᴴ * (W * M) = Mᴴ * (Wᴴ * W) * M := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Lib.Misc.frob_sq, Lib.Misc.frob_sq, e, h2, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

/-- The Frobenius distance of two elements of `SU(N)`. -/
@[expose] def fd (V W : SU N) : ℝ := ‖Lib.SUChart.mat V - Lib.SUChart.mat W‖

theorem fd_nonneg (V W : SU N) : 0 ≤ fd V W := norm_nonneg _

theorem fd_comm (V W : SU N) : fd V W = fd W V := by
  unfold fd; rw [← norm_neg, neg_sub]

theorem fd_triangle (V U W : SU N) : fd V W ≤ fd V U + fd U W := by
  unfold fd
  calc ‖Lib.SUChart.mat V - Lib.SUChart.mat W‖ = ‖(Lib.SUChart.mat V - Lib.SUChart.mat U) + (Lib.SUChart.mat U - Lib.SUChart.mat W)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _

theorem fd_mul_left (U V W : SU N) : fd (U * V) (U * W) = fd V W := by
  unfold fd
  have : Lib.SUChart.mat (U * V) - Lib.SUChart.mat (U * W) = Lib.SUChart.mat U * (Lib.SUChart.mat V - Lib.SUChart.mat W) := by
    simp only [Matrix.mul_sub]; rfl
  rw [this, norm_unitary_mul _ _ (Lib.SUChart.mem_unitary U)]

theorem fd_mul_right (U V W : SU N) : fd (V * U) (W * U) = fd V W := by
  unfold fd
  have : Lib.SUChart.mat (V * U) - Lib.SUChart.mat (W * U) = (Lib.SUChart.mat V - Lib.SUChart.mat W) * Lib.SUChart.mat U := by
    simp only [Matrix.sub_mul]; rfl
  rw [this, Lib.SUChart.norm_mul_unitary _ _ (Lib.SUChart.mem_unitary U)]

theorem absSU_eq_fd (hN : 0 < N) (V : SU N) : absSU V = fd V 1 / Real.sqrt N := Lib.SUChart.absSU_eq hN V

theorem fd_le_sqrt_absSU (hN : 0 < N) (V : SU N) : fd V 1 = Real.sqrt N * absSU V := by
  have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  rw [absSU_eq_fd hN]; field_simp

theorem norm_le_norm_mat (hN : 0 < N) (A : Lie N) : ‖A‖ ≤ ‖A.mat‖ := by
  rw [Lib.SUChart.frob_lie]
  have : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  nlinarith [norm_nonneg A]

/-- The exponential is Lipschitz near `0`: `|exp X| ≤ K ‖X‖` for `‖X‖ < r`. -/
theorem exists_absSU_expSU_le (hN : 0 < N) :
    ∃ K r : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ X : Lie N, ‖X‖ < r → absSU (expSU X) ≤ K * ‖X‖ := by
  obtain ⟨K, t, ht, hK⟩ := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
    (𝔸 := Matrix (Fin N) (Fin N) ℂ)).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨K, ε / Real.sqrt N, div_pos hε hsN, K.2, fun X hX => ?_⟩
  have hXm : X.mat ∈ t := hball (by
    rw [Metric.mem_ball, dist_zero_right, Lib.SUChart.frob_lie]
    rw [lt_div_iff₀ hsN] at hX; linarith)
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ t := hball (Metric.mem_ball_self hε)
  have h := hK.norm_sub_le hXm h0
  rw [NormedSpace.exp_zero, sub_zero, Lib.SUChart.frob_lie] at h
  rw [Lib.SUChart.absSU_eq hN]
  change ‖NormedSpace.exp X.mat - 1‖ / Real.sqrt N ≤ _
  rw [div_le_iff₀ hsN]
  calc _ ≤ (K : ℝ) * (Real.sqrt N * ‖X‖) := h
    _ = _ := by ring

/-- The logarithm is Lipschitz near `1` for the Frobenius distance. -/
theorem exists_logSU_lip (hN : 0 < N) {c₁ : ℝ} (h : LogRadius N c₁) :
    ∃ K r : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ V W : SU N, fd V 1 < r → fd W 1 < r → absSU V < c₁ →
      absSU W < c₁ → ‖(logSU V).mat - (logSU W).mat‖ ≤ K * fd V W := by
  obtain ⟨hc₁, -, -, -, logMat, -, -, h6⟩ := h
  have h1 : ContDiffAt ℝ 1 logMat (Lib.SUChart.mat (1 : SU N)) :=
    ((h6 1 (by rw [Lib.SUChart.absSU_one' hN]; exact hc₁)).2.2).of_le (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K, ε, hε, K.2, fun V W hV hW hVc hWc => ?_⟩
  have hV' : Lib.SUChart.mat V ∈ t := hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hV)
  have hW' : Lib.SUChart.mat W ∈ t := hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hW)
  rw [← (h6 V hVc).2.1, ← (h6 W hWc).2.1]
  exact hK.norm_sub_le hV' hW'

end YMFlow.M2.Proofs.SmallBall
