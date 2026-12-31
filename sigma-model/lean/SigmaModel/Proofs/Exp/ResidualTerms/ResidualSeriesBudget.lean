module

public import SigmaModel.Proofs.Exp.ResidualTerms.JetConvergence
public import SigmaModel.Proofs.Exp.ResidualTerms.JetNeighborhood
public import SigmaModel.Proofs.Exp.ResidualTerms.Insertion

/-!
# Complete insertion-series budgets, at a fixed expansion point (L1616–L1628)

Both the trace and tangent differences have an absolutely summable differentiated
support budget with a distinguished residual factor.
-/

public section

namespace SigmaModel.ResidualWalks

open Filter
open scoped Topology Matrix

variable {I J E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [HasContDiffBump E]

private theorem trace_coefficient_le (k : ℕ) :
    |(-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1))| ≤ 1 := by
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity)]
  apply div_le_one_of_le₀
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · positivity

theorem trace_residual_rows {q d : ℝ} {r : ℕ} {z : E}
    {F G : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hd : 0 < d)
    (hF : JetRowBound q r z F (1 / 8)) (hG : JetRowBound q r z G (1 / 8))
    (hFG : JetRowBound q r z (fun v R => F v R - G v R) d) :
    JetRowBound q r z
      (fun v R i j => ∑' k : ℕ,
        (-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1)) *
          (F v R ^ (k + 1) - G v R ^ (k + 1)) i j) (8 * d) ∧
      ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
        (-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1)) *
          (F v R ^ (k + 1) - G v R ^ (k + 1)) i j := by
  have hloc : ∀ᶠ v in 𝓝 z,
      JetRowBound q r v F (1 / 4) ∧ JetRowBound q r v G (1 / 4) ∧
        JetRowBound q r v (fun v R => F v R - G v R) (2 * d) := by
    filter_upwards [hF.eventually_lt_bound (by norm_num : (1 : ℝ) / 8 < 1 / 4),
      hG.eventually_lt_bound (by norm_num : (1 : ℝ) / 8 < 1 / 4),
      hFG.eventually_lt_bound (by linarith : d < 2 * d)] with v h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let W (k : ℕ) (v : E) (R : Finset I) :=
    ((-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1))) • (F v R ^ (k + 1) - G v R ^ (k + 1))
  let B (k : ℕ) := 8 * d * (1 / 2 : ℝ) ^ (k + 1)
  have hB : Summable B := (summable_nat_add_iff 1).mpr
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left _)
  have hW (k : ℕ) (v : E) (hv : v ∈ Metric.ball z δ) : JetRowBound q r v (W k) (B k) := by
    obtain ⟨h₁, h₂, h₃⟩ := hball hv
    have h := (h₁.pow_sub_geometric hq (by positivity) h₂ h₃ (k + 1)).smul
      (c := (-1 : ℝ) ^ k / (2 * ((k : ℝ) + 1))) hq
    refine h.mono ?_
    dsimp [B]
    refine (mul_le_mul_of_nonneg_right (trace_coefficient_le k) (by positivity)).trans_eq ?_
    ring
  have h := JetRowBound.tsum_local hq r z δ hδ W B hB hW
  have hsum : (∑' k, B k) = 8 * d := by
    unfold B
    rw [tsum_mul_left]
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  refine ⟨by simpa only [W, Matrix.smul_apply, smul_eq_mul, hsum] using h, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hδ] with v hv
  intro R i j
  simpa only [W, Matrix.smul_apply, smul_eq_mul] using
    (JetRowBound.summable_entries hq r v W B hB (fun k => hW k v hv) R i j)

theorem tangent_residual_rows {q B d e : ℝ} {r : ℕ} {z : E}
    {F G C D D' E₀ E₁ : E → Finset I → Matrix J J ℝ}
    (hq : 1 ≤ q) (hB : 0 < B) (hd : 0 < d) (he : 0 < e)
    (hF : JetRowBound q r z F (1 / 8)) (hG : JetRowBound q r z G (1 / 8))
    (hFG : JetRowBound q r z (fun v R => F v R - G v R) d)
    (hC : JetRowBound q r z C B) (hD : JetRowBound q r z D' B)
    (hE : JetRowBound q r z E₁ B)
    (hDD : JetRowBound q r z (fun v R => D v R - D' v R) e)
    (hEE : JetRowBound q r z (fun v R => E₁ v R - E₀ v R) e) :
    JetRowBound q r z
      (fun v R i j => ∑' k : ℕ, (D v R * F v R ^ k * C v R * E₁ v R -
        D' v R * G v R ^ k * C v R * E₀ v R) i j)
      (2 * (4 * e * (2 * B) ^ 2 + 8 * d * (2 * B) ^ 3)) ∧
      ∀ᶠ v in 𝓝 z, ∀ R i j, Summable fun k : ℕ =>
        (D v R * F v R ^ k * C v R * E₁ v R -
        D' v R * G v R ^ k * C v R * E₀ v R) i j := by
  have hloc : ∀ᶠ v in 𝓝 z,
      JetRowBound q r v F (1 / 4) ∧ JetRowBound q r v G (1 / 4) ∧
      JetRowBound q r v (fun v R => F v R - G v R) (2 * d) ∧
      JetRowBound q r v C (2 * B) ∧ JetRowBound q r v D' (2 * B) ∧
      JetRowBound q r v E₁ (2 * B) ∧
      JetRowBound q r v (fun v R => D v R - D' v R) (2 * e) ∧
      JetRowBound q r v (fun v R => E₁ v R - E₀ v R) (2 * e) := by
    filter_upwards [hF.eventually_lt_bound (by norm_num : (1 : ℝ) / 8 < 1 / 4),
      hG.eventually_lt_bound (by norm_num : (1 : ℝ) / 8 < 1 / 4),
      hFG.eventually_lt_bound (by linarith : d < 2 * d),
      hC.eventually_lt_bound (by linarith : B < 2 * B),
      hD.eventually_lt_bound (by linarith : B < 2 * B),
      hE.eventually_lt_bound (by linarith : B < 2 * B),
      hDD.eventually_lt_bound (by linarith : e < 2 * e),
      hEE.eventually_lt_bound (by linarith : e < 2 * e)]
      with v h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hloc
  let W (k : ℕ) (v : E) (R : Finset I) :=
    D v R * F v R ^ k * C v R * E₁ v R - D' v R * G v R ^ k * C v R * E₀ v R
  let b (k : ℕ) := (4 * e * (2 * B) ^ 2 + 8 * d * (2 * B) ^ 3) * (1 / 2 : ℝ) ^ k
  have hb : Summable b :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_left _
  have hW (k : ℕ) (v : E) (hv : v ∈ Metric.ball z δ) : JetRowBound q r v (W k) (b k) := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hball hv
    have h := JetRowBound.tangent_difference hq (by positivity : 0 ≤ 2 * B)
      (by positivity : 0 ≤ 2 * d) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ (by positivity : 0 ≤ 2 * e) k
    refine h.mono ?_
    unfold b
    ring_nf
    exact le_rfl
  have h := JetRowBound.tsum_local hq r z δ hδ W b hb hW
  have hsum : (∑' k, b k) = 2 * (4 * e * (2 * B) ^ 2 + 8 * d * (2 * B) ^ 3) := by
    unfold b
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  refine ⟨by simpa only [W, hsum] using h, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hδ] with v hv
  intro R i j
  exact JetRowBound.summable_entries hq r v W b hb (fun k => hW k v hv) R i j

end SigmaModel.ResidualWalks
