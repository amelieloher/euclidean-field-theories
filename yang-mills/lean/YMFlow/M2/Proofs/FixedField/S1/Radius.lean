module

public import YMFlow.M2.Proofs.FixedField.S1.Rep
public import YMFlow.M2.Proofs.FixedField.S1.LogSmall
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# l.fixedfield, Step 1: a radius `δ` and a constant `C` of one torus

On the closed balls of radius `2δ` (sup norms): `Bch`, `Fphi`, `W_h ∘ exp` are `C⁶`, `exp ∘ Bch` is the
product, `|W_h ∘ exp|`, `‖D(W_h ∘ exp)‖`, `‖D Bch‖ ≤ C`; `exp` is injective on the `δ`-ball of `𝔰𝔲(N)`;
`exp(log V) = V`, `‖log V‖ ≤ (π/2)|V|` for `|V| ≤ δ`; `|log(J(x)/J(0))| ≤ C` for `‖x‖ ≤ δ`.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

open YMFlow.Lib.Taylor (Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- The radius and the constant of one torus. -/
structure Rad (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj) (Lc : ℕ+)
    (H : HaarChart N) (δ C : ℝ) : Prop where
  δ_pos : 0 < δ
  one_le_C : 1 ≤ C
  δ_le : δ ≤ Real.pi / N
  δ_lt : 2 * δ < H.r
  bch_smooth : ∀ p : Fld K Lc × Fld K Lc, ‖p‖ ≤ 2 * δ → ContDiffAt ℝ 6 (Bch (N := N)) p
  bch_mul : ∀ p : Fld K Lc × Fld K Lc, ‖p‖ ≤ 2 * δ →
    ∀ e, expSU (Bch p e) = expSU (p.1 e) * expSU (p.2 e)
  bch_deriv : ∀ p : Fld K Lc × Fld K Lc, ‖p‖ ≤ 2 * δ → ‖fderiv ℝ (Bch (N := N)) p‖ ≤ C
  inj : ∀ x y : Lie N, ‖x‖ ≤ δ → ‖y‖ ≤ δ → expSU x = expSU y → x = y
  log : ∀ V : SU N, absSU V ≤ δ → expSU (logSU V) = V ∧ ‖logSU V‖ ≤ Real.pi / 2 * absSU V
  phi_smooth : ∀ w : Fld K Lc × Field (Torus Lc) (Lie N), ‖w‖ ≤ 2 * δ →
    ContDiffAt ℝ 6 (Fphi K (W 0) Lc) w
  psi_smooth : ∀ (h : Fin (q + 1)) (A : Fld K Lc), ‖A‖ ≤ 2 * δ →
    ContDiffAt ℝ 6 (psiW (W h).toLocalTerms) A
  psi_bound : ∀ (h : Fin (q + 1)) (A : Fld K Lc), ‖A‖ ≤ 2 * δ →
    |psiW (W h).toLocalTerms A| ≤ C ∧ ‖fderiv ℝ (psiW (W h).toLocalTerms) A‖ ≤ C
  logJ : ∀ x : Lie N, ‖x‖ ≤ δ → |Real.log (H.J x / H.J 0)| ≤ C

theorem ball_of_eventually {E : Type*} [SeminormedAddCommGroup E] {P : E → Prop}
    (h : ∀ᶠ y in 𝓝 0, P y) : ∃ δ > 0, ∀ y, ‖y‖ ≤ δ → P y := by
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ε / 2, by positivity, fun y hy => hP (by rw [dist_zero_right]; linarith)⟩

theorem eventually_good {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiffAt ℝ 7 f 0) :
    ∀ᶠ y in 𝓝 0, ContDiffAt ℝ 6 f y ∧ ‖f y‖ < ‖f 0‖ + 1 ∧ ‖fderiv ℝ f y‖ < ‖fderiv ℝ f 0‖ + 1 := by
  have h6 : ContDiffAt ℝ 6 f 0 := hf.of_le (by norm_num)
  have h1 := h6.eventually (by simp)
  have h2 := hf.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖f 0‖))
  have h3 := (hf.continuousAt_fderiv (by norm_num)).norm.eventually
    (gt_mem_nhds (lt_add_one ‖fderiv ℝ f 0‖))
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  exact ⟨hy1, hy2, hy3⟩

end YMFlow.M2.Proofs.FixedField.S1
