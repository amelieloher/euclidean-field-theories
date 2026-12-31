module

public import Phi44.Proofs.S12.Metric.FreshDerivative

/-!
# The two derivatives of one marked link

The coarse derivative has a direct leg to its derivative index. For
the fine derivative the outer link connects that index through the
summed fine site. Paper lines 3964–3966 use the same envelope once
the resulting coarse legs have been compared.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]
variable {μ : Measure (TorusField (b * N))}

private theorem metric_bounded_second_mul {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : AEStronglyMeasurable f ν)
    (hg : MemLp g 2 ν) (h : ∀ ω, |f ω| ≤ M) :
    MemLp (fun ω => f ω * g ω) 2 ν ∧
      lpNorm (fun ω => f ω * g ω) 2 ν ≤ M * lpNorm g 2 ν := by
  have hh := hg.abs.const_smul M
  have hp (ω) : ‖f ω * g ω‖ ≤ (M • fun ω => |g ω|) ω := by
    simp only [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h ω) (abs_nonneg _)
  refine ⟨hh.of_le (hf.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun ω => (hp ω).trans (le_abs_self _)),
    (lpNorm_mono_real hh hp).trans_eq ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hM,
    lpNorm_abs hg.aestronglyMeasurable _]

/-- Integrability and the full fresh error from the fine and coarse
derivative on one of the two links of the form. -/
public theorem metric_derivative_fresh_link_errors {a r c A B D K z : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hc : 8 * r ≤ c) (hb : 8 * r / (b : ℝ) ≤ a / 2)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (y₁ y₂ y : TorusSite N) (s : TorusField N)
    (J O E : TorusSite (b * N) → TorusField (b * N) → ℝ)
    (E' Q : TorusSite (b * N) → TorusSite (b * N) → TorusField (b * N) → ℝ)
    (hJm : ∀ u, AEStronglyMeasurable (J u) μ)
    (hOm : ∀ u, AEStronglyMeasurable (O u) μ)
    (hJ : ∀ u, ∀ᵐ φ ∂μ, |J u φ| ≤ B * exp (-c * torusDist u (scaleSite b y₂) / b))
    (hO : ∀ u φ, |O u φ| ≤ B * exp (-c * torusDist u (scaleSite b y) / b))
    (hE : ∀ u, MemLp (E u) 2 μ ∧ lpNorm (E u) 2 μ ≤
      A * exp (-c * torusDist u (scaleSite b y₁) / b) *
        (exp (-c * torusDist y₁ y) * envGrowth (2 * r) 1 ![y₁] (fun w => s w / 4)))
    (hE' : ∀ x u, MemLp (E' x u) 2 μ ∧ lpNorm (E' x u) 2 μ ≤
      A * exp (-c * torusDist u (scaleSite b y₁) / b) *
        (exp (-c * torusDist x (scaleSite b y₁) / b) * envGrowth (2 * r) 1 ![y₁] (fun w => s w / 4)))
    (hQm : ∀ u v, AEStronglyMeasurable (Q u v) μ)
    (hQ : ∀ u v φ, |Q u v φ| ≤ D * envGrowth a 1 ![u, v] (fun w => z * φ w))
    (hsite : ∀ u : TorusSite (b * N), MemLp (fun φ => exp |z * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |z * φ u|) 2 μ ≤ K *
        ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |s q / 4|) :
    let F := fun φ => (∑ u, ∑ v, E u φ * Q u v φ * J v φ) +
      ∑ x, ∑ u, ∑ v, (O x φ * E' x u φ) * Q u v φ * J v φ
    let C₀ := (A * B) * (D * K) * (b : ℝ) ^ 4 * (coerciveExpMass (a / 2) ^ 3 * exp (48 * r))
    let C := C₀ * (1 + B * coerciveExpMass (c / (2 * b))) * (2 * coerciveExpMass r ^ 2)
    Integrable F μ ∧ |∫ φ, F φ ∂μ| ≤ C * envGrowth r 1 (Fin.snoc ![y₁, y₂] y) (fun w => s w / 2) := by
  intro F C₀ C
  let ys : Fin 2 → TorusSite N := ![y₁, y₂]
  let S := envGrowth (2 * r) 1 ![y₁] (fun w => s w / 4)
  let W := envGrowth (4 * r) 1 ys (fun w => s w / 4)
  let d := fun (x : TorusSite (b * N)) (q : TorusSite N) =>
    exp (-c * torusDist x (scaleSite b q) / b)
  let G := fun φ => ∑ u, ∑ v, E u φ * Q u v φ * J v φ
  let G' := fun x φ => ∑ u, ∑ v, (O x φ * E' x u φ) * Q u v φ * J v φ
  have hS : 0 ≤ S := by
    simp only [S, envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hW : 0 ≤ W := by
    simp only [W, envGrowth, Pi.one_apply, one_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (exp_nonneg _) (sum_nonneg fun _ _ => exp_nonneg _)
  have hm : 0 ≤ coerciveExpMass (a / 2) := (coerciveExpMass_pos (half_pos ha)).le
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hc' : 0 < c := (by positivity : 0 < 8 * r).trans_le hc
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hMr : 0 < c / (2 * (b : ℝ)) := div_pos hc' (mul_pos (by norm_num) hb₀)
  have hrate : 2 * (4 * r) ≤ c := by linarith only [hc]
  have hscale : 2 * (4 * r) / (b : ℝ) ≤ a / 2 := by
    simpa only [show (2 : ℝ) * (4 * r) = 8 * r by ring] using hb
  have hG : Integrable G μ ∧ |∫ φ, G φ ∂μ| ≤ C₀ * W * (exp (-c * torusDist y₁ y) * S) := by
    have hg := metric_derivative_fresh_pair ha (show 0 < 4 * r by positivity) hrate hscale
      hA hB hD hK (mul_nonneg (exp_nonneg _) hS) y₁ y₂ s J E Q hJm hJ hE hQm hQ hsite
    simpa only [C₀, W, ys, G, show (12 : ℝ) * (4 * r) = 48 * r by ring] using hg
  have hEl (x u) : MemLp (fun φ => O x φ * E' x u φ) 2 μ ∧
      lpNorm (fun φ => O x φ * E' x u φ) 2 μ ≤ A * d u y₁ * ((B * (d x y * d x y₁)) * S) := by
    have h := metric_bounded_second_mul (mul_nonneg hB (exp_nonneg _)) (hOm x) (hE' x u).1 (hO x)
    refine ⟨h.1, h.2.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left (hE' x u).2 (mul_nonneg hB (exp_nonneg _))).trans_eq
      (by dsimp only [d, S]; ring)
  have hG' (x) : Integrable (G' x) μ ∧ |∫ φ, G' x φ ∂μ| ≤
      C₀ * W * ((B * (d x y * d x y₁)) * S) := by
    have hg := metric_derivative_fresh_pair ha (show 0 < 4 * r by positivity) hrate hscale
      hA hB hD hK (mul_nonneg (mul_nonneg hB (mul_nonneg (exp_nonneg _) (exp_nonneg _))) hS)
      y₁ y₂ s J (fun u φ => O x φ * E' x u φ) Q hJm hJ (hEl x) hQm hQ hsite
    simpa only [C₀, W, ys, G', show (12 : ℝ) * (4 * r) = 48 * r by ring] using hg
  have hGi : Integrable (fun φ => ∑ x, G' x φ) μ :=
    integrable_finsetSum _ (fun x _ => (hG' x).1)
  change Integrable (G + fun φ => ∑ x, G' x φ) μ ∧ _
  refine ⟨hG.1.add hGi, ?_⟩
  change |∫ φ, G φ + ∑ x, G' x φ ∂μ| ≤ _
  rw [integral_add hG.1 hGi, integral_finsetSum _ (fun x _ => (hG' x).1)]
  refine ((abs_add_le ..).trans (add_le_add hG.2 ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => (hG' x).2)))).trans ?_
  have hc₂ : 0 ≤ c - 2 * r := by linarith only [hc, hr]
  have he₁ : exp (-c * torusDist y₁ y) ≤ exp (-(2 * r) * torusDist y₁ y) :=
    exp_le_exp.mpr (by nlinarith only [mul_nonneg hc₂ (coercive_dist_nonneg y₁ y)])
  have he₂ : (∑ x, d x y * d x y₁) ≤
      coerciveExpMass (c / (2 * b)) * exp (-(2 * r) * torusDist y₁ y) := by
    have hd := metric_derivative_fine_leg (b := b) hc' y y₁
    rw [coercive_dist_comm y y₁] at hd
    refine hd.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (coerciveExpMass_pos hMr).le)
    have hc₄ : 0 ≤ c / 4 - 2 * r := by linarith only [hc]
    nlinarith only [mul_nonneg hc₄ (coercive_dist_nonneg y₁ y)]
  let d₀ := exp (-(2 * r) * torusDist y₁ y)
  let M := coerciveExpMass (c / (2 * b))
  have hrw : (∑ x, C₀ * W * (B * (d x y * d x y₁) * S)) =
      (C₀ * W * B * S) * ∑ x, d x y * d x y₁ := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hrw]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he₁ hS)
    (mul_nonneg hC₀ hW)
  have h₂ := mul_le_mul_of_nonneg_left he₂
    (show 0 ≤ C₀ * W * B * S by positivity)
  have h₃ : C₀ * W * (d₀ * S) + C₀ * W * B * S * (M * d₀) =
      (C₀ * (1 + B * M)) * (W * d₀ * S) := by ring
  have hm₀ : 0 ≤ M := (coerciveExpMass_pos hMr).le
  have hgeo := metric_derivative_fresh_envelope hr ys 0 y s
  change W * d₀ * S ≤ _ at hgeo
  refine (add_le_add h₁ h₂).trans (h₃.le.trans ?_)
  refine (mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ C₀ * (1 + B * M))).trans_eq ?_
  dsimp only [C, M, ys]
  ring

end Phi44.Proofs
