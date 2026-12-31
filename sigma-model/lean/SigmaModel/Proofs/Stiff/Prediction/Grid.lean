module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Stiff.Prediction.Perturb
import SigmaModel.Proofs.Compact.GridFacts.Weights
import SigmaModel.Proofs.Compact.Margins.Grid
import Mathlib.Tactic.Ring

/-!
# The observation of a perturbed form on one grid, for `UniformPrediction`

P2:L2363–2379, L2400–2408. `perturbed_observation`: the bounds of the observation of `K₀`
pass to `K` when `K - K₀` has small exponentially decaying entries and a small negative part.
`second_moment`: the second moment of `K + Qᵀ Q` from entry bounds of the parts of `K`.
-/

public section

open SigmaModel.Compact SigmaModel.Pred
open scoped Matrix

namespace SigmaModel.UniformPrediction

private theorem quadratic_add {X : Type*} [Fintype X] (K M : Matrix X X ℝ) (f : X → ℝ) :
    quadratic (K + M) f = quadratic K f + quadratic M f := by
  simp only [quadratic, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- The row sums of the prediction matrix are one. -/
private theorem prediction_row {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (K : Matrix g.X g.X ℝ) (hK : ∀ x, ∑ y, K x y = 0)
    (hCA : g.C φ K * g.A φ K = 1) (x : g.X) : ∑ Y, g.P φ K x Y = 1 := by
  have hA : g.A φ K *ᵥ (fun _ => 1) = (g.Q φ).transpose *ᵥ (fun _ => 1) := by
    have h0 : K *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      funext z
      simpa [Matrix.mulVec, dotProduct] using hK z
    have h1 : g.Q φ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
      funext Y
      simpa [Matrix.mulVec, dotProduct] using CompactGridFacts.Q_sum hφ hg hL Y
    rw [Grid.A, Matrix.add_mulVec, h0, zero_add, ← Matrix.mulVec_mulVec, h1]
  have hP : g.P φ K *ᵥ (fun _ => 1) = fun _ => 1 := by
    rw [Grid.P, ← Matrix.mulVec_mulVec, ← hA, Matrix.mulVec_mulVec, hCA, Matrix.one_mulVec]
  simpa [Matrix.mulVec, dotProduct] using congrFun hP x

/-- What is used of the observation of the unperturbed form `K₀`. -/
structure Base (g : Grid) (φ : ℝ → ℝ) (K₀ : Matrix g.X g.X ℝ) (c B csp r D : ℝ) : Prop where
  quadratic : IsQuadratic c B csp K₀
  coercive : ∀ f : g.X → ℝ,
    c * (dirichlet f + (∑ x, f x ^ 2) / (g.L : ℝ) ^ 2) ≤ Compact.quadratic (g.A φ K₀) f
  covariance : ∀ x y, |g.C φ K₀ x y| ≤ D * (g.L : ℝ) ^ 2 *
    Real.exp (-r * siteDist x y / g.L)
  inverse : g.C φ K₀ * g.A φ K₀ = 1
  prediction : g.PredictionBound φ K₀ r D

/-- What is used of the change `E` of the form. -/
structure Change {X : ℕ} [NeZero X] (E : Matrix (Site X X) (Site X X) ℝ) (e rate m : ℝ) :
    Prop where
  entry : ∀ x y, |E x y| ≤ e * Real.exp (-rate * siteDist x y)
  lower : ∀ f : Site X X → ℝ, -m * dirichlet f ≤ quadratic E f

/-- The observation bounds after a small change of the form. -/
theorem perturbed_observation {g : Grid} (hg : g.Legal) (hL10 : 10 ≤ g.L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (K₀ K : Matrix g.X g.X ℝ) {c B B' csp r D a rate e m : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hr : 0 < r) (hD : 0 < D) (har : a ≤ r / 2)
    (hrate : 0 < rate) (hcsp : 2 * csp ≤ rate) (haL : a / g.L ≤ rate / 2)
    (base : Base g φ K₀ c B csp r D) (change : Change (K - K₀) e rate m)
    (hK : K.transpose = K) (hKsum : ∀ x, ∑ y, K x y = 0)
    (he : 0 ≤ e) (he1 : e ≤ 1) (hm : m ≤ c / 2)
    (h1 : rowConst r D g.L * (e * (2 * (1 + 2 / rate)) ^ 2) ≤ 1 / 2)
    (h2 : 2 * rowConst r D g.L ^ 2 * (e * (2 * (1 + 2 / rate)) ^ 2) ≤ 1 / g.L)
    (hB : B + 1 ≤ B') (hBP : D + 3 * Real.exp (3 * a) ≤ B') (hBC : D + 1 ≤ B') :
    IsQuadratic (c / 2) B' csp K ∧
    (g.A φ K).transpose = g.A φ K ∧
    (∀ f, c / 2 * (dirichlet f + (∑ x, f x ^ 2) / (g.L : ℝ) ^ 2) ≤
      quadratic (g.A φ K) f) ∧
    g.A φ K * g.P φ K = (g.Q φ).transpose ∧
    g.PredictionBound φ K a B' ∧ (∀ x, ∑ Y, g.P φ K x Y = 1) ∧
    ∀ x y, |g.C φ K x y| ≤ B' * (g.L : ℝ) ^ 2 * Real.exp (-a * siteDist x y / g.L) := by
  have hdir (f : g.X → ℝ) : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMdir (f : g.X → ℝ) : -(c / 2 * dirichlet f) ≤ quadratic (K - K₀) f := by
    refine le_trans ?_ (change.lower f)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hm (hdir f))
  have hsplit : K = K₀ + (K - K₀) := (add_sub_cancel _ _).symm
  have hquad (f : g.X → ℝ) : quadratic K f = quadratic K₀ f + quadratic (K - K₀) f := by
    rw [← quadratic_add, ← hsplit]
  have hA : g.A φ K = g.A φ K₀ + (K - K₀) := by
    unfold Grid.A
    abel
  have hcoer (f : g.X → ℝ) :
      c / 2 * (dirichlet f + (∑ x, f x ^ 2) / (g.L : ℝ) ^ 2) ≤
        quadratic (g.A φ K) f := by
    rw [hA, quadratic_add]
    have hN : 0 ≤ (∑ x, f x ^ 2) / (g.L : ℝ) ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have := mul_nonneg hc.le hN
    have := base.coercive f
    have := hMdir f
    linarith
  have hLpos : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hunit : IsUnit (g.A φ K).det := by
    refine isUnit_det_of_quadratic_pos _ fun f hf => lt_of_lt_of_le ?_ (hcoer f)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    have hN : 0 < ∑ x, f x ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, sq_pos_of_ne_zero hx⟩
    exact mul_pos (half_pos hc) (add_pos_of_nonneg_of_pos (hdir f)
      (div_pos hN (pow_pos hLpos 2)))
  have hAC : g.A φ K * g.C φ K = 1 := Matrix.mul_nonsing_inv _ hunit
  have hCA : g.C φ K * g.A φ K = 1 := Matrix.nonsing_inv_mul _ hunit
  have hrow (x : g.X) : ∑ y, |(K - K₀) x y| * Real.exp (a / g.L * siteDist x y) ≤
      e * (2 * (1 + 2 / rate)) ^ 2 := by
    have hW : 2 / rate = 1 / (rate / 2) := (one_div_div _ _).symm
    rw [hW]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (site_exp_sum (a := rate / 2) (half_pos hrate) x) he)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    refine (mul_le_mul_of_nonneg_right (change.entry x y) (Real.exp_nonneg _)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) he
    have := mul_le_mul_of_nonneg_right haL (Nat.cast_nonneg (α := ℝ) (siteDist x y))
    linarith
  have hpert := perturbed_prediction hg hL10 hφ K₀ K (t := e * (2 * (1 + 2 / rate)) ^ 2)
    ha hr hD har base.covariance base.prediction base.inverse hAC hrow
    (mul_nonneg he (sq_nonneg _)) h1 h2
  refine ⟨⟨hK, hKsum, fun f => ?_, fun x y => ?_⟩, ?_, hcoer, ?_, ?_,
    prediction_row hg hL10 hφ K hKsum hCA, fun x y => ?_⟩
  · have h₀ := base.quadratic.2.2.1 f
    have h₁ := hMdir f
    have h₂ := mul_nonneg hc.le (hdir f)
    rw [hquad]
    linarith
  · have h₀ := base.quadratic.2.2.2 x y
    have hexp : Real.exp (-rate * siteDist x y) ≤ Real.exp (-2 * csp * siteDist x y) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have h₁ := (change.entry x y).trans
      (mul_le_mul he1 hexp (Real.exp_nonneg _) zero_le_one)
    have e1 : K x y = K₀ x y + (K - K₀) x y := by
      rw [Matrix.sub_apply, add_sub_cancel]
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)
  · simp only [Grid.A, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hK]
  · rw [Grid.P, ← Matrix.mul_assoc, hAC, Matrix.one_mul]
  · intro x Y μ
    exact (hpert.2 x Y μ).trans (mul_le_mul_of_nonneg_right hBP (Real.exp_nonneg _))
  · exact (hpert.1 x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)) (Real.exp_nonneg _))

/-- The second moment of a matrix with exponentially decaying entries. -/
theorem moment_of_entry {R : ℕ} [NeZero R] {M : Matrix (Site R R) (Site R R) ℝ}
    {K r b : ℝ} (hK : 0 ≤ K) (hr : 0 < r) (hb : b ≤ r / 2)
    (h : ∀ x y, |M x y| ≤ K * Real.exp (-r * siteDist x y)) (x : Site R R) :
    ∑ y, |M x y| * (siteDist x y : ℝ) ^ 2 * Real.exp (b * siteDist x y) ≤
      K * momentConst r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_moment_sum hr hb x) hK)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h x y) (sq_nonneg _))
    (Real.exp_nonneg _)).trans_eq ?_
  ring

/-- The second moment of the block term `Qᵀ Q`. -/
private theorem block_moment {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) {Bq a : ℝ} (hBq : 0 ≤ Bq) (ha : 0 ≤ a)
    (hQ : ∀ Y x, g.Q φ Y x ≤ Bq / (g.L : ℝ) ^ 2) (x : g.X) :
    ∑ y, |((g.Q φ).transpose * g.Q φ) x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (a / g.L * siteDist x y) ≤ 4 * Bq * Real.exp (2 * a) := by
  have hLpos : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by omega)
  have hzero (Y : g.Y) (z : g.X) (h : g.index z ≠ Y) : g.Q φ Y z = 0 := by
    simp [Grid.Q, Grid.raw, h]
  have he (y : g.X) : ((g.Q φ).transpose * g.Q φ) x y =
      g.Q φ (g.index x) x * g.Q φ (g.index x) y := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single (g.index x) (fun Y _ hY => ?_) (by simp)
    rw [Matrix.transpose_apply, hzero Y x (Ne.symm hY), zero_mul]
  have hterm (y : g.X) : |((g.Q φ).transpose * g.Q φ) x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (a / g.L * siteDist x y) ≤
      4 * Bq * Real.exp (2 * a) * g.Q φ (g.index x) y := by
    have hqx := CompactGridFacts.Q_nonneg hφ g (g.index x) x
    have hqy := CompactGridFacts.Q_nonneg hφ g (g.index x) y
    rw [he, abs_of_nonneg (mul_nonneg hqx hqy)]
    by_cases hy : g.index x = g.index y
    · have hd : (siteDist x y : ℝ) ≤ 2 * g.L := by
        exact_mod_cast CompactMargins.block_diameter g hg hy
      have hsq : (siteDist x y : ℝ) ^ 2 ≤ (2 * g.L) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
      have hexp : Real.exp (a / g.L * siteDist x y) ≤ Real.exp (2 * a) := by
        refine Real.exp_le_exp.mpr ?_
        refine (mul_le_mul_of_nonneg_left hd (div_nonneg ha hLpos.le)).trans_eq ?_
        field_simp
      refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (hQ _ x) hqy) hsq
        (sq_nonneg _) (mul_nonneg (div_nonneg hBq (sq_nonneg _)) hqy)) hexp
        (Real.exp_nonneg _) (mul_nonneg (mul_nonneg (div_nonneg hBq (sq_nonneg _)) hqy)
          (sq_nonneg _))).trans_eq ?_
      field_simp
      ring
    · rw [hzero _ y (Ne.symm hy), mul_zero, zero_mul, zero_mul, mul_zero]
  refine (Finset.sum_le_sum fun y _ => hterm y).trans_eq ?_
  rw [← Finset.mul_sum, CompactGridFacts.Q_sum hφ hg hL, mul_one]

/-- The second moment of `K + Qᵀ Q`, for `K = K₁ + K₂ + K₃` with decaying parts. -/
theorem second_moment {g : Grid} (hg : g.Legal) (hL : 10 ≤ g.L) {φ : ℝ → ℝ}
    (hφ : IsBump φ) {Bq a B : ℝ} (hBq : 0 ≤ Bq) (ha : 0 ≤ a)
    (hQ : ∀ Y x, g.Q φ Y x ≤ Bq / (g.L : ℝ) ^ 2)
    (K K₁ K₂ K₃ : Matrix g.X g.X ℝ) (hK : K = K₁ + K₂ + K₃)
    {e₁ e₂ e₃ r₁ r₂ r₃ : ℝ} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (he₃ : 0 ≤ e₃)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (ha₁ : a / g.L ≤ r₁ / 2) (ha₂ : a / g.L ≤ r₂ / 2) (ha₃ : a / g.L ≤ r₃ / 2)
    (h₁ : ∀ x y, |K₁ x y| ≤ e₁ * Real.exp (-r₁ * siteDist x y))
    (h₂ : ∀ x y, |K₂ x y| ≤ e₂ * Real.exp (-r₂ * siteDist x y))
    (h₃ : ∀ x y, |K₃ x y| ≤ e₃ * Real.exp (-r₃ * siteDist x y))
    (hB : e₁ * momentConst r₁ + e₂ * momentConst r₂ + e₃ * momentConst r₃ +
      4 * Bq * Real.exp (2 * a) ≤ B) (x : g.X) :
    ∑ y, |g.A φ K x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (a * siteDist x y / g.L) ≤ B := by
  have m₁ := moment_of_entry he₁ hr₁ ha₁ h₁ x
  have m₂ := moment_of_entry he₂ hr₂ ha₂ h₂ x
  have m₃ := moment_of_entry he₃ hr₃ ha₃ h₃ x
  have m₄ := block_moment hg hL hφ hBq ha hQ x
  have hterm (y : g.X) : |g.A φ K x y| * (siteDist x y : ℝ) ^ 2 *
      Real.exp (a * siteDist x y / g.L) ≤
      |K₁ x y| * (siteDist x y : ℝ) ^ 2 * Real.exp (a / g.L * siteDist x y) +
      |K₂ x y| * (siteDist x y : ℝ) ^ 2 * Real.exp (a / g.L * siteDist x y) +
      |K₃ x y| * (siteDist x y : ℝ) ^ 2 * Real.exp (a / g.L * siteDist x y) +
      |((g.Q φ).transpose * g.Q φ) x y| * (siteDist x y : ℝ) ^ 2 *
        Real.exp (a / g.L * siteDist x y) := by
    have e0 : a * siteDist x y / g.L = a / g.L * siteDist x y := by ring
    rw [e0]
    simp only [← add_mul]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (Real.exp_nonneg _)
    have e1 : g.A φ K x y = K₁ x y + K₂ x y + K₃ x y +
        ((g.Q φ).transpose * g.Q φ) x y := by
      rw [hK]
      rfl
    rw [e1]
    have t1 := abs_add_le (K₁ x y + K₂ x y + K₃ x y) (((g.Q φ).transpose * g.Q φ) x y)
    have t2 := abs_add_le (K₁ x y + K₂ x y) (K₃ x y)
    have t3 := abs_add_le (K₁ x y) (K₂ x y)
    linarith
  refine (Finset.sum_le_sum fun y _ => hterm y).trans ?_
  simp only [Finset.sum_add_distrib]
  linarith

end SigmaModel.UniformPrediction
