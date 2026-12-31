module

public import YMFlow.M3.Proofs.TwoVertices.Sizes
import YMFlow.Lib.Misc.Misc06

/-!
# l.twovertices, helper: quadruples of a line and of a vertex

A line at one slot, `lineModel` with `κ = kU(P, Q)` and frame coefficients `S + c f(P - Q)`, with the two arguments
`P ∈ {p + u, p}`, `Q ∈ {p' + u', p'}`, gives a quadruple of the size `(R²)^n` with the gain `R⁻¹` per difference
(`slot_quad`): `S` is a quadruple of small terms and `f` is smooth on the annulus. A vertex gives the quadruples
`(V, V, V⁰, V⁰)`, `(V, V⁰, V, V⁰)` with `V⁰` its coefficient at `t = 0`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ}

/-- Bounds of a function on the annulus `R/4 ≤ |z| ≤ 4R`: `‖D^qF‖ ≤ M R^{-q}` for `q ≤ 2`. -/
def AnnB (F : (Dir → ℝ) → ℝ) (R M : ℝ) : Prop :=
  ∀ z, R / 4 ≤ enorm4 z → enorm4 z ≤ 4 * R →
    ContDiffAt ℝ ∞ F z ∧ ∀ q : ℕ, q ≤ 2 → ‖iteratedFDeriv ℝ q F z‖ ≤ M * R ^ (-(q : ℝ))

theorem AnnB.abs_le {F : (Dir → ℝ) → ℝ} {R M : ℝ} (h : AnnB F R M) {z : Dir → ℝ} (h1 : R / 4 ≤ enorm4 z)
    (h2 : enorm4 z ≤ 4 * R) : |F z| ≤ M := by
  have := (h z h1 h2).2 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  simpa using this

theorem lineModel_const_mul (X : Lie N) (κ c : ℝ) (F : ℕ → LieIdx N → ℝ) (n : ℕ) (α : LieIdx N) :
    lineModel X κ (fun j γ => c * F j γ) n α = c * lineModel X κ F n α := by
  simp only [lineModel, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun γ _ => by ring

/-- **The quadruple of a line at one slot.** -/
theorem slot_quad (X : Lie N) {R D c AS Mf : ℝ} {p u p' u' : Dir → ℝ} (hR : 2 ≤ R) (hD : 0 ≤ D)
    (hDR : 16 * D ≤ R) (hx1 : 3 * R / 8 ≤ enorm4 (p - p')) (hx2 : enorm4 (p - p') ≤ 7 * R / 2)
    (hpp : enorm4 p + enorm4 p' ≤ 4 * R * (1 + D)) (hu : enorm4 u ≤ D) (hu' : enorm4 u' ≤ D) (hc : |c| ≤ 1)
    {S₁₁ S₁₀ S₀₁ S₀₀ : ℕ → LieIdx N → ℝ}
    (hS : ∀ j : ℕ, j ≤ 2 → ∀ γ, QB (AS * (R ^ 2) ^ j) R⁻¹ (S₁₁ j γ) (S₁₀ j γ) (S₀₁ j γ) (S₀₀ j γ))
    {f : ℕ → LieIdx N → (Dir → ℝ) → ℝ} (hf : ∀ j : ℕ, j ≤ 2 → ∀ γ, AnnB (f j γ) R (Mf * (R ^ 2) ^ j))
    (n : ℕ) (hn : n ≤ 2) (α : LieIdx N) :
    QB (KLm X * (1 + 36 * (1 + D) ^ 2) ^ 2 * (AS + 6 * Mf * (1 + D) ^ 2) * (R ^ 2) ^ n) R⁻¹
      (lineModel X (Lib.Misc.kU (p + u) (p' + u')) (fun j γ => S₁₁ j γ + c * f j γ ((p + u) - (p' + u'))) n α)
      (lineModel X (Lib.Misc.kU (p + u) p') (fun j γ => S₁₀ j γ + c * f j γ ((p + u) - p')) n α)
      (lineModel X (Lib.Misc.kU p (p' + u')) (fun j γ => S₀₁ j γ + c * f j γ (p - (p' + u'))) n α)
      (lineModel X (Lib.Misc.kU p p') (fun j γ => S₀₀ j γ + c * f j γ (p - p')) n α) := by
  have hR0 : 0 < R := by linarith
  have hε : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
  have hε1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hκ0 := QB_kU (ρ := 4) (by linarith) (by norm_num) hD hpp hu hu'
  have hκ : QB (36 * (1 + D) ^ 2 * R ^ 2) R⁻¹ (Lib.Misc.kU (p + u) (p' + u')) (Lib.Misc.kU (p + u) p') (Lib.Misc.kU p (p' + u')) (Lib.Misc.kU p p') :=
    hκ0.mono hε (le_of_eq (by ring))
  have hF : ∀ j : ℕ, j ≤ 2 → ∀ γ, QB ((AS + 6 * Mf * (1 + D) ^ 2) * (R ^ 2) ^ j) R⁻¹
      (S₁₁ j γ + c * f j γ ((p + u) - (p' + u'))) (S₁₀ j γ + c * f j γ ((p + u) - p'))
      (S₀₁ j γ + c * f j γ (p - (p' + u'))) (S₀₀ j γ + c * f j γ (p - p')) := by
    intro j hj γ
    have h2 := QB_fun (F := f j γ) (x := p - p') (u := u) (u' := u') (M := Mf * (R ^ 2) ^ j) hR0 hx1 hx2 hD hu hu'
      (by linarith) (hf j hj γ)
    have e1 : (p - p') + (u - u') = (p + u) - (p' + u') := by abel
    have e2 : (p - p') + u = (p + u) - p' := by abel
    have e3 : (p - p') + -u' = p - (p' + u') := by abel
    rw [e1, e2, e3] at h2
    have h0 := h2.nonneg
    have h4 := (hS j hj γ).add (h2.const_mul c)
    refine h4.mono hε ?_
    have : |c| * (6 * (Mf * (R ^ 2) ^ j) * (1 + D) ^ 2) ≤ 6 * (Mf * (R ^ 2) ^ j) * (1 + D) ^ 2 :=
      mul_le_of_le_one_left h0 hc
    nlinarith
  exact QB.lineModel X hε hε1 (by positivity) (by positivity) hκ hF n hn α

/-! ## Vertices -/

/-- The coefficient at `t = 0` alone. -/
def v0 (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun j => if j = 0 then x 0 else 0

theorem pow_le_sq_pow {R : ℝ} (hR : 1 ≤ R) (j : ℕ) : R ^ j ≤ (R ^ 2) ^ j := by
  rw [← pow_mul]; exact pow_le_pow_right₀ hR (by omega)

theorem pow_le_sq_pow_inv {R : ℝ} (hR : 1 ≤ R) {j : ℕ} (hj : j ≠ 0) : R ^ j ≤ (R ^ 2) ^ j * R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have h1 : R ≤ R ^ j := le_self_pow₀ hR hj
  have h2 : 1 ≤ R ^ j * R⁻¹ := by rw [le_mul_inv_iff₀ hR0, one_mul]; exact h1
  have e : (R ^ 2) ^ j * R⁻¹ = R ^ j * (R ^ j * R⁻¹) := by rw [← pow_mul]; ring
  rw [e]
  have := pow_pos hR0 j
  nlinarith

theorem vq_B_nonneg {x : Fin 3 → ℝ} {B R : ℝ} (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) : 0 ≤ B := by
  have := hx 0
  simp only [Fin.val_zero, pow_zero, mul_one] at this
  exact (abs_nonneg _).trans this

theorem vq_le {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) (j : Fin 3) :
    |x j| ≤ B * (R ^ 2) ^ (j : ℕ) :=
  (hx j).trans (mul_le_mul_of_nonneg_left (pow_le_sq_pow hR _) (vq_B_nonneg hx))

theorem vq_v0_le {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) (j : Fin 3) :
    |v0 x j| ≤ B * (R ^ 2) ^ (j : ℕ) := by
  unfold v0
  split_ifs with h
  · subst h; exact vq_le hR hx 0
  · simpa using mul_nonneg (vq_B_nonneg hx) (pow_nonneg (by positivity) _)

theorem vq_diff_le {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) (j : Fin 3) :
    |x j - v0 x j| ≤ B * (R ^ 2) ^ (j : ℕ) * R⁻¹ := by
  have hB := vq_B_nonneg hx
  have hR0 : 0 < R := by linarith
  unfold v0
  split_ifs with h
  · subst h; simp only [sub_self, abs_zero]; positivity
  · rw [sub_zero, mul_assoc]
    have hj : (j : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    exact (hx j).trans (mul_le_mul_of_nonneg_left (pow_le_sq_pow_inv hR hj) hB)

theorem vq_self {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) (j : Fin 3) :
    QB (B * (R ^ 2) ^ (j : ℕ)) R⁻¹ (x j) (x j) (x j) (x j) :=
  QB.self (inv_nonneg.mpr (by linarith)) (vq_le hR hx j)

/-- `(V, V, V⁰, V⁰)`. -/
theorem vq_1 {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) (j : Fin 3) :
    QB (B * (R ^ 2) ^ (j : ℕ)) R⁻¹ (x j) (x j) (v0 x j) (v0 x j) := by
  have hB := vq_B_nonneg hx
  have hR0 : 0 < R := by linarith
  refine ⟨vq_v0_le hR hx j, vq_diff_le hR hx j, ?_, ?_⟩
  · simp only [sub_self, abs_zero]; positivity
  · simp only [sub_self, zero_sub, neg_add_cancel, abs_zero]; positivity

/-- `(V, V⁰, V, V⁰)`. -/
theorem vq_2 {x : Fin 3 → ℝ} {B R : ℝ} (hR : 1 ≤ R) (hx : ∀ j : Fin 3, |x j| ≤ B * R ^ (j : ℕ)) (j : Fin 3) :
    QB (B * (R ^ 2) ^ (j : ℕ)) R⁻¹ (x j) (v0 x j) (x j) (v0 x j) := by
  have hB := vq_B_nonneg hx
  have hR0 : 0 < R := by linarith
  refine ⟨vq_v0_le hR hx j, ?_, vq_diff_le hR hx j, ?_⟩
  · simp only [sub_self, abs_zero]; positivity
  · simp only [sub_sub_cancel_left, neg_add_cancel, abs_zero]; positivity

/-- A bound of `coefProd` from bounds of the factors. -/
theorem coefProd_le {m : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) {A : Fin m → ℝ} {f : Fin m → Fin 3 → ℝ}
    (h : ∀ (k : Fin m) (j : Fin 3), |f k j| ≤ A k * ρ ^ (j : ℕ)) (n : ℕ) :
    |coefProd f n| ≤ 3 ^ m * (9 ^ m * ∏ k, A k) * ρ ^ n :=
  (QB.coefProd le_rfl zero_le_one hρ (fun k j => QB.self le_rfl (h k j)) n).1

end YMFlow.M3.Proofs.TwoVertices
