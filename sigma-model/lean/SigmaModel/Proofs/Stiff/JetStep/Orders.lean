module

public import SigmaModel.Proofs.Stiff.JetStep.Kernel
public import SigmaModel.Proofs.Stiff.JetStep.Torus

/-!
# The algebra of the three orders

For `ReferenceJetStep` (P2:L2995–3023). The differences between the output and the next
reference at orders two, four and six, and the two scalar strip estimates.
-/

public section

namespace SigmaModel.ReferenceJetStep

noncomputable section

open scoped Matrix
open SigmaModel.Compact

variable {d s m : ℕ}

/-- Order two: the error of the output precision is carried by the two finite maps. -/
theorem order_two (hd : 0 < d) {J F F' : DriftTensor d (Site s s) 2}
    {D₁ D₂ E₁ E₂ : DriftTensor d (Site s s) 2} {K N S S' : Matrix (Site s s) (Site s s) ℝ}
    {t r ρ ε₁ ε₃ δ₁ δ₂ : ℝ} (ht : 0 ≤ t)
    (hJ : ∀ I w, J I w = K (I 0) (I 1) * inner ℝ (w 0) (w 1))
    (hF : ∀ I w, F I w = S (I 0) (I 1) * inner ℝ (w 0) (w 1) + t * D₁ I w + t ^ 2 * D₂ I w)
    (hF' : ∀ I w, F' I w =
      S' (I 0) (I 1) * inner ℝ (w 0) (w 1) + t * E₁ I w + t ^ 2 * E₂ I w)
    (h₁ : TensorLe (J - F) ρ ε₁)
    (h₃ : TensorLe (F' - fun I w => r * (N (I 0) (I 1) * inner ℝ (w 0) (w 1))) ρ ε₃)
    (d₁ : TensorLe (D₁ - E₁) ρ δ₁) (d₂ : TensorLe (D₂ - E₂) ρ δ₂) :
    MatrixLe (K - (r • N + S - S')) ρ (ε₁ + ε₃ + t * δ₁ + t ^ 2 * δ₂) := by
  intro x y
  let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hn : ‖e‖ = 1 := by simp [e]
  have he : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  let I : Fin 2 → Site s s := ![x, y]
  let w : Fin 2 → Amb d := fun _ => e
  have hw : ∀ a, ‖w a‖ ≤ 1 := fun _ => hn.le
  have hI : (diameter I : ℝ) = siteDist x y := by
    exact_mod_cast diameter_pair x y
  have a₁ := h₁ I w hw
  have a₃ := h₃ I w hw
  have b₁ := d₁ I w hw
  have b₂ := d₂ I w hw
  rw [hI] at a₁ a₃ b₁ b₂
  simp only [Pi.sub_apply] at a₁ a₃ b₁ b₂
  have hsum : (K - (r • N + S - S')) x y =
      (J I w - F I w) + (F' I w - r * (N (I 0) (I 1) * inner ℝ (w 0) (w 1))) +
        t * (D₁ I w - E₁ I w) + t ^ 2 * (D₂ I w - E₂ I w) := by
    rw [hJ, hF, hF']
    simp only [w, he, mul_one, I, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hsum]
  have c₁ := mul_le_mul_of_nonneg_left b₁ ht
  have c₂ := mul_le_mul_of_nonneg_left b₂ (sq_nonneg t)
  rw [← abs_of_nonneg ht, ← abs_mul, abs_of_nonneg ht] at c₁
  rw [← abs_of_nonneg (sq_nonneg t), ← abs_mul, abs_of_nonneg (sq_nonneg t)] at c₂
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    le_rfl).trans ?_
  exact (add_le_add (add_le_add (add_le_add a₁ a₃) c₁) c₂).trans_eq (by ring)

/-- Orders four and six: the prediction of the top difference, the change of the lower
inputs, the two output errors and the change of the ratio. -/
theorem order_high {P J F F' Pred F₀ F₁ : DriftTensor d (Site s s) m}
    {t r θ ρ π δ ε₁ ε₃ M : ℝ} (hθ : 1 / 2 ≤ θ) (hr : r ≠ 0)
    (hJ : ∀ I w, J I w = θ * P I w)
    (h₁ : TensorLe (J - F) ρ ε₁)
    (h₃ : TensorLe (F' - fun I w => r * (F₀ I w + t / r * F₁ I w)) ρ ε₃)
    (hd : TensorLe (F - F' - Pred) ρ δ) (hp : TensorLe Pred ρ π)
    (h₀ : TensorLe F₀ ρ M) :
    TensorLe (P - fun I w => F₀ I w + t / θ * F₁ I w) ρ
      (2 * (π + δ + ε₁ + ε₃ + |r - θ| * M)) := by
  intro I w hw
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  have a₁ := h₁ I w hw
  have a₃ := h₃ I w hw
  have ad := hd I w hw
  have ap := hp I w hw
  have a₀ := mul_le_mul_of_nonneg_left (h₀ I w hw) (abs_nonneg (r - θ))
  rw [← abs_mul] at a₀
  simp only [Pi.sub_apply] at a₁ a₃ ad ⊢
  have hsum : θ * (P I w - (F₀ I w + t / θ * F₁ I w)) =
      Pred I w + (F I w - F' I w - Pred I w) + (J I w - F I w) +
        (F' I w - r * (F₀ I w + t / r * F₁ I w)) + (r - θ) * F₀ I w := by
    rw [hJ]
    field_simp
    ring
  set X := P I w - (F₀ I w + t / θ * F₁ I w)
  have hbound : |θ * X| ≤ (π + δ + ε₁ + ε₃ + |r - θ| * M) * Real.exp (-ρ * diameter I) := by
    rw [hsum]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl).trans ?_
    exact (add_le_add (add_le_add (add_le_add (add_le_add ap ad) a₁) a₃) a₀).trans_eq
      (by ring)
  rw [abs_mul, abs_of_pos hθ0] at hbound
  have h2 : 1 / 2 * |X| ≤ θ * |X| := mul_le_mul_of_nonneg_right hθ (abs_nonneg _)
  rw [mul_assoc]
  linarith

/-- The two scalar strip estimates. `k₀, k₁, k₂` are the next reference coefficients, `N` and
`N'` the Schur kernels of the input and of the input reference, and `ℓ` the lifted remainder. -/
theorem scalar_strips {h t r θ B ν₀ ν₂ lam E : ℝ} {k₀ k₁ k₂ N N' ℓ : Lattice → ℝ}
    (s₀ : StripLe h k₀ B) (s₁ : StripLe h k₁ B) (s₂ : StripLe h k₂ B)
    (n₀ : StripLe h (N' - k₀) ν₀) (n₂ : StripLe h (N - N') ν₂) (sℓ : StripLe h ℓ lam)
    (hr : 1 / 2 ≤ r) (hθ : 1 / 2 ≤ θ) (ht : 0 ≤ t) (hrθ : |r - θ| ≤ E) :
    let W := (fun y => r * (k₀ y + t / r * k₁ y + (t / r) ^ 2 * k₂ y)) + N - N'
    StripLe h (W + ℓ - N) (|r - 1| * B + t * B + 2 * t ^ 2 * B + ν₀ + lam) ∧
    StripLe h (fun y => (W y + ℓ y) / θ - (k₀ y + t / θ * k₁ y + (t / θ) ^ 2 * k₂ y))
      (2 * (E * B + 4 * t ^ 2 * E * B + ν₂ + lam)) := by
  intro W
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  have hE : 0 ≤ E := (abs_nonneg _).trans hrθ
  have hB : 0 ≤ B := s₀.nonneg
  have h1r : 1 / r ≤ 2 := by
    rw [div_le_iff₀ hr0]
    linarith
  have h1θ : 1 / θ ≤ 2 := by
    rw [div_le_iff₀ hθ0]
    linarith
  constructor
  · have hsum : W + ℓ - N = (fun y => (r - 1) * k₀ y) + (fun y => t * k₁ y) +
        (fun y => t ^ 2 / r * k₂ y) - (N' - k₀) + ℓ := by
      funext y
      simp only [W, Pi.add_apply, Pi.sub_apply]
      field_simp
      ring
    rw [hsum]
    have h2 : |t ^ 2 / r| ≤ 2 * t ^ 2 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hr0.le), div_eq_mul_one_div, mul_comm 2]
      exact mul_le_mul_of_nonneg_left h1r (sq_nonneg _)
    refine ((((s₀.smul (r - 1)).add (s₁.smul t)).add (s₂.smul (t ^ 2 / r))).sub n₀
      |>.add sℓ).mono ?_
    rw [abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_right h2 hB
    linarith
  · have hsum : (fun y => (W y + ℓ y) / θ - (k₀ y + t / θ * k₁ y + (t / θ) ^ 2 * k₂ y)) =
        fun y => 1 / θ * ((((fun y => (r - θ) * k₀ y) : Lattice → ℝ) +
          ((fun y => t ^ 2 * (1 / r - 1 / θ) * k₂ y) : Lattice → ℝ) + (N - N') + ℓ) y) := by
      funext y
      simp only [W, Pi.add_apply, Pi.sub_apply]
      field_simp
      ring
    rw [hsum]
    have h3 : |t ^ 2 * (1 / r - 1 / θ)| ≤ 4 * t ^ 2 * E := by
      have he : 1 / r - 1 / θ = -(r - θ) * (1 / r) * (1 / θ) := by
        field_simp
        ring
      rw [abs_mul, abs_of_nonneg (sq_nonneg t), he, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ 1 / r), abs_of_nonneg (by positivity : 0 ≤ 1 / θ)]
      have h4 : |r - θ| * (1 / r) * (1 / θ) ≤ E * 2 * 2 :=
        mul_le_mul (mul_le_mul hrθ h1r (by positivity) hE) h1θ (by positivity) (by positivity)
      exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg t)).trans_eq (by ring)
    refine ((((s₀.smul (r - θ)).add (s₂.smul (t ^ 2 * (1 / r - 1 / θ)))).add n₂
      |>.add sℓ).smul (1 / θ)).mono ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / θ)]
    have h5 := mul_le_mul_of_nonneg_right hrθ hB
    have h6 := mul_le_mul_of_nonneg_right h3 hB
    refine mul_le_mul h1θ (by linarith) ?_ (by norm_num)
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hB)
      (mul_nonneg (abs_nonneg _) hB)) n₂.nonneg) sℓ.nonneg

end

end SigmaModel.ReferenceJetStep
