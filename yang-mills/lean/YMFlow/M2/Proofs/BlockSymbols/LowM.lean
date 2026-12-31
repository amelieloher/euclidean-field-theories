module

public import YMFlow.M2.Proofs.BlockSymbols.Weighted
public import YMFlow.M2.Proofs.BlockSymbols.OrthSum

/-!
# x.blocksymbols: linear algebra for the lower bounds at `t = 0` (11:371-379)

`NBd M n`: `n⁻¹ ≤ M` and `|Mu|² ≤ n⟨u, Mu⟩`, the bounds of the symbol of `(1-ϑ) + ϑ(𝒜𝒜*)⁻¹` uniform in `ϑ` (`nbd_path`).
`young_core` replaces the orthogonal decomposition of 11:375-379: for `w = Dχ + v + z` with `D*Nv = 0`, the gradient part `Dχ`
is bounded by `D*Nw` and `z`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.BlockSymbols

open Matrix
open scoped Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem qf_conj' (A : Matrix ι κ ℂ) (G : Matrix ι ι ℂ) (x : κ → ℂ) : qf (Aᴴ * (G * A)) x = qf G (A *ᵥ x) := by
  rw [qf, qf, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_adj, conjTranspose_conjTranspose]

theorem qf_gram (F : Matrix κ ι ℂ) (u : ι → ℂ) : qf (Fᴴ * F) u = nsq (F *ᵥ u) := by
  rw [qf, ← mulVec_mulVec, dot_mulVec_adj, conjTranspose_conjTranspose]; rfl

theorem nsq_add_le (x y : ι → ℂ) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  have := two_re_dot_le x y one_pos
  rw [nsq_add]; linarith

/-- The bounds of `N`. -/
structure NBd (M : Matrix ι ι ℂ) (n : ℝ) : Prop where
  pos : 0 < n
  herm : M.IsHermitian
  low : ∀ u, n⁻¹ * nsq u ≤ qf M u
  up : ∀ u, nsq (M *ᵥ u) ≤ n * qf M u

theorem NBd.nonneg {M : Matrix ι ι ℂ} {n : ℝ} (h : NBd M n) (u : ι → ℂ) : 0 ≤ qf M u :=
  (mul_nonneg (inv_pos.2 h.pos).le (nsq_nonneg u)).trans (h.low u)

theorem NBd.up2 {M : Matrix ι ι ℂ} {n : ℝ} (h : NBd M n) (u : ι → ℂ) : nsq (M *ᵥ u) ≤ n ^ 2 * nsq u := by
  have h1 := h.low (M *ᵥ u)
  have h2 := (two_re_le h.herm h.nonneg (M *ᵥ u) u (δ := n) h.pos).1
  have hn := h.pos
  have h3 := h.up u
  have h4 := two_re_dot_le (M *ᵥ u) u (δ := n⁻¹) (inv_pos.2 hn)
  rw [inv_inv] at h4
  have h5 : qf M u = (star (M *ᵥ u) ⬝ᵥ u).re := by rw [qf, re_dot_swap]
  rw [← h5] at h4
  have h6 : 2 * nsq (M *ᵥ u) ≤ n * (n⁻¹ * nsq (M *ᵥ u) + n * nsq u) := by nlinarith
  have e : n * (n⁻¹ * nsq (M *ᵥ u) + n * nsq u) = nsq (M *ᵥ u) + n ^ 2 * nsq u := by field_simp
  linarith

/-- The inverse has the lower bound `n⁻¹`. -/
theorem NBd.inv_low [DecidableEq ι] {M R : Matrix ι ι ℂ} {n : ℝ} (h : NBd M n) (hR : M * R = 1) (w : ι → ℂ) :
    n⁻¹ * nsq w ≤ qf R w := by
  have e : M *ᵥ (R *ᵥ w) = w := by rw [mulVec_mulVec, hR, one_mulVec]
  have h1 := h.up (R *ᵥ w)
  rw [e] at h1
  have h2 : qf M (R *ᵥ w) = qf R w := by rw [qf, e, re_dot_swap]; rfl
  rw [h2] at h1
  rwa [inv_mul_le_iff₀ h.pos]

/-- The symbol of `(1-ϑ) + ϑQ`, `Q = F*F`. -/
theorem nbd_path [DecidableEq ι] {F : Matrix κ ι ℂ} {G : Matrix ι κ ℂ} (hGF : G * F = 1) {α : ℝ} (hα : 0 < α)
    (hF : ∀ x, nsq (F *ᵥ x) ≤ α * nsq x) (hG : ∀ y, nsq (G *ᵥ y) ≤ α * nsq y) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    NBd (((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((θ : ℝ) : ℂ) • (Fᴴ * F)) (1 + α) := by
  set M := ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + ((θ : ℝ) : ℂ) • (Fᴴ * F)
  have h1 : 0 ≤ 1 - θ := by linarith [hθ.2]
  have h2 := hθ.1
  have hq : ∀ u, qf M u = (1 - θ) * nsq u + θ * nsq (F *ᵥ u) := fun u => by
    have : qf M u = (1 - θ) * qf 1 u + θ * qf (Fᴴ * F) u := by
      simp only [M, qf, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul]
    rw [this, qf_gram]
    simp [qf, nsq]
  have hM : M.IsHermitian := by
    show Mᴴ = M
    simp only [M, conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  have hn : 0 < 1 + α := by linarith
  have h0 : ∀ u, 0 ≤ qf M u := fun u => by
    rw [hq]; exact add_nonneg (mul_nonneg h1 (nsq_nonneg _)) (mul_nonneg h2 (nsq_nonneg _))
  have hle : ∀ u, qf M u ≤ (1 + α) * nsq u := fun u => by
    rw [hq]
    nlinarith [nsq_nonneg u, hF u, mul_le_mul_of_nonneg_left (hF u) h2, mul_nonneg hα.le (nsq_nonneg u),
      mul_nonneg h2 (nsq_nonneg u), mul_nonneg h1 (mul_nonneg hα.le (nsq_nonneg u))]
  refine ⟨hn, hM, fun u => ?_, fun u => ?_⟩
  · rw [inv_mul_le_iff₀ hn, hq]
    have h3 := hG (F *ᵥ u)
    rw [mulVec_mulVec, hGF, one_mulVec] at h3
    nlinarith [nsq_nonneg u, nsq_nonneg (F *ᵥ u), mul_le_mul_of_nonneg_left h3 h2, mul_nonneg h2 (nsq_nonneg (F *ᵥ u)),
      mul_nonneg h1 (mul_nonneg hα.le (nsq_nonneg u))]
  · have h3 := (two_re_le hM h0 (M *ᵥ u) u (δ := 1 + α) hn).1
    have h4 : (1 + α)⁻¹ * qf M (M *ᵥ u) ≤ nsq (M *ᵥ u) := by rw [inv_mul_le_iff₀ hn]; exact hle _
    have e : (star (M *ᵥ u) ⬝ᵥ (M *ᵥ u)).re = nsq (M *ᵥ u) := rfl
    rw [e] at h3
    linarith

/-- The gradient part. -/
theorem young_core {D : Matrix ι κ ℂ} {M : Matrix ι ι ℂ} {n : ℝ} (hM : NBd M n) {w v z : ι → ℂ} {χ : κ → ℂ}
    (hw : w = D *ᵥ χ + v + z) (hv : Dᴴ *ᵥ (M *ᵥ v) = 0) {μ : ℝ} (hμ : 0 ≤ μ)
    (hχ : ∃ χ', D *ᵥ χ' = D *ᵥ χ ∧ μ * nsq χ' ≤ nsq (D *ᵥ χ)) :
    μ * nsq (D *ᵥ χ) ≤ 4 * n ^ 2 * nsq (Dᴴ *ᵥ (M *ᵥ w)) + 4 * n ^ 4 * μ * nsq z := by
  have hn := hM.pos
  rcases hμ.eq_or_lt with h0 | hμ
  · rw [← h0]; simp only [zero_mul, mul_zero, add_zero]; exact mul_nonneg (by positivity) (nsq_nonneg _)
  obtain ⟨χ', e1, h1⟩ := hχ
  set y := Dᴴ *ᵥ (M *ᵥ w)
  have e2 : (star χ' ⬝ᵥ y).re = qf M (D *ᵥ χ) + (star (D *ᵥ χ) ⬝ᵥ (M *ᵥ z)).re := by
    have : y = Dᴴ *ᵥ (M *ᵥ (D *ᵥ χ)) + Dᴴ *ᵥ (M *ᵥ z) := by
      simp only [y, hw, mulVec_add, hv, add_zero]
    have s : ∀ u, star χ' ⬝ᵥ (Dᴴ *ᵥ u) = star (D *ᵥ χ) ⬝ᵥ u := fun u => by
      rw [dot_mulVec_adj, conjTranspose_conjTranspose, e1]
    rw [this, dotProduct_add, s, s, Complex.add_re]; rfl
  have h2 := hM.low (D *ᵥ χ)
  have h3 := two_re_dot_le χ' y (δ := μ * (2 * n)⁻¹) (by positivity)
  have h4 := two_re_dot_le (D *ᵥ χ) (-(M *ᵥ z)) (δ := (2 * n)⁻¹) (by positivity)
  have h5 := hM.up2 z
  have e3 : nsq (-(M *ᵥ z)) = nsq (M *ᵥ z) := by simp [nsq]
  rw [dotProduct_neg, Complex.neg_re, e3, inv_inv] at h4
  have h6 : μ * (2 * n)⁻¹ * nsq χ' ≤ (2 * n)⁻¹ * nsq (D *ᵥ χ) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * n)⁻¹ by positivity)
    linarith
  set X := nsq (D *ᵥ χ)
  have h7 : n⁻¹ * X ≤ (μ * (2 * n)⁻¹)⁻¹ * nsq y + 2 * n * (n ^ 2 * nsq z) := by
    have e4 : n⁻¹ * X = (2 * n)⁻¹ * X + (2 * n)⁻¹ * X := by field_simp; ring
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * n by positivity)
    linarith
  have h8 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ μ * n by positivity)
  have e5 : μ * n * (n⁻¹ * X) = μ * X := by field_simp
  have e6 : μ * n * ((μ * (2 * n)⁻¹)⁻¹ * nsq y + 2 * n * (n ^ 2 * nsq z)) =
      2 * n ^ 2 * nsq y + 2 * n ^ 4 * μ * nsq z := by field_simp
  rw [e5, e6] at h8
  have hy : 0 ≤ n ^ 2 * nsq y := mul_nonneg (by positivity) (nsq_nonneg _)
  have hz : 0 ≤ n ^ 4 * μ * nsq z := mul_nonneg (by positivity) (nsq_nonneg _)
  linarith

/-- `qf` of `□` in the form `G + ND R D*N`. -/
theorem qf_box {G M : Matrix ι ι ℂ} {D : Matrix ι κ ℂ} {R : Matrix κ κ ℂ} (hM : M.IsHermitian) (w : ι → ℂ) :
    qf (G + M * (D * (R * Dᴴ)) * M) w = qf G w + qf R (Dᴴ *ᵥ (M *ᵥ w)) := by
  have e : M * (D * (R * Dᴴ)) * M = (Dᴴ * M)ᴴ * (R * (Dᴴ * M)) := by
    rw [conjTranspose_mul, hM.eq, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  have h : qf (G + M * (D * (R * Dᴴ)) * M) w = qf G w + qf (M * (D * (R * Dᴴ)) * M) w := by
    simp [qf, add_mulVec, dotProduct_add]
  rw [h, e, qf_conj', mulVec_mulVec]

/-- `(1-VV*)` kills the range of an isometry and does not increase the norm. -/
theorem nsq_compl_le [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1) (w : ι → ℂ) (u : κ → ℂ) :
    nsq ((1 - V * Vᴴ) *ᵥ w) ≤ nsq (w - V *ᵥ u) := by
  have e : (1 - V * Vᴴ) *ᵥ w = (1 - V * Vᴴ) *ᵥ (w - V *ᵥ u) := by
    rw [mulVec_sub, mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc, hV, Matrix.mul_one, Matrix.one_mul, sub_self,
      zero_mulVec, sub_zero]
  rw [e]
  set y := w - V *ᵥ u
  have h1 : (1 - V * Vᴴ) *ᵥ y = y - V *ᵥ (Vᴴ *ᵥ y) := by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have h2 : star ((1 - V * Vᴴ) *ᵥ y) ⬝ᵥ (V *ᵥ (Vᴴ *ᵥ y)) = 0 := by
    rw [dot_mulVec_adj, h1, mulVec_sub, mulVec_mulVec (_) (Vᴴ) V, hV, one_mulVec, sub_self, star_zero, zero_dotProduct]
  have h3 : nsq y = nsq ((1 - V * Vᴴ) *ᵥ y) + nsq (V *ᵥ (Vᴴ *ᵥ y)) := by
    have : y = (1 - V * Vᴴ) *ᵥ y + V *ᵥ (Vᴴ *ᵥ y) := by rw [h1]; simp
    conv_lhs => rw [this, nsq_add, h2]
    simp
  linarith [nsq_nonneg (V *ᵥ (Vᴴ *ᵥ y))]

end YMFlow.M2.Proofs.BlockSymbols
