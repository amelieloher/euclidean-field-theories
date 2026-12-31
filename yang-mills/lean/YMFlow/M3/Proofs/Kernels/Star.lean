module

public import YMFlow.M3.Proofs.Kernels.MatSy

/-!
# l.kernels, helper: the star product of symbols and the recursion for the inverse

For matrix symbols the terms of the magnetic star product (B:114, (e.star)) are
`M₁(F,J) = -(A/2)(∂₀F∂₁J - ∂₁F∂₀J)`, `M₂(F,J) = (A²/8)(∂₀²F∂₁²J + ∂₁²F∂₀²J - 2∂₀∂₁F∂₀∂₁J)`, and the right inverse of
`q = q₀ + tq₁ + t²q₂` is `g₀ = q₀⁻¹`, `g₁ = -g₀(q₁g₀ + M₁(q₀,g₀))`,
`g₂ = -g₀(q₂g₀ + q₁g₁ + M₁(q₁,g₀) + M₁(q₀,g₁) + M₂(q₀,g₀))`. Classes: `q₀ ∈ S²`, `q₁, q₂ ∈ S⁰`, `g₀ ∈ S^{-2}` give
`g₁ ∈ S^{-4}`, `g₂ ∈ S^{-6}`.
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Star

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The partial derivative `∂_b` of a matrix symbol. -/
def pdM (b : Dir) (σ : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) : Matrix ι ι ℂ := fderiv ℝ σ k (Pi.single b 1)

lemma IsSy.pdM {a : ℝ} {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : IsSy a σ) (b : Dir) : IsSy (a - 1) (pdM b σ) :=
  (h.pdir (Pi.single b 1)).congr fun k hk => by
    show fderivWithin ℝ σ Om k (Pi.single b 1) = _
    rw [fderivWithin_of_isOpen isOpen_Om hk]; rfl

/-- The first order term of the star product. -/
def M1 (Am : Matrix ι ι ℂ) (σ τ : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) : Matrix ι ι ℂ :=
  ((-(1 / 2 : ℂ)) • Am) * (pdM 0 σ k * pdM 1 τ k - pdM 1 σ k * pdM 0 τ k)

/-- The second order term of the star product. -/
def M2 (Am : Matrix ι ι ℂ) (σ τ : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) : Matrix ι ι ℂ :=
  ((1 / 8 : ℂ) • (Am * Am)) * (pdM 0 (pdM 0 σ) k * pdM 1 (pdM 1 τ) k + pdM 1 (pdM 1 σ) k * pdM 0 (pdM 0 τ) k -
    (2 : ℝ) • (pdM 0 (pdM 1 σ) k * pdM 0 (pdM 1 τ) k))

lemma isSy_M1 (Am : Matrix ι ι ℂ) {a b : ℝ} {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ) (hτ : IsSy b τ) :
    IsSy (a + b - 2) (M1 Am σ τ) := by
  have := (isSy_const ((-(1 / 2 : ℂ)) • Am)).mul (((hσ.pdM 0).mul (hτ.pdM 1)).sub ((hσ.pdM 1).mul (hτ.pdM 0)))
  rwa [show (0 : ℝ) + (a - 1 + (b - 1)) = a + b - 2 by ring] at this

lemma isSy_M2 (Am : Matrix ι ι ℂ) {a b : ℝ} {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : IsSy a σ) (hτ : IsSy b τ) :
    IsSy (a + b - 4) (M2 Am σ τ) := by
  have h1 := ((hσ.pdM 0).pdM 0).mul ((hτ.pdM 1).pdM 1)
  have h2 := ((hσ.pdM 1).pdM 1).mul ((hτ.pdM 0).pdM 0)
  have h3 := (((hσ.pdM 1).pdM 0).mul ((hτ.pdM 1).pdM 0)).const_smul 2
  have := (isSy_const ((1 / 8 : ℂ) • (Am * Am))).mul ((h1.add h2).sub h3)
  rwa [show (0 : ℝ) + (a - 1 - 1 + (b - 1 - 1)) = a + b - 4 by ring] at this

/-- `g₀ = q₀⁻¹`. -/
def g0 (q0 : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) : Matrix ι ι ℂ := Ring.inverse (q0 k)

/-- `g₁ = -g₀(q₁g₀ + M₁(q₀,g₀))`. -/
def g1 (Am : Matrix ι ι ℂ) (q0 q1 : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) : Matrix ι ι ℂ :=
  -(g0 q0 k * (q1 k * g0 q0 k + M1 Am q0 (g0 q0) k))

/-- `g₂ = -g₀(q₂g₀ + q₁g₁ + M₁(q₁,g₀) + M₁(q₀,g₁) + M₂(q₀,g₀))`. -/
def g2 (Am : Matrix ι ι ℂ) (q0 q1 q2 : (Dir → ℝ) → Matrix ι ι ℂ) (k : Dir → ℝ) : Matrix ι ι ℂ :=
  -(g0 q0 k * (q2 k * g0 q0 k + q1 k * g1 Am q0 q1 k + M1 Am q1 (g0 q0) k + M1 Am q0 (g1 Am q0 q1) k +
    M2 Am q0 (g0 q0) k))

/-- The data of a symbol `q₀ + tq₁ + t²q₂` near `0`. -/
def SymData (q0 q1 q2 : (Dir → ℝ) → Matrix ι ι ℂ) : Prop :=
  IsSy 2 q0 ∧ IsSy 0 q1 ∧ IsSy 0 q2 ∧ (∀ k ∈ Om, IsUnit (q0 k)) ∧ IsSy (-2) (g0 q0)

lemma SymData.isSy_g1 {Am : Matrix ι ι ℂ} {q0 q1 q2 : (Dir → ℝ) → Matrix ι ι ℂ} (h : SymData q0 q1 q2) :
    IsSy (-4) (g1 Am q0 q1) := by
  obtain ⟨h0, h1, -, -, hg⟩ := h
  have := (hg.mul ((h1.mul hg).add ((isSy_M1 Am h0 hg).mono (by norm_num : (0 : ℝ) + -2 ≤ 2 + -2 - 2)))).neg
  rwa [show (-2 : ℝ) + (0 + -2) = -4 by norm_num] at this

lemma SymData.isSy_g2 {Am : Matrix ι ι ℂ} {q0 q1 q2 : (Dir → ℝ) → Matrix ι ι ℂ} (h : SymData q0 q1 q2) :
    IsSy (-6) (g2 Am q0 q1 q2) := by
  have hg1 := h.isSy_g1 (Am := Am)
  obtain ⟨h0, h1, h2, -, hg⟩ := h
  have e1 : IsSy (-4) fun k => q2 k * g0 q0 k := (h2.mul hg).mono (by norm_num)
  have e2 : IsSy (-4) fun k => q1 k * g1 Am q0 q1 k := (h1.mul hg1).mono (by norm_num)
  have e3 : IsSy (-4) (M1 Am q1 (g0 q0)) := (isSy_M1 Am h1 hg).mono (by norm_num)
  have e4 : IsSy (-4) (M1 Am q0 (g1 Am q0 q1)) := (isSy_M1 Am h0 hg1).mono (by norm_num)
  have e5 : IsSy (-4) (M2 Am q0 (g0 q0)) := (isSy_M2 Am h0 hg).mono (by norm_num)
  have := (hg.mul ((((e1.add e2).add e3).add e4).add e5)).neg
  rwa [show (-2 : ℝ) + -4 = -6 by norm_num] at this

/-- **The star identities** at the orders `1` and `2` (order `0`: `q₀g₀ = 1`). -/
lemma star_one {Am : Matrix ι ι ℂ} {q0 q1 : (Dir → ℝ) → Matrix ι ι ℂ} {k : Dir → ℝ} (hu : IsUnit (q0 k)) :
    q0 k * g1 Am q0 q1 k + q1 k * g0 q0 k + M1 Am q0 (g0 q0) k = 0 := by
  rw [g1, mul_neg, ← mul_assoc, g0, Ring.mul_inverse_cancel _ hu, one_mul]
  abel

lemma star_two {Am : Matrix ι ι ℂ} {q0 q1 q2 : (Dir → ℝ) → Matrix ι ι ℂ} {k : Dir → ℝ} (hu : IsUnit (q0 k)) :
    q0 k * g2 Am q0 q1 q2 k + q1 k * g1 Am q0 q1 k + q2 k * g0 q0 k + M1 Am q1 (g0 q0) k +
      M1 Am q0 (g1 Am q0 q1) k + M2 Am q0 (g0 q0) k = 0 := by
  rw [g2, mul_neg, ← mul_assoc, g0, Ring.mul_inverse_cancel _ hu, one_mul]
  abel

end Star

end YMFlow.M3.Proofs.Kernels
