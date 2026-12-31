module

public import YMFlow.M3.Proofs.Kernels.Star
public import YMFlow.M3.Proofs.Kernels.QData

/-!
# l.kernels, helper: quasi-periodicity of the symbols

`q̂_n(k + 2πe_b) = S_b q̂_n(k) S_b` with the diagonal sign matrix `S_b`, `(S_b)_{pp} = -1` iff the direction of `p` is
`b` (the displacements of a pair of types `τ, τ'` lie in `ℤ⁴ + ½e_τ - ½e_τ'`). The relation passes to inverses,
products, derivatives and the star product, so to `ĝ₀, ĝ₁, ĝ₂`.
-/

@[expose] public section

noncomputable section

open Set Complex Real

namespace YMFlow.M3.Proofs.Kernels

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The diagonal matrix of a sign function. -/
def Sd (s : ι → ℂ) : Matrix ι ι ℂ := Matrix.diagonal s

/-- Quasi-periodicity under the shift `v` with the signs `s`. -/
def QPer (v : Dir → ℝ) (s : ι → ℂ) (σ : (Dir → ℝ) → Matrix ι ι ℂ) : Prop :=
  ∀ k, σ (k + v) = Sd s * σ k * Sd s

variable {s : ι → ℂ} {v : Dir → ℝ}

lemma Sd_mul_Sd (hs : ∀ i, s i * s i = 1) : Sd s * Sd s = 1 := by
  rw [Sd, Matrix.diagonal_mul_diagonal]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, hs]

lemma QPer.pdM (hs : ∀ i, s i * s i = 1) {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : QPer v s σ) (b : Dir) :
    QPer v s (pdM b σ) := by
  intro k
  have e : (fun k => σ (k + v)) = fun k => Sd s * σ k * Sd s := funext fun k => h k
  have h1 : fderiv ℝ σ (k + v) = fderiv ℝ (fun k => σ (k + v)) k := (fderiv_comp_add_right v).symm
  simp only [Kernels.pdM]
  rw [h1, e]
  by_cases hd : DifferentiableAt ℝ σ k
  · have h2 := (hd.hasFDerivAt.const_mul (Sd s)).mul_const' (Sd s)
    refine (congrArg (fun L => L (Pi.single b 1)) h2.fderiv).trans ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    rfl
  · have hd' : ¬ DifferentiableAt ℝ (fun k => Sd s * σ k * Sd s) k := by
      intro hc
      apply hd
      have h3 := (hc.const_mul (Sd s)).mul_const (Sd s)
      refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun k' => ?_)
      simp only [← mul_assoc]
      rw [Sd_mul_Sd hs, one_mul, mul_assoc, Sd_mul_Sd hs, mul_one]
    have z1 := fderiv_zero_of_not_differentiableAt hd
    have z2 := fderiv_zero_of_not_differentiableAt hd'
    refine (congrArg (fun L => L (Pi.single b 1)) z2).trans ?_
    rw [z1]
    simp

lemma QPer.mul (hs : ∀ i, s i * s i = 1) {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) (hτ : QPer v s τ) :
    QPer v s fun k => σ k * τ k := fun k => by
  beta_reduce; rw [hσ k, hτ k]
  simp only [← mul_assoc]
  rw [mul_assoc (Sd s * σ k), Sd_mul_Sd hs, mul_one]

lemma QPer.add {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) (hτ : QPer v s τ) :
    QPer v s fun k => σ k + τ k := fun k => by
  beta_reduce; rw [hσ k, hτ k, Matrix.mul_add, Matrix.add_mul]

lemma QPer.sub {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) (hτ : QPer v s τ) :
    QPer v s fun k => σ k - τ k := fun k => by
  beta_reduce; rw [hσ k, hτ k, Matrix.mul_sub, Matrix.sub_mul]

lemma QPer.neg {σ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) : QPer v s fun k => -σ k := fun k => by
  beta_reduce; rw [hσ k]; simp

lemma QPer.const_mul {σ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ)
    {Am : Matrix ι ι ℂ} (hA : Am * Sd s = Sd s * Am) : QPer v s fun k => Am * σ k := fun k => by
  beta_reduce; rw [hσ k]
  simp only [← mul_assoc, hA]

lemma QPer.smulR {σ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) (c : ℝ) : QPer v s fun k => c • σ k :=
  fun k => by beta_reduce; rw [hσ k]; simp

lemma QPer.inverse (hs : ∀ i, s i * s i = 1) {σ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) :
    QPer v s fun k => Ring.inverse (σ k) := fun k => by
  have hS : (Sd s)⁻¹ = Sd s := Matrix.inv_eq_left_inv (Sd_mul_Sd hs)
  simp only [← Matrix.nonsing_inv_eq_ringInverse]
  rw [hσ k, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hS, mul_assoc]

lemma QPer.M1 (hs : ∀ i, s i * s i = 1) {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) (hτ : QPer v s τ)
    {Am : Matrix ι ι ℂ} (hA : Am * Sd s = Sd s * Am) : QPer v s (M1 Am σ τ) := by
  have hA' : ((-(1 / 2 : ℂ)) • Am) * Sd s = Sd s * ((-(1 / 2 : ℂ)) • Am) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  exact (((hσ.pdM hs 0).mul hs (hτ.pdM hs 1)).sub ((hσ.pdM hs 1).mul hs (hτ.pdM hs 0))).const_mul hA'

lemma QPer.M2 (hs : ∀ i, s i * s i = 1) {σ τ : (Dir → ℝ) → Matrix ι ι ℂ} (hσ : QPer v s σ) (hτ : QPer v s τ)
    {Am : Matrix ι ι ℂ} (hA : Am * Sd s = Sd s * Am) : QPer v s (M2 Am σ τ) := by
  have hA' : ((1 / 8 : ℂ) • (Am * Am)) * Sd s = Sd s * ((1 / 8 : ℂ) • (Am * Am)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_assoc, hA, ← mul_assoc, hA, mul_assoc]
  have h1 := ((hσ.pdM hs 0).pdM hs 0).mul hs ((hτ.pdM hs 1).pdM hs 1)
  have h2 := ((hσ.pdM hs 1).pdM hs 1).mul hs ((hτ.pdM hs 0).pdM hs 0)
  have h3 := (((hσ.pdM hs 1).pdM hs 0).mul hs ((hτ.pdM hs 1).pdM hs 0)).smulR 2
  exact ((h1.add h2).sub h3).const_mul hA'

lemma QPer.g0 (hs : ∀ i, s i * s i = 1) {q0 : (Dir → ℝ) → Matrix ι ι ℂ} (h0 : QPer v s q0) :
    QPer v s (g0 q0) := h0.inverse hs

lemma QPer.g1 (hs : ∀ i, s i * s i = 1) {q0 q1 : (Dir → ℝ) → Matrix ι ι ℂ} (h0 : QPer v s q0)
    (h1 : QPer v s q1) {Am : Matrix ι ι ℂ} (hA : Am * Sd s = Sd s * Am) : QPer v s (g1 Am q0 q1) := by
  have hg := h0.g0 hs
  exact (hg.mul hs ((h1.mul hs hg).add (h0.M1 hs hg hA))).neg

lemma QPer.g2 (hs : ∀ i, s i * s i = 1) {q0 q1 q2 : (Dir → ℝ) → Matrix ι ι ℂ} (h0 : QPer v s q0)
    (h1 : QPer v s q1) (h2 : QPer v s q2) {Am : Matrix ι ι ℂ} (hA : Am * Sd s = Sd s * Am) :
    QPer v s (g2 Am q0 q1 q2) := by
  have hg := h0.g0 hs
  have hg1 := h0.g1 hs h1 hA
  exact (hg.mul hs (((((h2.mul hs hg).add (h1.mul hs hg1)).add (h1.M1 hs hg hA)).add (h0.M1 hs hg1 hA)).add
    (h0.M2 hs hg hA))).neg

lemma QPer.entry {σ : (Dir → ℝ) → Matrix ι ι ℂ} (h : QPer v s σ) (k : Dir → ℝ) (i j : ι) :
    σ (k + v) i j = s i * s j * σ k i j := by
  rw [h k, Sd, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

end Gen

section Q

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

lemma gS_add {ι : Type*} (c : ι → ℂ) (d : ι → Dir → ℝ) (k v : Dir → ℝ) (ζ : ℂ)
    (h : ∀ i, c i ≠ 0 → Complex.exp (-(I * (Lib.Torus.Ld (d i) v : ℂ))) = ζ) :
    Lib.Torus.gS c d (k + v) = ζ * Lib.Torus.gS c d k := by
  unfold Lib.Torus.gS
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  by_cases hc : c i = 0
  · simp [Lib.Torus.ph, hc]
  rw [Lib.Torus.ph, Lib.Torus.ph, map_add, ofReal_add, mul_add, neg_add, Complex.exp_add, h i hc]
  ring

end Q

end YMFlow.M3.Proofs.Kernels
