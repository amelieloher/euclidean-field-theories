module

public import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
public import Phi44Eps.Proofs.Foundations.HeatBath.Flip
import Phi44Eps.Proofs.S5.Signs.SignSum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Weak bonds

Paper `paper/phi44eps.tex`, lines 9441–9449. Let `n` be the number of sites and `M = ∑ₓ resample x`, so that the generator is `M - n`. If `b ∑_y J(x,y) ≤ ½` for all `x`, then
`∑ₓ δ(M f)(x) ≤ (n - ½) ∑ₓ δf(x)`. So an eigenfunction of `M` with an eigenvalue above `n - ½` is constant, and the spectral theorem for the symmetric matrix `M` gives
`var(F) ≤ 2 𝓗(F)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Phi44Eps.Proofs.HeatBath

open Signs

/-- A symmetric matrix is at most `c` at a vector that is orthogonal to all eigenvectors with eigenvalues above `c`. -/
private theorem quadratic_le {S : Type*} [Fintype S] [DecidableEq S] {A : Matrix S S ℝ} (hA : A.IsHermitian) (v : S → ℝ) (c : ℝ)
    (hv : ∀ (l : ℝ) (e : S → ℝ), A *ᵥ e = l • e → c < l → e ⬝ᵥ v = 0) : v ⬝ᵥ (A *ᵥ v) ≤ c * (v ⬝ᵥ v) := by
  let B := hA.eigenvectorBasis
  let a : S → ℝ := fun i => (B i).ofLp ⬝ᵥ v
  have hs (w : S → ℝ) : v ⬝ᵥ w = ∑ i, a i * ((B i).ofLp ⬝ᵥ w) := by
    have h1 := B.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 w)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    rw [dotProduct_comm v w, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_comm w]
  have hT : Aᵀ = A := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  have he (i : S) : (B i).ofLp ⬝ᵥ (A *ᵥ v) = hA.eigenvalues i * a i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, hA.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
  rw [hs, hs v, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [he]
  rcases le_or_gt (hA.eigenvalues i) c with hc | hc
  · nlinarith [mul_le_mul_of_nonneg_right hc (mul_self_nonneg (a i))]
  · have h0 : a i = 0 := hv _ _ (hA.mulVec_eigenvectorBasis i) hc
    simp [h0]

variable {X : Type*} [Fintype X] [DecidableEq X] {b : ℝ} {J : Matrix X X ℝ}

/-- A function that no flip changes is constant. -/
private theorem eq_of_flipChange_eq_zero {f : (X → Bool) → ℝ} (hf : ∀ x, flipChange f x = 0) (σ τ : X → Bool) : f σ = f τ := by
  have h1 (x : X) (ρ : X → Bool) (s : Bool) : f (Function.update ρ x s) = f ρ := by
    have h2 : f (Function.update ρ x true) = f (Function.update ρ x false) := sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_flip_le f x ρ).trans (hf x).le))
    have h3 : f (Function.update ρ x (ρ x)) = f ρ := by rw [Function.update_eq_self]
    cases s <;> cases hx : ρ x <;> rw [hx] at h3 <;> first | exact h3 | exact h2.symm.trans h3 | exact h2.trans h3
  have h4 (s : Finset X) : f (s.piecewise σ τ) = f τ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s _ ih => rw [Finset.piecewise_insert, h1, ih]
  simpa using h4 Finset.univ

/-- An eigenfunction with an eigenvalue above `n - ½` is constant (line 9446). -/
private theorem flipChange_eigen_eq_zero (h : X → ℝ) (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (hw : ∀ x, b * ∑ y, bondMatrix J x y ≤ 1 / 2) {l : ℝ}
    (hl : (Fintype.card X : ℝ) - 1 / 2 < l) {f : (X → Bool) → ℝ} (hf : jumpMatrix b J h *ᵥ f = l • f) (z : X) : flipChange f z = 0 := by
  have hcard : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨z⟩
  have hl0 : 0 < l := by linarith
  have h1 (x : X) : l * flipChange f x ≤ b * (bondMatrix J *ᵥ flipChange f) x + ((Fintype.card X : ℝ) - 1) * flipChange f x := by
    have h2 := flipChange_jumpMatrix_le h hb hJ f x
    rw [hf, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    refine le_trans ?_ h2
    rw [← le_div_iff₀' hl0]
    refine flipChange_le fun σ => ?_
    rw [le_div_iff₀' hl0]
    refine le_trans (le_of_eq ?_) (abs_flip_le (l • f) x σ)
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hl0]
  have h3 : ∑ x, b * (bondMatrix J *ᵥ flipChange f) x ≤ 1 / 2 * ∑ x, flipChange f x := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    have h4 := mul_le_mul_of_nonneg_right (hw y) (flipChange_nonneg f y)
    refine le_trans (le_of_eq ?_) h4
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [bondMatrix_symm hJ.1 x y]; ring
  have h5 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum (f := flipChange f)] at h5
  have h6 : 0 ≤ ∑ x, flipChange f x := Finset.sum_nonneg fun x _ => flipChange_nonneg f x
  have h7 : ∑ x, flipChange f x = 0 := by nlinarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => flipChange_nonneg f x).1 h7 z (Finset.mem_univ z)

/-- Detailed balance. -/
private theorem gibbs_mul_jumpMatrix (hJ : J.IsSymm) (h : X → ℝ) (σ τ : X → Bool) : gibbs b J h σ * jumpMatrix b J h σ τ = gibbs b J h τ * jumpMatrix b J h τ σ := by
  have hs (σ τ : X → Bool) : jumpMatrix b J h σ τ = ∑ x, resample b J h x (Pi.single τ 1) σ := by
    rw [← jumpMatrix_mulVec]
    simp [Matrix.mulVec_single]
  have h1 (x : X) := sum_gibbs_resample_symm (b := b) h hJ x (Pi.single τ 1) (Pi.single σ 1)
  simp only [Pi.single_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [hs, hs, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => h1 x

/-- The spectral gap for a function with mean zero. -/
private theorem sum_gibbs_jump_le (h : X → ℝ) (hb : 0 ≤ b) (hJ : IsFerromagnetic J) (hw : ∀ x, b * ∑ y, bondMatrix J x y ≤ 1 / 2) (k : (X → Bool) → ℝ)
    (hk : ∑ σ, gibbs b J h σ * k σ = 0) :
    ∑ σ, gibbs b J h σ * (k σ * (jumpMatrix b J h *ᵥ k) σ) ≤ ((Fintype.card X : ℝ) - 1 / 2) * ∑ σ, gibbs b J h σ * k σ ^ 2 := by
  let r : (X → Bool) → ℝ := fun σ => √(gibbs b J h σ)
  have hr (σ : X → Bool) : 0 < r σ := Real.sqrt_pos.2 (gibbs_pos b J h σ)
  have hrr (σ : X → Bool) : r σ * r σ = gibbs b J h σ := Real.mul_self_sqrt (gibbs_pos b J h σ).le
  let A : Matrix (X → Bool) (X → Bool) ℝ := Matrix.of fun σ τ => r σ * jumpMatrix b J h σ τ / r τ
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun σ τ => ?_
    have h1 := gibbs_mul_jumpMatrix (b := b) hJ.1 h σ τ
    rw [← hrr, ← hrr] at h1
    simp only [A, Matrix.of_apply, star_trivial]
    rw [div_eq_div_iff (hr σ).ne' (hr τ).ne']
    linear_combination -h1
  have hAv (f : (X → Bool) → ℝ) (σ : X → Bool) : (A *ᵥ f) σ = r σ * (jumpMatrix b J h *ᵥ fun τ => f τ / r τ) σ := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  have hq := quadratic_le hA (fun σ => r σ * k σ) ((Fintype.card X : ℝ) - 1 / 2) fun l e he hl => ?_
  · have h2 : (fun τ => r τ * k τ / r τ) = k := funext fun τ => mul_div_cancel_left₀ _ (hr τ).ne'
    simp only [dotProduct, hAv, h2] at hq
    refine le_trans (le_of_eq ?_) (hq.trans (le_of_eq ?_))
    · exact Finset.sum_congr rfl fun σ _ => by rw [← hrr]; ring
    · congr 1
      exact Finset.sum_congr rfl fun σ _ => by rw [← hrr]; ring
  · have hf : (jumpMatrix b J h *ᵥ fun τ => e τ / r τ) = l • fun τ => e τ / r τ := by
      funext σ
      have h3 := congrFun he σ
      rw [hAv, Pi.smul_apply, smul_eq_mul] at h3
      rw [Pi.smul_apply, smul_eq_mul, ← mul_div_assoc, eq_div_iff (hr σ).ne', mul_comm, h3]
    have hc := eq_of_flipChange_eq_zero (flipChange_eigen_eq_zero h hb hJ hw hl hf)
    have h4 (σ : X → Bool) : e σ * (r σ * k σ) = (e (fun _ => true) / r fun _ => true) * (gibbs b J h σ * k σ) := by
      rw [← hc σ, ← hrr]
      field_simp [(hr σ).ne']
    simp only [dotProduct, h4]
    rw [← Finset.mul_sum, hk, mul_zero]

end Phi44Eps.Proofs.HeatBath

namespace Phi44Eps.Proofs

open HeatBath

/-- Weak bonds (lines 9445–9449): `var(F) ≤ 2 𝓗(F)`. -/
theorem isingWeakBonds : Phi44Eps.IsingWeakBonds.Stmt := by
  intro X _ _ b J h hb hJ hw F hF
  have := Signs.isProbabilityMeasure_ferroLaw_top b J h
  set f : (X → Bool) → ℝ := fun σ => F (spinField b σ) with hf
  set m := ∑ σ, gibbs b J h σ * f σ with hm
  let k : (X → Bool) → ℝ := fun σ => f σ - m
  have hV : Var[F; ferroLaw ⊤ b J h] = ∑ σ, gibbs b J h σ * k σ ^ 2 := by
    rw [variance_eq_integral hF.aemeasurable, integral_law, integral_law]
  have hk : ∑ σ, gibbs b J h σ * k σ = 0 := by
    simp only [k, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, sum_gibbs, one_mul, ← hm, sub_self]
  have hR (x : X) (σ : X → Bool) : f σ - resample b J h x f σ = k σ - resample b J h x k σ := by
    simp only [resample, k]
    ring
  have hE (x : X) : ∑ σ, gibbs b J h σ * (f σ - resample b J h x f σ) ^ 2 = ∑ σ, gibbs b J h σ * k σ ^ 2 - ∑ σ, gibbs b J h σ * (k σ * resample b J h x k σ) := by
    have h1 := sum_gibbs_resample_mul (b := b) h hJ.1 x k k
    have h2 (σ : X → Bool) : gibbs b J h σ * (f σ - resample b J h x f σ) ^ 2 = gibbs b J h σ * k σ ^ 2 - gibbs b J h σ * (k σ * resample b J h x k σ) +
        (gibbs b J h σ * (resample b J h x k σ * resample b J h x k σ) - gibbs b J h σ * (resample b J h x k σ * k σ)) := by
      rw [hR]
      ring
    simp only [h2]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, sub_self, add_zero]
  have hG := sum_gibbs_jump_le h hb.le hJ hw k hk
  have hS : ∑ σ, gibbs b J h σ * (k σ * (jumpMatrix b J h *ᵥ k) σ) = ∑ x, ∑ σ, gibbs b J h σ * (k σ * resample b J h x k σ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ => by rw [jumpMatrix_mulVec, Finset.mul_sum, Finset.mul_sum]
  rw [heatBathForm_eq hb hJ.1 h hF, hV, Finset.sum_congr rfl fun x _ => hE x, Finset.sum_sub_distrib, ← hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

end Phi44Eps.Proofs
