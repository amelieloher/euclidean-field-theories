module

public import YMFlow.M1.Defs.Aliases
public import YMFlow.M1.Defs.Fourier
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.QuadraticDiscriminant
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus13

/-!
# The identity (e.kcheck) at one real momentum (helper of Analytic)

note:858: from `cK̂₀ ≤ K̂ ≤ CK̂₀` the symbol `K̂` vanishes on `h` and `K̂ + P_h` is invertible; with
`C = Π Ĝ Π` the transverse inverse of `K̂`, the matrix `X = Ĝ⁻¹ - Ĝ⁻¹hh*Ĝ⁻¹/(h*Ĝ⁻¹h)` satisfies
`X = XΠ = X C K̂ = Π K̂ = K̂`, and conjugation by `diag(e^{-ik_i/2})` gives (e.kcheck).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Analytic

open YMFlow Matrix
open scoped ComplexOrder MatrixOrder ComplexConjugate

theorem star_vecMul_herm {M : Matrix Dir Dir ℂ} (hM : M.IsHermitian) {h : Dir → ℂ}
    (hMh : M *ᵥ h = 0) : star h ᵥ* M = 0 := by
  have : star h ᵥ* M = star (M *ᵥ h) := by
    rw [star_mulVec, hM.eq]
  rw [this, hMh, star_zero]

theorem smul_symbolK0_herm {k : Dir → ℝ} (hv : hvec k ≠ 0) (c : ℝ) :
    ((c : ℂ) • symbolK0 k).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (Lib.Torus.symbolK0_herm hv).eq, Complex.star_def, Complex.conj_ofReal]

/-- The consequences of `cK̂₀ ≤ K̂ ≤ CK̂₀` (Statement 4.10) used for (e.kcheck). -/
theorem kh_facts {Kh : Matrix Dir Dir ℂ} {k : Dir → ℝ} (hv : hvec k ≠ 0) {c C : ℝ} (hc : 0 < c)
    (h1 : (c : ℂ) • symbolK0 k ≤ Kh) (h2 : Kh ≤ (C : ℂ) • symbolK0 k) :
    Kh.IsHermitian ∧ Kh *ᵥ hvec k = 0 ∧ star (hvec k) ᵥ* Kh = 0 ∧
      IsUnit (Kh + projOf (hvec k)).det := by
  have hd := Matrix.le_iff.1 h1
  have hKH : Kh.IsHermitian := by
    have e : Kh = (Kh - (c : ℂ) • symbolK0 k) + (c : ℂ) • symbolK0 k := by abel
    rw [e]
    exact hd.1.add (smul_symbolK0_herm hv c)
  have hs := Lib.Misc.hsq_pos_of_ne hv
  have hlo : ∀ x, c * (hsq k * Lib.Torus.nsq (piK k *ᵥ x)) ≤ Lib.Torus.qf Kh x := fun x => by
    have := Lib.Torus.qf_le_of_le h1 x
    rwa [Lib.Torus.qf_smul, Lib.Torus.qf_K0 hv] at this
  have hpsd : Kh.PosSemidef := Lib.Torus.psd_of_qf hKH fun x =>
    le_trans (by have := Lib.Torus.nsq_nonneg (piK k *ᵥ x); positivity) (hlo x)
  have hKh : Kh *ᵥ hvec k = 0 := by
    have hup := Lib.Torus.qf_le_of_le h2 (hvec k)
    rw [Lib.Torus.qf_smul, Lib.Torus.qf_K0 hv, piK, Lib.Torus.piOf_mulVec_self] at hup
    have hn0 : Lib.Torus.nsq (0 : Dir → ℂ) = 0 := by simp [Lib.Torus.nsq]
    rw [hn0, mul_zero, mul_zero] at hup
    have hq0 : Lib.Torus.qf Kh (hvec k) = 0 := le_antisymm hup (le_trans (by
      have := Lib.Torus.nsq_nonneg (piK k *ᵥ hvec k); positivity) (hlo _))
    refine (hpsd.dotProduct_mulVec_zero_iff (hvec k)).1 ?_
    refine Complex.ext hq0 ?_
    exact hKH.im_star_dotProduct_mulVec_self _
  refine ⟨hKH, hKh, star_vecMul_herm hKH hKh, ?_⟩
  -- `K̂ + P_h` is injective
  have hinj : ∀ x, (Kh + projOf (hvec k)) *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hq : Lib.Torus.qf (Kh + projOf (hvec k)) x = 0 := by simp [Lib.Torus.qf, hx]
    rw [Lib.Torus.qf_add] at hq
    have hP : Lib.Torus.qf (projOf (hvec k)) x = Lib.Torus.nsq x - Lib.Torus.nsq (piOf (hvec k) *ᵥ x) := by
      have : projOf (hvec k) = 1 - piOf (hvec k) := by rw [piOf]; abel
      rw [this, Lib.Torus.qf_sub, Lib.Torus.qf_one, Lib.Torus.qf_piOf]
    rw [hP] at hq
    have hle := Lib.Torus.nsq_piOf_le (hvec k) x
    have hl := hlo x
    have hn := Lib.Torus.nsq_nonneg (piK k *ᵥ x)
    have hpi : Lib.Torus.nsq (piK k *ᵥ x) = 0 := by
      unfold piK at hn hl ⊢
      have : 0 ≤ c * (hsq k * Lib.Torus.nsq (piOf (hvec k) *ᵥ x)) := by positivity
      have h3 : c * (hsq k * Lib.Torus.nsq (piOf (hvec k) *ᵥ x)) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · exact h
    unfold piK at hpi hl
    rw [hpi, mul_zero, mul_zero] at hl
    have hx0 : Lib.Torus.nsq x = 0 := by linarith [Lib.Torus.nsq_nonneg x]
    have : star x ⬝ᵥ x = 0 := by rw [Lib.Torus.dot_self_real', hx0, Complex.ofReal_zero]
    exact dotProduct_star_self_eq_zero.1 this
  have hdet : (Kh + projOf (hvec k)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv0 (hinj v hv)
  exact isUnit_iff_ne_zero.2 hdet

/-- The matrix `X = G⁻¹ - G⁻¹ h h* G⁻¹/(h* G⁻¹ h)`. -/
def Xmat (G : Matrix Dir Dir ℂ) (h : Dir → ℂ) : Matrix Dir Dir ℂ :=
  G⁻¹ - (star h ⬝ᵥ (G⁻¹ *ᵥ h))⁻¹ • vecMulVec (G⁻¹ *ᵥ h) (star h ᵥ* G⁻¹)

theorem Xmat_eq {Kh G : Matrix Dir Dir ℂ} {h : Dir → ℂ} (hh : h ≠ 0) (hKH : Kh.IsHermitian)
    (hKh : Kh *ᵥ h = 0) (hu : IsUnit (Kh + projOf h).det)
    (hT : transInvMat Kh h = piOf h * G * piOf h) (hG : G.PosDef) : Xmat G h = Kh := by
  have hGu : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  have hs : star h ⬝ᵥ (G⁻¹ *ᵥ h) ≠ 0 := by
    have := hG.inv.dotProduct_mulVec_pos hh
    exact this.ne'
  have hXh : Xmat G h *ᵥ h = 0 := by
    unfold Xmat
    rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec, op_smul_eq_smul,
      smul_smul, inv_mul_cancel₀ hs, one_smul, sub_self]
  have hXP : Xmat G h * piOf h = Xmat G h := Lib.Misc.Y_mul_pi hXh
  have hhP : star h ᵥ* piOf h = 0 := star_vecMul_herm (Lib.Misc.piOf_herm h) (Lib.Torus.piOf_mulVec_self h)
  have hXG : Xmat G h * G * piOf h = piOf h := by
    unfold Xmat
    rw [Matrix.sub_mul, Matrix.smul_mul, vecMulVec_mul, vecMul_vecMul, nonsing_inv_mul _ hGu,
      vecMul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, vecMulVec_mul, hhP]
    simp
  have hCK : piOf h * G * piOf h * Kh = piOf h := by
    rw [← hT]
    exact transInvMat_mul hh hKh (star_vecMul_herm hKH hKh) hu
  calc Xmat G h = Xmat G h * piOf h := hXP.symm
    _ = Xmat G h * (piOf h * G * piOf h * Kh) := by rw [hCK]
    _ = (Xmat G h * piOf h) * G * piOf h * Kh := by simp only [Matrix.mul_assoc]
    _ = piOf h * Kh := by rw [hXP, hXG]
    _ = Kh := Lib.Misc.pi_mul_Y hKH hKh

/-- The scalar identity behind the conjugation: `e^{-i(x-y)/2} h_x h̄_y = ȟ_x ȟ_y`. -/
theorem phase_hvec (x y : ℝ) :
    Complex.exp (-(Complex.I * ((x : ℂ) - y) / 2)) *
        ((Complex.exp (Complex.I * x) - 1) * star (Complex.exp (Complex.I * y) - 1)) =
      (2 * Complex.sin ((x : ℂ) / 2)) * (2 * Complex.sin ((y : ℂ) / 2)) := by
  have hs : ∀ t : ℂ, 2 * Complex.sin t = (Complex.exp (-t * Complex.I) - Complex.exp (t * Complex.I)) *
      Complex.I := fun t => by rw [Complex.sin]; ring
  have hst : star (Complex.exp (Complex.I * y) - 1) = Complex.exp (-(Complex.I * y)) - 1 := by
    rw [star_sub, star_one, Complex.star_def, ← Complex.exp_conj]
    simp
  have hprod : ∀ u v : ℂ, 2 * Complex.sin u * (2 * Complex.sin v) =
      -((Complex.exp (-u * Complex.I) - Complex.exp (u * Complex.I)) *
        (Complex.exp (-v * Complex.I) - Complex.exp (v * Complex.I))) := fun u v => by
    rw [hs, hs]; ring_nf; rw [Complex.I_sq]; ring
  rw [hst, hprod]
  set a := Complex.exp (Complex.I * x / 2)
  set b := Complex.exp (Complex.I * y / 2)
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have e1 : Complex.exp (-(Complex.I * ((x : ℂ) - y) / 2)) = a⁻¹ * b := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (Complex.I * x) = a ^ 2 := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Complex.exp (-(Complex.I * y)) = (b ^ 2)⁻¹ := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; push_cast; ring
  have e4 : Complex.exp (-((x : ℂ) / 2) * Complex.I) = a⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have e5 : Complex.exp ((x : ℂ) / 2 * Complex.I) = a := by congr 1; ring
  have e6 : Complex.exp (-((y : ℂ) / 2) * Complex.I) = b⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have e7 : Complex.exp ((y : ℂ) / 2 * Complex.I) = b := by congr 1; ring
  rw [e1, e2, e3, e4, e5, e6, e7]
  field_simp
  ring

theorem inv_diag_eq {g : Dir → ℂ} (hg : ∀ i, g i ≠ 0) :
    (diagonal g)⁻¹ = diagonal fun i => (g i)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  exact inv_mul_cancel₀ (hg i)

/-- Conjugation of `X` by `diag(e^{-ik_i/2})` (note:858). -/
theorem checkMat_Xmat (κ : Dir → ℝ) {g : Dir → ℂ} (hg : ∀ i, g i ≠ 0) :
    checkMat (Xmat (diagonal g) (hvec κ)) (realK κ) = kcheckRHS (diagonal g) (hcheck (realK κ)) := by
  have hph := fun i i' => phase_hvec (κ i) (κ i')
  have hhv : ∀ i, hvec κ i = Complex.exp (Complex.I * (κ i : ℂ)) - 1 := fun i => rfl
  have hhc : ∀ i, hcheck (realK κ) i = 2 * Complex.sin ((κ i : ℂ) / 2) := fun i => rfl
  have hp1 : ∀ i, Complex.exp (-(Complex.I * ((κ i : ℂ) - κ i) / 2)) = 1 := fun i => by simp
  have hsq : ∀ j, star (hvec κ j) * hvec κ j = hcheck (realK κ) j * hcheck (realK κ) j := fun j => by
    have := hph j j
    rw [hp1, one_mul, ← hhv, ← hhc] at this
    rw [mul_comm]; exact this
  have hs : star (hvec κ) ⬝ᵥ ((diagonal fun i => (g i)⁻¹) *ᵥ hvec κ) =
      hcheck (realK κ) ⬝ᵥ ((diagonal fun i => (g i)⁻¹) *ᵥ hcheck (realK κ)) := by
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, hsq j, mul_left_comm]
  unfold Xmat kcheckRHS checkMat
  rw [inv_diag_eq hg, hs]
  ext i i'
  simp only [of_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, mulVec_diagonal,
    vecMul_diagonal, diagonal_apply, smul_eq_mul, Pi.star_apply, realK]
  set s := hcheck (realK κ) ⬝ᵥ ((diagonal fun i => (g i)⁻¹) *ᵥ hcheck (realK κ))
  have key := hph i i'
  rw [← hhv, ← hhv, ← hhc, ← hhc] at key
  by_cases hii : i = i'
  · subst hii
    simp only [if_true] at *
    linear_combination (g i)⁻¹ * hp1 i - s⁻¹ * (g i)⁻¹ * (g i)⁻¹ * key
  · simp only [if_neg hii] at *
    linear_combination (-(s⁻¹ * (g i)⁻¹ * (g i')⁻¹)) * key

end YMFlow.M1.Analytic
