module

public import YMFlow.M2.Proofs.FixedField.S1.Expand
public import YMFlow.M2.Proofs.FixedField.S1.Gauss

/-!
# l.fixedfield, Step 1: the Gaussian coefficient `Z₀(σ) = Z / √(det M(σ))`

`M(σ)` is the symmetrised Hessian of `F0` in the second variable at `(σ, 0)`; `tk F0 2 σ y = ½⟨y, M(σ)y⟩`,
so `Z₀(σ) = ∫ exp(-tk F0 2 σ) = Z/√(det M(σ))` when `tk F0 2 σ` is coercive, and `σ ↦ det M(σ)` is as smooth as
the second derivative of `F0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FixedField.S1

open MeasureTheory Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The direction `(0, e_i)`. -/
def evec (i : ι) : ℝ × EuclideanSpace ℝ ι := (0, EuclideanSpace.single i 1)

/-- The symmetrised Hessian in the second variable. -/
def hmat (F : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) : Matrix ι ι ℝ := fun i j =>
  (fderiv ℝ (fderiv ℝ F) (σ, 0) (evec i) (evec j) + fderiv ℝ (fderiv ℝ F) (σ, 0) (evec j) (evec i)) / 2

theorem pair_eq_sum (y : EuclideanSpace ℝ ι) : ((0 : ℝ), y) = ∑ i, y i • evec i := by
  have hy := (EuclideanSpace.basisFun ι ℝ).sum_repr y
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hy
  ext
  · simp [evec, Prod.fst_sum]
  · simp only [evec, Prod.snd_sum, Prod.smul_snd]
    rw [hy]

theorem tk_two_hmat (F : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) (y : EuclideanSpace ℝ ι) :
    tk F 2 σ y = 1 / 2 * (y.ofLp ⬝ᵥ hmat F σ *ᵥ y.ofLp) := by
  rw [tk, iteratedFDeriv_two_apply, pair_eq_sum]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  set D := fderiv ℝ (fderiv ℝ F) (σ, 0)
  have hs : ∑ x, ∑ i, y x * (y i * D (evec x) (evec i)) = ∑ x, ∑ i, y x * (y i * D (evec i) (evec x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hR : 1 / 2 * (y.ofLp ⬝ᵥ hmat F σ *ᵥ y.ofLp) = 1 / 4 * ∑ x, ∑ i, y x * (y i * D (evec x) (evec i)) +
      1 / 4 * ∑ x, ∑ i, y x * (y i * D (evec i) (evec x)) := by
    simp only [dotProduct, mulVec, hmat, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [Finset.mul_sum]
  rw [hR, hs, Nat.factorial_two]
  push_cast
  ring

omit [Fintype ι] in
theorem hmat_isHermitian (F : ℝ × EuclideanSpace ℝ ι → ℝ) (σ : ℝ) : (hmat F σ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, hmat]
  ring

theorem hmat_posDef {F : ℝ × EuclideanSpace ℝ ι → ℝ} {σ c : ℝ} (hc : 0 < c)
    (h : ∀ z, c * ‖z‖ ^ 2 ≤ tk F 2 σ z) : (hmat F σ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (hmat_isHermitian F σ) fun x hx => ?_
  have h1 := h (WithLp.toLp 2 x)
  rw [tk_two_hmat] at h1
  have h2 : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.2 (by simpa using hx)
  simp only [star_trivial]
  have : 0 < c * ‖WithLp.toLp 2 x‖ ^ 2 := by positivity
  linarith

theorem Zf_zero_eq (F0 F1 : ℝ × EuclideanSpace ℝ ι → ℝ) {σ c : ℝ} (hc : 0 < c)
    (h : ∀ z, c * ‖z‖ ^ 2 ≤ tk F0 2 σ z) :
    Zf F0 F1 0 σ = YMFlow.Lib.Gaussian.gZ (EuclideanSpace ℝ ι) / Real.sqrt (hmat F0 σ).det := by
  rw [← integral_gauss_quad (hmat_posDef hc h), Zf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [polyP_zero, mul_one, Yf, tk_two_hmat]
  ring_nf

theorem contDiffAt_hmat_det {F : ℝ × EuclideanSpace ℝ ι → ℝ} {n : ℕ} (hF : ContDiffAt ℝ (n + 2) F 0) :
    ContDiffAt ℝ n (fun σ => (hmat F σ).det) 0 := by
  have hD : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ F)) 0 := by
    have h1 := hF.fderiv_right_succ (n := n + 1)
    exact (by exact_mod_cast h1 : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) (fderiv ℝ F) 0).fderiv_right_succ
  have hD0 : ContDiffAt ℝ n (fderiv ℝ (fderiv ℝ F)) ((0 : ℝ), (0 : EuclideanSpace ℝ ι)) := hD
  have hp : ContDiffAt ℝ n (fun σ : ℝ => ((σ, 0) : ℝ × EuclideanSpace ℝ ι)) 0 :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hD' : ContDiffAt ℝ n (fun σ : ℝ => fderiv ℝ (fderiv ℝ F) (σ, 0)) 0 := by
    have := ContDiffAt.comp (g := fderiv ℝ (fderiv ℝ F)) (f := fun σ : ℝ => ((σ, 0) : ℝ × EuclideanSpace ℝ ι))
      (x := 0) hD0 hp
    exact this
  have he : ∀ i j, ContDiffAt ℝ n (fun σ => hmat F σ i j) 0 := fun i j => by
    simp only [hmat]
    refine ContDiffAt.div_const (ContDiffAt.add ?_ ?_) _
    · exact ((hD'.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
    · exact ((hD'.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  simp only [det_apply']
  exact ContDiffAt.sum fun p _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => he _ _)

end YMFlow.M2.Proofs.FixedField.S1
