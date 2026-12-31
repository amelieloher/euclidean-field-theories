module

public import YMFlow.M2.Proofs.LaplaceAsymp.YjBound
public import YMFlow.M2.Proofs.LaplaceAsymp.GaussT
public import YMFlow.Paper.Defs.S9
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import YMFlow.Lib.Gaussian.Gaussian03

/-!
# Gaussian integrability of the polynomials `Π Y_{j_i}(JB + Z, B)`, and `Γ^Λ ⪰ 0`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder

variable {N : ℕ} {ε : ℝ} {c : ℝ} {Cj : ℕ → ℝ}

theorem integrable_poly_mvGaussian {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (hF : Continuous F) (C : ℝ) (k : ℕ)
    (hb : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ k) : Integrable F (multivariateGaussian 0 S) := by
  have hmom : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ k) (multivariateGaussian 0 S) :=
    (IsGaussian.memLp_id (multivariateGaussian 0 S) k (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  refine Integrable.mono' ((((integrable_const (1 : ℝ)).add hmom).const_mul (2 ^ k)).const_mul C)
    hF.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (hb x).trans ?_
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg (F x)).trans (hb x)) (by positivity)
  exact mul_le_mul_of_nonneg_left (Lib.Gaussian.one_add_pow_le _ (norm_nonneg x) k) hC

theorem abs_prod_poly_le {X : Type} [SeminormedAddCommGroup X] {v : ℕ} (g : Fin v → X → ℝ) {C : ℝ}
    (k : Fin v → ℕ) (hg : ∀ i x, |g i x| ≤ C * (1 + ‖x‖) ^ k i) (x : X) :
    |∏ i, g i x| ≤ C ^ v * (1 + ‖x‖) ^ (∑ i, k i) := by
  rw [abs_prod]
  calc ∏ i, |g i x| ≤ ∏ i, (C * (1 + ‖x‖) ^ k i) :=
        prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hg i x
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]

theorem norm_fieldOfCoord_le {L : ℕ+} (x : EuclideanSpace ℝ (Link (Torus L) × LieIdx N)) :
    ‖(fieldOfCoord x : Field (Torus L) (Lie N))‖ ≤ Fintype.card (LieIdx N) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun e => ?_
  unfold fieldOfCoord
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖x (e, a) • lieBasis N a‖ ≤ ∑ _a : LieIdx N, ‖x‖ := sum_le_sum fun a _ => by
        rw [norm_smul, (lieBasis N).orthonormal.1 a, mul_one]
        exact PiLp.norm_apply_le x (e, a)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **`Γ^Λ` is positive semidefinite.** -/
theorem covPSD_of_posDef {b : ℕ} {L : ℕ+} (M : Matrix (FreeT b L) (FreeT b L) ℝ) (hM : M.PosDef)
    (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (hΓ : ∀ e e', Γ e e' = if h : ¬ inTreeT b e ∧ ¬ inTreeT b e' then M⁻¹ ⟨e, h.1⟩ ⟨e', h.2⟩ else 0) :
    CovPSDT N Γ := by
  set C := CFC.sqrt M⁻¹ with hCdef
  have hMi : 0 ≤ M⁻¹ := Matrix.nonneg_iff_posSemidef.2 hM.inv.posSemidef
  have hCC : C * C = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hMi
  have hCt : Cᵀ = C := by
    have h1 : star C = C := (CFC.sqrt_nonneg M⁻¹).isSelfAdjoint
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  have hS : covMatT (N := N) Γ = (Pm (N := N) (b := b) (L := L) * kron (N := N) C) *
      (Pm (N := N) (b := b) (L := L) * kron (N := N) C)ᵀ :=
    covMatT_eq C Γ fun e e' => by rw [hΓ, hCt, hCC]
  unfold CovPSDT
  rw [hS, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

end YMFlow.M2.Proofs.LaplaceAsymp
