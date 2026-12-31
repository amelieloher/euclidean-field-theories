module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Ring
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import YMFlow.Lib.Gaussian.Gaussian03
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# x.laplaceasymp, helper: M1 `gaussExpT` as a Lebesgue integral over the free links

For `M` positive definite on the free links and `Γ = M⁻¹` (extended by zero to the tree),
`E[h(Z)] = κ₀ ∫ e^{-½ Σ_{e,e'} M_{ee'} ⟨X_e, X_e'⟩} h(X) dx` with `X = emb x` the Lie field with the
coordinates `x` (in `lieBasis`) on the free links and `0` on the tree. Here `N(0, covMatT Γ)` is the image
of the standard Gaussian under `P (√Γ ⊗ 1)` (`mvGaussian_eq_map`), and `x = (√Γ ⊗ 1) y`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LaplaceAsymp

open MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

variable {N : ℕ} {b : ℕ} {L : ℕ+}

/-- The Lie field with coordinates `x` on the free links, zero on the tree. -/
def emb (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) : Field (Torus L) (Lie N) :=
  fun e => if h : inTreeT b e then 0 else ∑ a, x (⟨e, h⟩, a) • lieBasis N a

/-- `Σ_{e,e'} M_{ee'} ⟨A_e, A_e'⟩` over the free links. -/
def qForm (M : Matrix (FreeT b L) (FreeT b L) ℝ) (A : Field (Torus L) (Lie N)) : ℝ :=
  ∑ f, ∑ f', M f f' * ⟪A f.1, A f'.1⟫

/-- The embedding of the free coordinates into all coordinates. -/
def Pm : Matrix (Link (Torus L) × LieIdx N) (FreeT b L × LieIdx N) ℝ :=
  fun p k => if p.1 = k.1.1 ∧ p.2 = k.2 then 1 else 0

/-- `C ⊗ 1`. -/
def kron (C : Matrix (FreeT b L) (FreeT b L) ℝ) :
    Matrix (FreeT b L × LieIdx N) (FreeT b L × LieIdx N) ℝ :=
  fun k k' => if k.2 = k'.2 then C k.1 k'.1 else 0

theorem kron_mul (C D : Matrix (FreeT b L) (FreeT b L) ℝ) :
    kron (N := N) C * kron D = kron (C * D) := by
  ext k k'
  simp only [kron, mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k.2]
  · by_cases h : k.2 = k'.2
    · simp [h]
    · simp [h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem kron_one : kron (N := N) (1 : Matrix (FreeT b L) (FreeT b L) ℝ) = 1 := by
  ext k k'
  simp only [kron, one_apply, Prod.ext_iff]
  by_cases h1 : k.1 = k'.1 <;> by_cases h2 : k.2 = k'.2 <;> simp [h1, h2]

theorem matCLM_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq μ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (y : EuclideanSpace ℝ μ) :
    Lib.Gaussian.matCLM (A * B) y = Lib.Gaussian.matCLM A (Lib.Gaussian.matCLM B y) := by
  ext p
  simp only [Lib.Gaussian.matCLM_apply, mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matCLM_one {κ : Type} [Fintype κ] [DecidableEq κ] (y : EuclideanSpace ℝ κ) :
    Lib.Gaussian.matCLM (1 : Matrix κ κ ℝ) y = y := by
  ext p
  simp [Lib.Gaussian.matCLM_apply, one_apply]

theorem fieldOfCoord_Pm (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    fieldOfCoord (Lib.Gaussian.matCLM (Pm (b := b)) x) = emb x := by
  funext e
  simp only [fieldOfCoord, emb]
  have hc : ∀ a, Lib.Gaussian.matCLM (Pm (b := b)) x (e, a) =
      if h : inTreeT b e then 0 else x (⟨e, h⟩, a) := by
    intro a
    rw [Lib.Gaussian.matCLM_apply]
    split_ifs with h
    · refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (e = k.1.1 ∧ a = k.2) := fun h' => k.1.2 (h'.1 ▸ h)
      simp [Pm, this]
    · rw [Finset.sum_eq_single (⟨e, h⟩, a)]
      · simp [Pm]
      · intro k _ hk
        have : ¬ (e = k.1.1 ∧ a = k.2) := by
          rintro ⟨h1, h2⟩
          exact hk (Prod.ext (Subtype.ext h1.symm) h2.symm)
        simp [Pm, this]
      · simp
  simp only [hc]
  split_ifs with h
  · simp
  · rfl

theorem Pm_kron_apply (C : Matrix (FreeT b L) (FreeT b L) ℝ) (p : Link (Torus L) × LieIdx N)
    (k : FreeT b L × LieIdx N) :
    (Pm (N := N) (b := b) (L := L) * kron (N := N) C) p k = if h : inTreeT b p.1 then 0 else (if p.2 = k.2 then C ⟨p.1, h⟩ k.1 else 0) := by
  rw [mul_apply]
  by_cases h : inTreeT b p.1
  · rw [dif_pos h]
    refine Finset.sum_eq_zero fun k' _ => ?_
    have : ¬ (p.1 = k'.1.1 ∧ p.2 = k'.2) := fun h' => k'.1.2 (h'.1 ▸ h)
    simp [Pm, this]
  · rw [dif_neg h, Finset.sum_eq_single (⟨p.1, h⟩, p.2)]
    · simp [Pm, kron]
    · intro k' _ hk
      have : ¬ (p.1 = k'.1.1 ∧ p.2 = k'.2) := by
        rintro ⟨h1, h2⟩
        exact hk (Prod.ext (Subtype.ext h1.symm) h2.symm)
      simp [Pm, this]
    · simp

theorem covMatT_eq (C : Matrix (FreeT b L) (FreeT b L) ℝ) (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (hΓ : ∀ e e', Γ e e' = if h : ¬ inTreeT b e ∧ ¬ inTreeT b e' then (C * Cᵀ) ⟨e, h.1⟩ ⟨e', h.2⟩ else 0) :
    covMatT (N := N) Γ = (Pm (N := N) (b := b) (L := L) * kron (N := N) C) * (Pm (N := N) (b := b) (L := L) * kron (N := N) C)ᵀ := by
  ext p q
  rw [mul_apply]
  simp only [transpose_apply, Pm_kron_apply, covMatT, hΓ]
  by_cases hp : inTreeT b p.1
  · simp [hp]
  by_cases hq : inTreeT b q.1
  · simp [hq]
  simp only [hp, hq, dif_neg, not_false_eq_true, and_self, dif_pos, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_eq_single p.2]
  · by_cases h : p.2 = q.2
    · simp only [h, if_true, mul_apply, transpose_apply]
    · simp [h, Ne.symm h]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem inner_emb (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (f f' : FreeT b L) :
    ⟪emb x f.1, emb x f'.1⟫ = ∑ a, x (f, a) * x (f', a) := by
  simp only [emb, dif_neg f.2, dif_neg f'.2, Subtype.coe_eta]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.1 (lieBasis N).orthonormal a a, if_pos rfl]
    ring
  · intro a' _ ha'
    rw [real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.1 (lieBasis N).orthonormal a a', if_neg (Ne.symm ha')]
    simp
  · simp

/-- The coordinates of one component. -/
def compv (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (c : LieIdx N) : FreeT b L → ℝ := fun f => x (f, c)

theorem qForm_emb (M : Matrix (FreeT b L) (FreeT b L) ℝ) (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    qForm M (emb x) = ∑ c, compv x c ⬝ᵥ (M *ᵥ compv x c) := by
  simp only [qForm, inner_emb, compv, dotProduct, mulVec, Finset.mul_sum]
  symm
  rw [Finset.sum_comm (s := (Finset.univ : Finset (LieIdx N))) (t := (Finset.univ : Finset (FreeT b L)))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (LieIdx N))) (t := (Finset.univ : Finset (FreeT b L)))]
  exact Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun c _ => by ring

theorem matCLM_kron_apply (D : Matrix (FreeT b L) (FreeT b L) ℝ)
    (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) (g : FreeT b L) (c : LieIdx N) :
    Lib.Gaussian.matCLM (kron D) x (g, c) = (D *ᵥ compv x c) g := by
  simp only [Lib.Gaussian.matCLM_apply, kron, Fintype.sum_prod_type, mulVec, dotProduct, compv]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem norm_kron_sq (D : Matrix (FreeT b L) (FreeT b L) ℝ) (x : EuclideanSpace ℝ (FreeT b L × LieIdx N)) :
    ‖Lib.Gaussian.matCLM (kron D) x‖ ^ 2 = qForm (Dᵀ * D) (emb x) := by
  rw [EuclideanSpace.norm_sq_eq, qForm_emb, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Real.norm_eq_abs, sq_abs, matCLM_kron_apply]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [dotProduct, sq]

theorem continuous_emb :
    Continuous (emb : EuclideanSpace ℝ (FreeT b L × LieIdx N) → Field (Torus L) (Lie N)) := by
  have : (emb : EuclideanSpace ℝ (FreeT b L × LieIdx N) → Field (Torus L) (Lie N)) =
      fun x => fieldOfCoord (Lib.Gaussian.matCLM (Pm (N := N) (b := b) (L := L)) x) := by
    funext x; rw [fieldOfCoord_Pm]
  rw [this]
  exact Lib.Gaussian.continuous_fieldOfCoord.comp (Lib.Gaussian.matCLM _).continuous

/-- **`gaussExpT` as a Lebesgue integral.** -/
theorem gaussExpT_eq (M : Matrix (FreeT b L) (FreeT b L) ℝ) (hM : M.PosDef)
    (Γ : Link (Torus L) → Link (Torus L) → ℝ)
    (hΓ : ∀ e e', Γ e e' = if h : ¬ inTreeT b e ∧ ¬ inTreeT b e' then M⁻¹ ⟨e, h.1⟩ ⟨e', h.2⟩ else 0) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ h : Field (Torus L) (Lie N) → ℝ, Continuous h →
      gaussExpT (N := N) Γ h = κ₀ * ∫ x : EuclideanSpace ℝ (FreeT b L × LieIdx N),
        Real.exp (-(1 / 2) * qForm M (emb x)) * h (emb x) := by
  set C := CFC.sqrt M⁻¹ with hCdef
  have hMi : 0 ≤ M⁻¹ := nonneg_iff_posSemidef.2 hM.inv.posSemidef
  have hCC : C * C = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hMi
  have hCt : Cᵀ = C := by
    have h1 : star C = C := (CFC.sqrt_nonneg M⁻¹).isSelfAdjoint
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
    exact h1
  have hMdet : M⁻¹.det ≠ 0 := hM.inv.det_pos.ne'
  have hdetC : C.det ≠ 0 := by
    intro h0
    have : C.det * C.det = M⁻¹.det := by rw [← det_mul, hCC]
    rw [h0, zero_mul] at this
    exact hMdet this.symm
  have hCinv : C⁻¹ * C = 1 := nonsing_inv_mul C (isUnit_iff_ne_zero.2 hdetC)
  set Ck := kron (N := N) C with hCk
  have hk1 : kron (N := N) C⁻¹ * Ck = 1 := by rw [hCk, kron_mul, hCinv, kron_one]
  have hkdet : Ck.det ≠ 0 := by
    intro h0
    have := congrArg det hk1
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hS : covMatT (N := N) Γ = (Pm (N := N) (b := b) (L := L) * Ck) * (Pm * Ck)ᵀ :=
    covMatT_eq C Γ fun e e' => by rw [hΓ, hCt, hCC]
  have hMM : C⁻¹ᵀ * C⁻¹ = M := by
    rw [transpose_nonsing_inv, hCt, ← Matrix.mul_inv_rev, hCC]
    exact nonsing_inv_nonsing_inv M (isUnit_iff_ne_zero.2 hM.det_pos.ne')
  have hZ := Lib.Gaussian.gZ_pos (EuclideanSpace ℝ (FreeT b L × LieIdx N))
  refine ⟨|Ck.det|⁻¹ / Lib.Gaussian.gZ (EuclideanSpace ℝ (FreeT b L × LieIdx N)),
    div_pos (inv_pos.2 (abs_pos.2 hkdet)) hZ, fun h hh => ?_⟩
  unfold gaussExpT
  rw [hS, Lib.Gaussian.integral_mvGaussian _ (fun z => h (fieldOfCoord z)) (hh.comp Lib.Gaussian.continuous_fieldOfCoord)]
  set G : EuclideanSpace ℝ (FreeT b L × LieIdx N) → ℝ :=
    fun x => Lib.Gaussian.gpdf (Lib.Gaussian.matCLM (kron (N := N) C⁻¹) x) * h (emb x) with hG
  have e1 : ∀ y, Lib.Gaussian.gpdf y * h (fieldOfCoord (Lib.Gaussian.matCLM (Pm * Ck) y)) = G (Lib.Gaussian.matCLM Ck y) := by
    intro y
    rw [hG]
    dsimp only
    rw [← matCLM_mul, hk1, matCLM_one, matCLM_mul, fieldOfCoord_Pm]
  simp only [e1]
  rw [Lib.Gaussian.integral_comp_matCLM Ck hkdet G, hG]
  dsimp only
  have e2 : ∀ x : EuclideanSpace ℝ (FreeT b L × LieIdx N),
      Lib.Gaussian.gpdf (Lib.Gaussian.matCLM (kron (N := N) C⁻¹) x) * h (emb x) =
        (Real.exp (-(1 / 2) * qForm M (emb x)) * h (emb x)) /
          Lib.Gaussian.gZ (EuclideanSpace ℝ (FreeT b L × LieIdx N)) := by
    intro x
    rw [Lib.Gaussian.gpdf, norm_kron_sq, hMM]
    ring
  simp only [e2]
  rw [integral_div]
  ring

end YMFlow.M2.Proofs.LaplaceAsymp
