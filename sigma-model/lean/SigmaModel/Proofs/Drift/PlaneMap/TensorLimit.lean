module

public import SigmaModel.Defs.Drift.Tensors
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! For `DriftPlaneMap`, separate multilinearity survives the entrywise limits of L2302. -/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftPlaneMap

theorem derivative_multilinear {d m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (f : (X → Amb d) → ℝ) (I : Fin m → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ,
      ∀ w, driftDerivative f I w = A w :=
  ⟨(iteratedFDeriv ℝ m f 0).compContinuousLinearMap
    (fun i => ContinuousLinearMap.single ℝ (fun _ : X => Amb d) (I i)), fun _ => rfl⟩

private theorem multilinear_basis_expansion {d m : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ) (w : Fin m → Amb d) :
    A w = ∑ k : Fin m → Fin d,
      (∏ a, w a (k a)) * A (fun a => EuclideanSpace.single (k a) 1) := by
  classical
  have hw (a : Fin m) :
      (∑ i, w a i • EuclideanSpace.single i 1) = w a := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (w a)
  conv_lhs => rw [← funext hw]
  rw [A.map_sum]
  exact Finset.sum_congr rfl fun k _ => A.map_smul_univ _ _



theorem multilinear_limit {d m : ℕ}
    (A : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ)
    (f : (Fin m → Amb d) → ℝ) (hf : ∀ w, Tendsto (fun s => A s w) atTop (𝓝 (f w))) :
    ∃ B : ContinuousMultilinearMap ℝ (fun _ : Fin m => Amb d) ℝ, ∀ w, f w = B w := by
  classical
  let basisEntry (k : Fin m → Fin d) := fun a => EuclideanSpace.single (k a) (1 : ℝ)
  let summand (k : Fin m → Fin d) :=
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin m) (f (basisEntry k))).compContinuousLinearMap
      (fun a => EuclideanSpace.proj (k a))
  let B := ∑ k : Fin m → Fin d, summand k
  refine ⟨B, fun w => tendsto_nhds_unique (hf w) ?_⟩
  have hl := tendsto_finsetSum (Finset.univ : Finset (Fin m → Fin d)) fun k _ =>
    (tendsto_const_nhds (x := ∏ a, w a (k a))).mul (hf (basisEntry k))
  have hB (w : Fin m → Amb d) : B w =
      ∑ k, (∏ a, w a (k a)) * f (basisEntry k) := by
    simp [B, summand, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply]
  rw [hB]
  exact hl.congr fun s => (multilinear_basis_expansion (A s) w).symm

private noncomputable def flipCoordinate {d : ℕ} (j : Fin d) : Amb d ≃ₗᵢ[ℝ] Amb d :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private theorem flipCoordinate_single {d : ℕ} (i j : Fin d) :
    flipCoordinate j (EuclideanSpace.single i (1 : ℝ)) =
      (if i = j then (-1 : ℝ) else 1) • EuclideanSpace.single i 1 := by
  ext k
  have ht : (flipCoordinate j (EuclideanSpace.single i (1 : ℝ))) k =
      (if k = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)
        ((EuclideanSpace.single i (1 : ℝ)) k) := rfl
  rw [ht]
  by_cases hk : k = i
  · subst k
    by_cases h : i = j <;> simp [h, PiLp.single_apply]
  · change _ = ((if i = j then (-1 : ℝ) else 1) • EuclideanSpace.single i 1) k
    rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_right hk, smul_zero]
    exact map_zero _

theorem isotropic_bilinear {d : ℕ} (i₀ : Fin d)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Amb d) ℝ)
    (h : ∀ (R : Amb d ≃ₗᵢ[ℝ] Amb d) w, A (fun a => R (w a)) = A w)
    (w : Fin 2 → Amb d) :
    A w = A (fun _ => EuclideanSpace.single i₀ 1) * inner ℝ (w 0) (w 1) := by
  classical
  let b (i : Fin d) := EuclideanSpace.single i (1 : ℝ)
  let k₀ := A (fun _ => b i₀)
  have hdiag (i : Fin d) : A (fun _ => b i) = k₀ := by
    let R := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i i₀)
    have hR : R (b i) = b i₀ := by
      rw [show R (b i) = b (Equiv.swap i i₀ i) from
        EuclideanSpace.piLpCongrLeft_single (Equiv.swap i i₀) i 1, Equiv.swap_apply_left]
    simpa only [hR, k₀] using (h R (fun _ => b i)).symm
  have hcoef (k : Fin 2 → Fin d) :
      A (fun a => b (k a)) = if k 1 = k 0 then k₀ else 0 := by
    by_cases hk : k 1 = k 0
    · have hfun : (fun a => b (k a)) = fun _ => b (k 0) := by
        funext a
        refine Fin.cases rfl (fun j => ?_) a
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact congrArg b hk
      rw [ite_eq_left hk, hfun]
      exact hdiag _
    · rw [ite_eq_right hk]
      have he := h (flipCoordinate (k 0)) (fun a => b (k a))
      simp only [b, flipCoordinate_single, A.map_smul_univ, Fin.prod_univ_two, ite_true,
        ite_eq_right hk, mul_one, smul_eq_mul] at he
      change (-1 : ℝ) * A (fun a => b (k a)) = A (fun a => b (k a)) at he
      linarith
  rw [multilinear_basis_expansion]
  change (∑ k : Fin 2 → Fin d, (∏ a, w a (k a)) * A (fun a => b (k a))) =
    k₀ * inner ℝ (w 0) (w 1)
  simp only [hcoef, Fin.prod_univ_two]
  have hsum :
      (∑ k : Fin 2 → Fin d, w 0 (k 0) * w 1 (k 1) * (if k 1 = k 0 then k₀ else 0)) =
        ∑ p : Fin d × Fin d, w 0 p.1 * w 1 p.2 * (if p.2 = p.1 then k₀ else 0) :=
    Fintype.sum_equiv (finTwoArrowEquiv (Fin d)) _ _ (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

end SigmaModel.DriftPlaneMap


