module

public import SigmaModel.Proofs.Obs.Isometry.Convolution
public import SigmaModel.Proofs.Obs.Isometry.PositiveTwo
public import SigmaModel.Proofs.Obs.EdgeLift.Average
public import SigmaModel.Proofs.Bg.Kernels.Division.StripSquareRoot
import Mathlib.Analysis.Matrix.PosDef

/-!
# Real exponential square roots of edge symbols (Isometry, L1000, L1005,
L6816–L6821).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift Complex
open scoped Matrix

private theorem coercive_eigenvalue {M : EdgeMatrix} (hM : M.IsHermitian) {γ : ℝ}
    (hc : IsKernelCoercive M γ) (i : Fin 2) : γ ≤ hM.eigenvalues i := by
  let v := hM.eigenvectorBasis i
  have hn : (∑ j, ‖v.ofLp j‖ ^ 2) = 1 := by
    rw [← PiLp.norm_sq_eq_of_L2, hM.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hq := hc v.ofLp
  change γ * (∑ j, ‖v.ofLp j‖ ^ 2) ≤ (star v.ofLp ⬝ᵥ M *ᵥ v.ofLp).re at hq
  rw [hn, mul_one, hM.mulVec_eigenvectorBasis i, dotProduct_smul] at hq
  have hr : (star v.ofLp ⬝ᵥ v.ofLp).re = 1 := by
    simpa only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hn
  change γ ≤ (((hM.eigenvalues i : ℝ) : ℂ) * (star v.ofLp ⬝ᵥ v.ofLp)).re at hq
  simpa only [Complex.re_ofReal_mul, hr, mul_one] using hq

private theorem positive_trace_det {M : EdgeMatrix} (hM : M.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hc : IsKernelCoercive M γ) :
    ∃ d t : ℝ, 0 < d ∧ 0 < t ∧ M.det = (d : ℂ) ∧ M.trace = (t : ℂ) := by
  let x := hM.eigenvalues 0
  let y := hM.eigenvalues 1
  have hx := hγ.trans_le (coercive_eigenvalue hM hc 0)
  have hy := hγ.trans_le (coercive_eigenvalue hM hc 1)
  refine ⟨x * y, x + y, mul_pos hx hy, add_pos hx hy, ?_, ?_⟩
  · rw [hM.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    exact (ofReal_mul x y).symm
  · rw [hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    exact (ofReal_add x y).symm

/-- On a positive Hermitian matrix the two scalar coefficients of the
two-by-two square-root formula are real. -/
theorem root_formula_real {M : EdgeMatrix} (hM : M.IsHermitian) {γ : ℝ}
    (hγ : 0 < γ) (hc : IsKernelCoercive M γ) :
    sqrtMatrixTwo M =
      ((√(M.trace.re + 2 * √M.det.re))⁻¹ : ℝ) •
        (M + (√M.det.re : ℝ) • (1 : EdgeMatrix)) := by
  obtain ⟨d, t, hd, ht, hdet, htrace⟩ := positive_trace_det hM hγ hc
  have hroot (r : ℝ) (hr : 0 ≤ r) :
      (r : ℂ) ^ (1 / 2 : ℂ) = (√r : ℝ) := by
    simpa [Complex.sqrt, one_div] using
      (Complex.sqrt_of_nonneg (a := (r : ℂ)) (by simpa using hr))
  rw [sqrtMatrixTwo, hdet, htrace, hroot d hd.le]
  -- Resolve both scalar actions entrywise.
  have he : (t : ℂ) + 2 * (√d : ℝ) = ((t + 2 * √d : ℝ) : ℂ) := by push_cast; rfl
  rw [he, hroot _ (by positivity)]
  ext i j
  simp only [ofReal_re, Matrix.smul_apply, Matrix.add_apply,
    RCLike.real_smul_eq_coe_mul (K := ℂ), smul_eq_mul]
  congr 1
  exact (Complex.ofReal_inv _).symm

theorem root_reality {A : Momentum → EdgeMatrix} {a B γ : ℝ}
    (hA : IsPositiveStripTwo a B γ A) (hγ : 0 < γ)
    (hr : ∀ p : Fin 2 → ℝ, ∀ i j,
      A (realMomentum (-p)) i j = star (A (realMomentum p) i j)) :
    ∀ p : Fin 2 → ℝ, ∀ i j,
      sqrtMatrixTwo (A (realMomentum (-p))) i j =
        star (sqrtMatrixTwo (A (realMomentum p)) i j) := by
  intro p i j
  have h₁ := hA.2 p
  have h₂ := hA.2 (-p)
  rw [root_formula_real h₁.1 hγ h₁.2, root_formula_real h₂.1 hγ h₂.2]
  have hd : (A (realMomentum (-p))).det.re = (A (realMomentum p)).det.re := by
    have he : (A (realMomentum (-p))).det = star (A (realMomentum p)).det := by
      simp only [Matrix.det_fin_two, hr, star_sub, star_mul]
      ring
    rw [he]
    rfl
  have ht : (A (realMomentum (-p))).trace.re = (A (realMomentum p)).trace.re := by
    simp only [Matrix.trace_fin_two, hr, Complex.add_re, Complex.star_def, Complex.conj_re]
  rw [hd, ht]
  simp only [Matrix.smul_apply, Matrix.add_apply, hr, RCLike.real_smul_eq_coe_mul (K := ℂ),
    star_mul, star_add, Complex.star_def]
  by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> ring

/-- Realization of a matrix symbol with the reality relation. -/
theorem edgeSymbol_realization {a B : ℝ} {A : Momentum → EdgeMatrix}
    (ha : 0 < a) (hB : 0 ≤ B) (hA : ∀ i j, StripSymbol a B (fun p => A p i j))
    (hreal : ∀ p : Fin 2 → ℝ, ∀ i j, A (realMomentum (-p)) i j =
      star (A (realMomentum p) i j)) :
    ∀ p : Fin 2 → ℝ, edgeSymbol (matrixCoefficient A) (realMomentum p) =
      A (realMomentum p) := by
  intro p
  ext i j
  simp only [edgeSymbol, Matrix.of_apply, matrixCoefficient]
  exact symbol_real_coefficients ha hB (hA i j) (fun q => hreal q i j) p

/-- A real Hermitian symbol gives symmetric coefficients. -/
theorem realized_symm {a B b C : ℝ} {A : Momentum → EdgeMatrix}
    (ha : 0 < a) (hB : 0 ≤ B) (hb : 0 < b)
    (hA : ∀ i j, StripSymbol a B (fun p => A p i j))
    (hreal : ∀ p : Fin 2 → ℝ, ∀ i j, A (realMomentum (-p)) i j =
      star (A (realMomentum p) i j))
    (hherm : ∀ p : Fin 2 → ℝ, (A (realMomentum p)).IsHermitian)
    (hw : (matrixCoefficient A).DistLe 0 b C) :
    ∀ z i j, matrixCoefficient A (-z) j i = matrixCoefficient A z i j := by
  let β := matrixCoefficient A
  have hr := edgeSymbol_realization ha hB hA hreal
  have hh (p : Fin 2 → ℝ) :
      edgeSymbol (adjoint β) (realMomentum p) = edgeSymbol β (realMomentum p) := by
    rw [edgeSymbol_adjoint, hr p, (hherm p).eq]
  have hd : EdgeCoef.DistLe (adjoint β) 0 b C := by
    simpa only [show adjoint (0 : EdgeCoef) = 0 from rfl] using dist_adjoint hw
  have he : adjoint β = β := calc
    adjoint β = matrixCoefficient (edgeSymbol (adjoint β)) := (edgeSymbol_coeff hb hd).symm
    _ = matrixCoefficient (edgeSymbol β) := by
      funext z i j
      change (planeCoeff (fun p => edgeSymbol (adjoint β) (realMomentum p) i j) z).re = _
      rw [show (fun p => edgeSymbol (adjoint β) (realMomentum p) i j) =
        (fun p => edgeSymbol β (realMomentum p) i j) from
        funext fun p => congrFun (congrFun (hh p) i) j]
      rfl
    _ = β := edgeSymbol_coeff hb hw
  intro z i j
  exact congrFun (congrFun (congrFun he z) i) j

/-- A single square root construction for any exponential positive edge symbol. -/
@[expose] noncomputable def positiveRoot (β : EdgeCoef) : EdgeCoef :=
  matrixCoefficient (fun p => sqrtMatrixTwo (edgeSymbol β p))

theorem positiveRoot_properties (a B γ : ℝ) (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ β : EdgeCoef,
      β.DistLe 0 a B →
      (∀ z i j, β (-z) j i = β z i j) →
      (∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol β (realMomentum p)) γ) →
      (positiveRoot β).DistLe 0 b C ∧
        (∀ z i j, positiveRoot β (-z) j i = positiveRoot β z i j) ∧
        coefMul (positiveRoot β) (positiveRoot β) = β ∧
        (∀ (S : Finset (EdgeOf Lattice)) (h : EdgeOf Lattice → ℝ),
          0 ≤ ∑ e ∈ S, ∑ f ∈ S, h e * edgeKer (positiveRoot β) e f * h f) := by
  obtain ⟨b', M, hb', hb'a, hM, hroot⟩ :=
    StripSquareRoot.proof (a / 2) B γ (half_pos ha) hB hγ
  let b := b' / 2
  have hb : 0 < b := half_pos hb'
  have hbb' : b < b' := by dsimp [b]; linarith
  obtain ⟨K, hK, hk⟩ := coeff_edges_bound b' b hb.le hbb'
  refine ⟨b, K * M, hb, by positivity, ?_⟩
  intro β hβ hs hpos
  have hA : IsPositiveStripTwo (a / 2) B γ (edgeSymbol β) :=
    ⟨edgeSymbol_strip ha hβ, fun p => ⟨edgeSymbol_hermitian hs p, hpos p⟩⟩
  obtain ⟨hSsq, hSstrip, hSpos⟩ := hroot (edgeSymbol β) hA
  let S := fun p => sqrtMatrixTwo (edgeSymbol β p)
  have hSr : ∀ p : Fin 2 → ℝ, ∀ i j, S (realMomentum (-p)) i j =
      star (S (realMomentum p) i j) := root_reality hA hγ (edgeSymbol_reality β)
  have hSs (i j : Fin 2) : StripSymbol b' M (fun p => S p i j) := (hSstrip i j).1
  have hwb : (positiveRoot β).DistLe 0 b (K * M) := hk M S hM.le hSs
  have hsym := realized_symm hb' hM.le hb hSs hSr (fun p => (hSpos p).1) hwb
  have hreal := edgeSymbol_realization hb' hM.le hSs hSr
  have hsquare (p : Fin 2 → ℝ) :
      edgeSymbol (coefMul (positiveRoot β) (positiveRoot β)) (realMomentum p) =
        edgeSymbol β (realMomentum p) := by
    rw [edgeSymbol_mul hb hwb hwb _ (real_mem_strip (half_pos hb) p)]
    change edgeSymbol (matrixCoefficient S) _ * edgeSymbol (matrixCoefficient S) _ = _
    rw [hreal p, (hSsq _ (real_mem_strip hb' p)).2]
  have hsquare' : coefMul (positiveRoot β) (positiveRoot β) = β := calc
    _ = matrixCoefficient (edgeSymbol (coefMul (positiveRoot β) (positiveRoot β))) :=
      (edgeSymbol_coeff hb (coefMul_bound hb.le hwb hwb)).symm
    _ = matrixCoefficient (edgeSymbol β) := by
      funext z i j
      change (planeCoeff (fun p => edgeSymbol (coefMul (positiveRoot β) (positiveRoot β))
        (realMomentum p) i j) z).re = _
      rw [show (fun p => edgeSymbol (coefMul (positiveRoot β) (positiveRoot β))
        (realMomentum p) i j) = (fun p => edgeSymbol β (realMomentum p) i j) from
        funext fun p => congrFun (congrFun (hsquare p) i) j]
      rfl
    _ = β := edgeSymbol_coeff ha hβ
  refine ⟨hwb, hsym, hsquare', fun S' h => ?_⟩
  have he := coeff_edges_lower hb' hSs (fun p _ => (hSpos p).2) S' h
  exact (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans he

end SigmaModel.ObsIsometry
