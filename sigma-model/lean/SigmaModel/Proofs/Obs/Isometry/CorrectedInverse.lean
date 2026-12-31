module

public import SigmaModel.Proofs.Obs.Isometry.SymbolAlgebra
public import SigmaModel.Proofs.Obs.Isometry.Conjugation
public import SigmaModel.Proofs.Obs.EdgeLift.Coercivity
import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive curl correction of the inverse lift (Isometry, L996–L1000).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsFold ObsEdgeLift Bg.Resolvent
open scoped Matrix ComplexOrder

@[expose] noncomputable def correctedInv (lam : ℝ) (J : EdgeCoef) : EdgeCoef :=
  J + lam • coefMul J (coefMul curlCoef J)

theorem correctedInv_bound {a B lam : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ lam)
    {J : EdgeCoef} (hJ : J.DistLe 0 a B) :
    (correctedInv lam J).DistLe 0 a (B + lam * (64 * Real.exp (2 * a) * B ^ 2)) := by
  have h := dist_add hJ (dist_smul (coefMul_bound ha hJ
    (coefMul_bound ha (curlCoef_bound a ha) hJ)) lam)
  have he : B + lam * (64 * Real.exp (2 * a) * B ^ 2) =
      B + |lam| * (2 * B * (2 * (16 * Real.exp (2 * a)) * B)) := by
    rw [abs_of_nonneg hl]; ring
  rw [he]
  simpa only [correctedInv, smul_zero, add_zero] using h

theorem correctedInv_symm {a B lam : ℝ} (ha : 0 ≤ a) {J : EdgeCoef}
    (hJ : J.DistLe 0 a B) (hs : ∀ z i j, J (-z) j i = J z i j) :
    ∀ z i j, correctedInv lam J (-z) j i = correctedInv lam J z i j := by
  apply (coef_symm_iff _).mpr
  have hj := (coef_symm_iff J).mp hs
  have hc := (coef_symm_iff curlCoef).mp curlCoef_symm
  have hJabs := kernel_abs ha hJ
  have hCabs := kernel_abs ha (curlCoef_bound a ha)
  have he : edgeKer (correctedInv lam J) =
      edgeKer J + lam • kerMul (edgeKer J) (kerMul (edgeKer curlCoef) (edgeKer J)) := by
    change edgeKer J + lam • edgeKer (coefMul J (coefMul curlCoef J)) = _
    rw [edgeKer_mul, edgeKer_mul]
  -- Reassociate the three symmetric factors.
  rw [he]
  funext x y
  change edgeKer J y x + lam * kerMul (edgeKer J)
    (kerMul (edgeKer curlCoef) (edgeKer J)) y x = _
  have hprod : kerT (kerMul (edgeKer J) (kerMul (edgeKer curlCoef) (edgeKer J))) =
      kerMul (edgeKer J) (kerMul (edgeKer curlCoef) (edgeKer J)) := by
    rw [transpose_mul, transpose_mul, hj, hc, kerMul_assoc hJabs hCabs hJabs]
  rw [show edgeKer J y x = edgeKer J x y from congrFun (congrFun hj x) y,
    show kerMul (edgeKer J) (kerMul (edgeKer curlCoef) (edgeKer J)) y x =
      kerMul (edgeKer J) (kerMul (edgeKer curlCoef) (edgeKer J)) x y from
      congrFun (congrFun hprod x) y]
  rfl

theorem correctedInv_turn (lam : ℝ) {J : EdgeCoef} (hJ : J.IsTurnInvariant) :
    (correctedInv lam J).IsTurnInvariant := by
  rw [← fixed_iff_turn] at hJ ⊢
  have hc := (fixed_iff_turn curlCoef).mpr curlCoef_turn
  have h (A B : EdgeCoef) (t : ℝ) : rotate (A + t • B) = rotate A + t • rotate B := by
    funext z i j
    simp only [rotate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [correctedInv, h, rotate_product, rotate_product, hJ, hc]

theorem correctedInv_swap (lam : ℝ) (J : EdgeCoef) :
    (correctedInv lam J).swap = correctedInv lam J.swap := by
  have h (A B : EdgeCoef) (t : ℝ) :
      EdgeCoef.swap (A + t • B) = A.swap + t • B.swap := rfl
  simp only [correctedInv, h, swap_product, curlCoef_swap]

theorem correctedInv_symbol {a B lam : ℝ} (ha : 0 < a) {J : EdgeCoef}
    (hJ : J.DistLe 0 a B) (p : Momentum) (hp : p ∈ momentumStrip (a / 2)) :
    edgeSymbol (correctedInv lam J) p =
      edgeSymbol J p + (lam : ℂ) • (edgeSymbol J p * (edgeSymbol curlCoef p * edgeSymbol J p)) := by
  let H := coefMul J (coefMul curlCoef J)
  have hh : H.DistLe 0 a (2 * B * (2 * (16 * Real.exp (2 * a)) * B)) :=
    coefMul_bound ha.le hJ (coefMul_bound ha.le (curlCoef_bound a ha.le) hJ)
  have hhl : EdgeCoef.DistLe (lam • H) 0 a (|lam| * (2 * B *
      (2 * (16 * Real.exp (2 * a)) * B))) := by
    simpa only [smul_zero] using dist_smul hh lam
  rw [correctedInv, edgeSymbol_add ha hJ hhl p hp, edgeSymbol_smul,
    edgeSymbol_mul ha hJ (coefMul_bound ha.le (curlCoef_bound a ha.le) hJ) p hp,
    edgeSymbol_mul ha (curlCoef_bound a ha.le) hJ p hp]

theorem correctedInv_zero {a B lam : ℝ} (ha : 0 < a) {J : EdgeCoef}
    (hJ : J.DistLe 0 a B) (h₀ : edgeSymbol J (realMomentum 0) = 1) :
    edgeSymbol (correctedInv lam J) (realMomentum 0) = 1 := by
  rw [correctedInv_symbol ha hJ _ (real_mem_strip (half_pos ha) 0), h₀, curlCoef_zero]
  simp

theorem correctedInv_coercive {a B lam γ : ℝ} (ha : 0 < a) (hl : 0 ≤ lam)
    {J : EdgeCoef} (hJ : J.DistLe 0 a B) (hs : ∀ z i j, J (-z) j i = J z i j)
    (hpos : ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol J (realMomentum p)) γ) :
    ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol (correctedInv lam J) (realMomentum p)) γ := by
  intro p v
  let M := edgeSymbol J (realMomentum p)
  let R : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ i => curlRow (realMomentum p) i
  have hcurl : edgeSymbol curlCoef (realMomentum p) = Rᴴ * R := by
    ext i j
    rw [curlCoef_symbol, Matrix.mul_apply]
    simp only [Fintype.sum_unique, Matrix.conjTranspose_apply, R, Matrix.of_apply]
    congr 1
    have h (k : Fin 2) : forward (-realMomentum p) k =
        star (forward (realMomentum p) k) := by
      unfold forward
      simp only [Pi.neg_apply, star_sub, Complex.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_I, realMomentum, Complex.conj_ofReal, map_one]
      congr 2
      ring
    fin_cases i
    · change -forward (-realMomentum p) 1 = star (-forward (realMomentum p) 1)
      rw [h, star_neg]
    · change forward (-realMomentum p) 0 = star (forward (realMomentum p) 0)
      exact h 0
  have hM : M.IsHermitian := edgeSymbol_hermitian hs p
  have hh : (M * (Rᴴ * R * M)).PosSemidef := by
    have he : M * (Rᴴ * R * M) = (R * M)ᴴ * (R * M) := by
      rw [Matrix.conjTranspose_mul, hM.eq]
      simp only [Matrix.mul_assoc]
    rw [he]
    exact Matrix.posSemidef_conjTranspose_mul_self (R * M)
  have hq : 0 ≤ (star v ⬝ᵥ (M * (Rᴴ * R * M)) *ᵥ v).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hh).2 v)).1
  have he := hpos p v
  rw [correctedInv_symbol ha hJ _ (real_mem_strip (half_pos ha) p), hcurl]
  change γ * Bg.Resolvent.sqNorm v ≤ Bg.Resolvent.reQuad (M + (lam : ℂ) • (M * (Rᴴ * R * M))) v
  rw [reQuad_add, reQuad_real_smul]
  exact he.trans (le_add_of_nonneg_right (mul_nonneg hl hq))

theorem correctedInv_difference {a B lam t : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ lam)
    {J J' : EdgeCoef} (hJ : J.DistLe 0 a B) (hJ' : J'.DistLe 0 a B)
    (hd : J.DistLe J' a t) :
    (correctedInv lam J).DistLe (correctedInv lam J') a
      ((1 + lam * (128 * Real.exp (2 * a) * B)) * t) := by
  let C := 16 * Real.exp (2 * a)
  have hC := curlCoef_bound a ha
  have hzero : curlCoef.DistLe curlCoef a 0 := by
    intro S; simp
  have h₁ := coefMul_difference ha hC hC hJ hJ' hzero hd
  have h₂ := coefMul_difference ha hJ hJ' (coefMul_bound ha hC hJ)
    (coefMul_bound ha hC hJ') hd h₁
  have h := dist_add hd (dist_smul h₂ lam)
  have he : (1 + lam * (128 * Real.exp (2 * a) * B)) * t =
      t + |lam| * (2 * t * (2 * (16 * Real.exp (2 * a)) * B) +
        2 * B * (2 * 0 * B + 2 * (16 * Real.exp (2 * a)) * t)) := by
    rw [abs_of_nonneg hl]; ring
  rw [he]
  exact h

end SigmaModel.ObsIsometry
