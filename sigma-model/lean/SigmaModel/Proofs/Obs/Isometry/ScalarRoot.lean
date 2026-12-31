module

public import SigmaModel.Proofs.Obs.Isometry.RootDifference
public import SigmaModel.Proofs.Obs.Isometry.RootSymmetry
import Mathlib.Tactic.Ring

/-!
# Positive scalar convolution square roots for the plaquette factor
(Isometry, L999–L1006).
-/

public section

namespace SigmaModel.ObsIsometry

open Bg ObsEdgeLift
open scoped Matrix

@[expose] def scalarCoef (f : Lattice → ℝ) : EdgeCoef :=
  fun z i j => if i = j then f z else 0

theorem scalarCoef_dist {f g : Lattice → ℝ} {a B : ℝ} (h : FormDistLe f g a B) :
    (scalarCoef f).DistLe (scalarCoef g) a (2 * B) := by
  intro S
  simp only [scalarCoef, Fin.sum_univ_two, ite_true, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, sub_self, abs_zero, add_zero, zero_add,
    ← two_mul, mul_left_comm (Real.exp _), ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h S) (by norm_num)

theorem scalarCoef_symbol (f : Lattice → ℝ) (p : Momentum) :
    edgeSymbol (scalarCoef f) p = waveSymbol f p • (1 : EdgeMatrix) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [edgeSymbol, scalarCoef, waveSymbol]
  · simp [edgeSymbol, scalarCoef, h, waveSymbol]

theorem scalarCoef_kernel (f : Lattice → ℝ) (x y : Lattice) (i j : Fin 2) :
    edgeKer (scalarCoef f) (x, i) (y, j) = if i = j then convKer f x y else 0 := rfl

/-- The scalar root is the diagonal entry of the common two-by-two root. -/
@[expose] noncomputable def scalarRoot (f : Lattice → ℝ) : Lattice → ℝ :=
  fun z => positiveRoot (scalarCoef f) z 0 0

theorem scalarRoot_coef (f : Lattice → ℝ) :
    positiveRoot (scalarCoef f) = scalarCoef (scalarRoot f) := by
  funext z i j
  have h (p : Fin 2 → ℝ) : edgeSymbol (scalarCoef f) (realMomentum p) =
      waveSymbol f (realMomentum p) • (1 : EdgeMatrix) := scalarCoef_symbol _ _
  by_cases hij : i = j
  · subst j
    change (planeCoeff (fun p =>
      sqrtMatrixTwo (edgeSymbol (scalarCoef f) (realMomentum p)) i i) z).re =
      if i = i then scalarRoot f z else 0
    rw [ite_eq_left rfl]
    change _ = (planeCoeff (fun p =>
      sqrtMatrixTwo (edgeSymbol (scalarCoef f) (realMomentum p)) 0 0) z).re
    apply congrArg Complex.re
    apply congrArg (fun g => planeCoeff g z)
    funext p
    rw [h, sqrtMatrixTwo]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, ite_true, smul_eq_mul,
      mul_one]
  · change (planeCoeff (fun p =>
      sqrtMatrixTwo (edgeSymbol (scalarCoef f) (realMomentum p)) i j) z).re =
      if i = j then scalarRoot f z else 0
    rw [ite_eq_right hij]
    have hzero : (fun p : Fin 2 → ℝ => sqrtMatrixTwo
        (edgeSymbol (scalarCoef f) (realMomentum p)) i j) = 0 := by
      funext p
      rw [h, sqrtMatrixTwo]
      simp [hij]
    rw [hzero]
    simp [planeCoeff]

private theorem scalar_coercive {f : Lattice → ℝ} {γ : ℝ}
    (h : ∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol f (realMomentum p)).re) :
    ∀ p : Fin 2 → ℝ, IsKernelCoercive (edgeSymbol (scalarCoef f) (realMomentum p)) γ := by
  intro p v
  rw [scalarCoef_symbol]
  change γ * (∑ i, ‖v i‖ ^ 2) ≤
    (star v ⬝ᵥ (waveSymbol f (realMomentum p) • (1 : EdgeMatrix)) *ᵥ v).re
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  have he : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Pi.star_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  rw [he, smul_eq_mul, Complex.re_mul_ofReal]
  exact mul_le_mul_of_nonneg_right (h p) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem scalar_root_properties (a B γ : ℝ) (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ f : Lattice → ℝ,
      FormDistLe f 0 a B → (∀ z, f (-z) = f z) →
      (∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol f (realMomentum p)).re) →
      FormDistLe (scalarRoot f) 0 b C ∧
      (∀ z, scalarRoot f (-z) = scalarRoot f z) ∧
      kerMul (convKer (scalarRoot f)) (convKer (scalarRoot f)) = convKer f := by
  obtain ⟨b, C, hb, hC, hr⟩ := positiveRoot_properties a (2 * B) γ ha (by positivity) hγ
  refine ⟨b, C, hb, hC, ?_⟩
  intro f hf hs hp
  have he z i j : scalarCoef f (-z) j i = scalarCoef f z i j := by
    simp [scalarCoef, hs, eq_comm (a := i)]
  obtain ⟨hbnd, hsym, hsq, _⟩ :=
    hr (scalarCoef f) (by simpa only [show scalarCoef 0 = 0 from by funext z i j; simp [scalarCoef]]
      using scalarCoef_dist hf) he (scalar_coercive hp)
  refine ⟨entry_dist hbnd 0 0, fun z => hsym z 0 0, ?_⟩
  rw [scalarRoot_coef] at hsq
  have heq := congrArg edgeKer hsq
  rw [edgeKer_mul] at heq
  funext x y
  have he' := congrFun (congrFun heq (x, 0)) (y, 0)
  unfold kerMul at he' ⊢
  let k (e : Lattice × Fin 2) := edgeKer (scalarCoef (scalarRoot f)) (x, 0) e *
    edgeKer (scalarCoef (scalarRoot f)) e (y, 0)
  change (∑' e, k e) = _ at he'
  have hab := kernel_abs hb.le hbnd
  rw [scalarRoot_coef] at hab
  have hsum : Summable k := ((hab.mul hab).1 (x, 0) (y, 0)).of_norm
  rw [hsum.tsum_prod] at he'
  have hinner (z : Lattice) : (∑' i, k (z, i)) =
      convKer (scalarRoot f) x z * convKer (scalarRoot f) z y := by
    rw [tsum_fintype, Fin.sum_univ_two]
    simp [k, scalarCoef_kernel]
  simp_rw [hinner] at he'
  simpa only [scalarCoef_kernel, ite_true] using he'

theorem scalar_root_difference (a B γ : ℝ) (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ f g : Lattice → ℝ,
      FormDistLe f 0 a B → FormDistLe g 0 a B →
      (∀ z, f (-z) = f z) → (∀ z, g (-z) = g z) →
      (∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol f (realMomentum p)).re) →
      (∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol g (realMomentum p)).re) →
      ∀ t, FormDistLe f g a t → FormDistLe (scalarRoot f) (scalarRoot g) b (C * t) := by
  obtain ⟨b, C, hb, hC, hd⟩ := positiveRoot_difference a (2 * B) γ ha (by positivity) hγ
  refine ⟨b, 2 * C, hb, by positivity, ?_⟩
  intro f g hf hg hs hs' hp hp' t he
  have h₀ : scalarCoef 0 = 0 := by funext z i j; simp [scalarCoef]
  have h₁ z i j : scalarCoef f (-z) j i = scalarCoef f z i j := by
    simp [scalarCoef, hs, eq_comm (a := i)]
  have h₂ z i j : scalarCoef g (-z) j i = scalarCoef g z i j := by
    simp [scalarCoef, hs', eq_comm (a := i)]
  have hh := hd (scalarCoef f) (scalarCoef g)
    (by simpa only [h₀] using scalarCoef_dist hf) (by simpa only [h₀] using scalarCoef_dist hg)
    h₁ h₂ (scalar_coercive hp) (scalar_coercive hp') _ (scalarCoef_dist he)
  have hh' := entry_dist hh 0 0
  change FormDistLe (scalarRoot f) (scalarRoot g) b (C * (2 * t)) at hh'
  convert hh' using 1
  ring

theorem scalarRoot_turn {f : Lattice → ℝ} {a B γ b C : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hb : 0 < b)
    (h : FormDistLe f 0 a B) (hR : (positiveRoot (scalarCoef f)).DistLe 0 b C)
    (hs : ∀ z, f (-z) = f z)
    (hp : ∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol f (realMomentum p)).re)
    (ht : ∀ z, f (quarterTurn z) = f z) :
    ∀ z, scalarRoot f (quarterTurn z) = scalarRoot f z := by
  have hβ : (scalarCoef f).DistLe 0 a (2 * B) := by
    simpa only [show scalarCoef 0 = 0 from by funext z i j; simp [scalarCoef]]
      using scalarCoef_dist h
  have hs' z i j : scalarCoef f (-z) j i = scalarCoef f z i j := by
    simp [scalarCoef, hs, eq_comm (a := i)]
  have ht' : (scalarCoef f).IsTurnInvariant := by
    rw [← fixed_iff_turn]
    funext z i j
    fin_cases i <;> fin_cases j <;> simp [rotate, scalarCoef, shift, turnSign, ht]
  have he := (fixed_iff_turn _).mpr (positiveRoot_turn ha (by positivity) hγ hb hβ
    hR hs' (scalar_coercive hp) ht')
  rw [scalarRoot_coef] at he
  intro z
  have h := congrFun (congrFun (congrFun he z) 0) 0
  simpa [rotate, scalarCoef, shift, turnSign] using h

theorem scalarRoot_swap {f g : Lattice → ℝ} {a B γ b C : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ) (hb : 0 < b)
    (hf : FormDistLe f 0 a B) (hg : FormDistLe g 0 a B)
    (hRf : (positiveRoot (scalarCoef f)).DistLe 0 b C)
    (hRg : (positiveRoot (scalarCoef g)).DistLe 0 b C)
    (hs : ∀ z, f (-z) = f z) (hs' : ∀ z, g (-z) = g z)
    (hp : ∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol f (realMomentum p)).re)
    (hp' : ∀ p : Fin 2 → ℝ, γ ≤ (waveSymbol g (realMomentum p)).re)
    (hh : ∀ z, g (swapAxes z) = f z) :
    ∀ z, scalarRoot g (swapAxes z) = scalarRoot f z := by
  have h0 : scalarCoef 0 = 0 := by funext z i j; simp [scalarCoef]
  have he : scalarCoef g = (scalarCoef f).swap := by
    funext z i j
    have hz := hh (swapAxes z)
    rw [swapAxes_swapAxes] at hz
    fin_cases i <;> fin_cases j <;> simp [scalarCoef, EdgeCoef.swap, hz]
  have hs₁ z i j : scalarCoef f (-z) j i = scalarCoef f z i j := by
    simp [scalarCoef, hs, eq_comm (a := i)]
  have hs₂ z i j : scalarCoef g (-z) j i = scalarCoef g z i j := by
    simp [scalarCoef, hs', eq_comm (a := i)]
  have h := positiveRoot_swap ha (by positivity : 0 < 2 * B) hγ hb
    (by simpa only [h0] using scalarCoef_dist hf)
    (by simpa only [h0] using scalarCoef_dist hg) hRf hRg
    hs₁ hs₂ (scalar_coercive hp) (scalar_coercive hp') he
  rw [scalarRoot_coef, scalarRoot_coef] at h
  intro z
  have he' := congrFun (congrFun (congrFun h (swapAxes z)) 0) 0
  simpa [scalarCoef, EdgeCoef.swap, swapAxes_swapAxes] using he'

end SigmaModel.ObsIsometry
