module

public import SigmaModel.Statements.Drift.Microscopic
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
public import SigmaModel.Proofs.Bg.Lattice.Green.TorusGreen
import Mathlib.Tactic.Ring

/-! # DriftMicroscopicMoments, L2513–2535

Compute the Gaussian moments by polynomial integration by parts, then sum over the torus.
-/

public section

open Finset Matrix MeasureTheory MvPolynomial

namespace SigmaModel

noncomputable section

namespace DriftMicroscopicMoments

private abbrev Poly (T : Type*) (d : ℕ) := MvPolynomial (T × Fin d) ℝ

variable {T : Type*} [Fintype T] [DecidableEq T] {d : ℕ}

private def componentCov (K : Matrix T T ℝ) (d : ℕ) : Matrix (T × Fin d) (T × Fin d) ℝ :=
  fun x y => if x.2 = y.2 then K x.1 y.1 else 0

omit [DecidableEq T] in
private theorem componentCov_posSemidef {K : Matrix T T ℝ} (hK : K.PosSemidef) :
    (componentCov K d).PosSemidef := by
  classical
  convert hK.kronecker (Matrix.PosSemidef.one (n := Fin d) (R := ℝ)) using 1
  ext ⟨x, a⟩ ⟨y, b⟩
  simp [componentCov, Matrix.one_apply, mul_ite]

private def expect (S : Matrix (T × Fin d) (T × Fin d) ℝ) : Poly T d →ₗ[ℝ] ℝ where
  toFun p := ∫ z, p.eval z ∂Bg.gaussianCoords 0 S
  map_add' p q := by
    simp only [eval_add]
    exact integral_add (Bg.WickStep.integrableEval S p) (Bg.WickStep.integrableEval S q)
  map_smul' c p := by
    simp [MvPolynomial.smul_eq_C_mul, integral_const_mul]

private theorem expect_one (S : Matrix (T × Fin d) (T × Fin d) ℝ) : expect S 1 = 1 := by
  change (∫ z, (1 : Poly T d).eval z ∂Bg.gaussianCoords 0 S) = 1
  simp

private theorem expect_C_mul (S : Matrix (T × Fin d) (T × Fin d) ℝ)
    (c : ℝ) (p : Poly T d) : expect S (C c * p) = c * expect S p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private def weightedDerivative (K : Matrix T T ℝ) (x : T) (a : Fin d) :
    Derivation ℝ (Poly T d) (Poly T d) :=
  ∑ y, K x y • pderiv (y, a)

omit [DecidableEq T] in
private theorem weightedDerivative_apply (K : Matrix T T ℝ) (x : T) (a : Fin d)
    (p : Poly T d) :
    weightedDerivative K x a p = ∑ y, K x y • pderiv (y, a) p := by
  rw [weightedDerivative, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap]
  simp only [LinearMap.sum_apply, Derivation.coeFn_coe, Derivation.smul_apply]

private theorem weightedDerivative_X (K : Matrix T T ℝ) (x : T) (a : Fin d) (y : T)
    (b : Fin d) : weightedDerivative K x a (X (y, b)) = if a = b then C (K x y) else 0 := by
  by_cases h : a = b
  · subst b
    simp [weightedDerivative_apply, pderiv_X, Pi.single_apply, smul_ite,
      ← Algebra.algebraMap_eq_smul_one]
  · simp [weightedDerivative_apply, pderiv_X, h, Ne.symm h]

private theorem expect_X_mul (K : Matrix T T ℝ) (hK : K.PosSemidef)
    (x : T) (a : Fin d) (p : Poly T d) :
    expect (componentCov K d) (X (x, a) * p) =
      expect (componentCov K d) (weightedDerivative K x a p) := by
  let S := componentCov K d
  have h := (Bg.WickStep.proof S (x, a) p (componentCov_posSemidef hK)).2
  change expect S (X (x, a) * p) = _
  rw [weightedDerivative_apply, map_sum]
  simp only [map_smul, smul_eq_mul]
  change (∫ z, (X (x, a) * p).eval z ∂Bg.gaussianCoords 0 S) = _
  simp only [eval_mul, eval_X]
  rw [h, Fintype.sum_prod_type]
  simp only [S, componentCov, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rfl

private def dot (x y : T) : Poly T d := ∑ a : Fin d, X (x, a) * X (y, a)

private abbrev radius (x : T) : Poly T d := dot x x

private theorem weightedDerivative_radius (K : Matrix T T ℝ) (x : T) (a : Fin d) (y : T) :
    weightedDerivative K x a (radius y) = C (2 * K x y) * X (y, a) := by
  simp only [radius, dot, map_sum, Derivation.leibniz, smul_eq_mul, weightedDerivative_X]
  simp only [mul_ite, mul_zero, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, map_mul,
    map_ofNat]
  ring

private theorem expect_dot_mul (K : Matrix T T ℝ) (hK : K.PosSemidef)
    (x y : T) (p : Poly T d) :
    expect (componentCov K d) (dot x y * p) =
      d * K x y * expect (componentCov K d) p +
        expect (componentCov K d) (∑ a : Fin d, X (y, a) * weightedDerivative K x a p) := by
  simp only [dot, sum_mul, mul_assoc, map_sum, expect_X_mul K hK, Derivation.leibniz,
    smul_eq_mul, weightedDerivative_X, ite_true, map_add, sum_add_distrib]
  simp_rw [mul_comm p (C (K x y)), expect_C_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

private theorem expect_dot (K : Matrix T T ℝ) (hK : K.PosSemidef) (x y : T) :
    expect (componentCov K d) (dot x y) = d * K x y := by
  simpa [expect_one, Derivation.map_one_eq_zero] using
    (expect_dot_mul K hK x y (1 : Poly T d))


private theorem sum_weightedDerivative_radius (K : Matrix T T ℝ) (x y t : T) :
    (∑ a : Fin d, X (y, a) * weightedDerivative K x a (radius t)) =
      C (2 * K x t) * dot y t := by
  conv_rhs => rw [dot, mul_sum]
  exact sum_congr rfl fun a _ => by rw [weightedDerivative_radius]; ring

private theorem expect_dot_radius (K : Matrix T T ℝ) (hK : K.PosSemidef) (x y t : T) :
    expect (componentCov K d) (dot x y * radius t) =
      (d : ℝ) ^ 2 * K x y * K t t + 2 * d * K x t * K y t := by
  rw [expect_dot_mul K hK, sum_weightedDerivative_radius, expect_C_mul,
    expect_dot K hK, expect_dot K hK]
  ring

private theorem expect_radius_radius_radius (K : Matrix T T ℝ) (hK : K.PosSemidef)
    (x y : T) (G : ℝ) (hx : K x x = G) (hy : K y y = G) :
    expect (componentCov K d) (radius x * (radius x * radius y)) =
      d * (d + 2) * G * ((d : ℝ) * G ^ 2 + 4 * K x y ^ 2) := by
  have he : (∑ a : Fin d, X (x, a) * weightedDerivative K x a (radius x * radius y)) =
      radius x * (C (2 * K x y) * dot x y) + radius y * (C (2 * K x x) * radius x) := by
    rw [← sum_weightedDerivative_radius (d := d) K x x y,
      ← sum_weightedDerivative_radius (d := d) K x x x]
    simp only [mul_sum, ← sum_add_distrib, Derivation.leibniz, smul_eq_mul]
    exact sum_congr rfl fun a _ => by ring
  rw [expect_dot_mul K hK, he, map_add]
  rw [show radius x * (C (2 * K x y) * dot x y) =
      C (2 * K x y) * (dot x y * radius x) by ring,
    show radius y * (C (2 * K x x) * radius x) =
      C (2 * K x x) * (dot x x * radius y) by ring]
  have hxy : K y x = K x y := hK.isHermitian.isSymm.apply _ _
  simp only [expect_C_mul, expect_dot_radius K hK, hx, hy, hxy]
  ring

private theorem expect_bond_sq (K : Matrix T T ℝ) (hK : K.PosSemidef) (x y : T)
    (G : ℝ) (hx : K x x = G) (hy : K y y = G) :
    expect (componentCov K d) ((radius x - radius y) ^ 2) =
      4 * d * (G ^ 2 - K x y ^ 2) := by
  rw [show ((radius x - radius y : Poly T d) ^ 2) =
    dot x x * radius x - C 2 * (dot x x * radius y) + dot y y * radius y by
      change ((dot x x - dot y y : Poly T d) ^ 2) = _
      rw [map_ofNat]
      ring]
  simp only [map_add, map_sub, expect_C_mul, expect_dot_radius K hK, hx, hy]
  ring

private theorem expect_bond_cubic (K : Matrix T T ℝ) (hK : K.PosSemidef) (x y : T)
    (G : ℝ) (hx : K x x = G) (hy : K y y = G) :
    expect (componentCov K d) ((radius x - radius y) ^ 2 * (radius x + radius y)) =
      8 * d * (d + 2) * G * (G ^ 2 - K x y ^ 2) := by
  have hxy : K y x = K x y := hK.isHermitian.isSymm.apply _ _
  rw [show ((radius x - radius y : Poly T d) ^ 2 * (radius x + radius y)) =
      radius x * (radius x * radius x) - radius x * (radius x * radius y) -
        radius y * (radius y * radius x) + radius y * (radius y * radius y) by ring]
  rw [map_add, map_sub, map_sub,
    expect_radius_radius_radius K hK x x G hx hx, expect_radius_radius_radius K hK x y G hx hy,
    expect_radius_radius_radius K hK y x G hy hx, expect_radius_radius_radius K hK y y G hy hy,
    hxy, hx, hy]
  ring

omit [Fintype T] [DecidableEq T] in
private theorem eval_radius (x : T) (z : T × Fin d → ℝ) :
    (radius x).eval z = ∑ a, z (x, a) ^ 2 := by
  simp [radius, dot, pow_two]

private theorem expect_sum_radius_sq (K : Matrix T T ℝ) (hK : K.PosSemidef)
    (G : ℝ) (hdiag : ∀ x, K x x = G) :
    expect (componentCov K d) ((∑ x : T, radius x) ^ 2) =
      (Fintype.card T : ℝ) ^ 2 * (d : ℝ) ^ 2 * G ^ 2 + 2 * d * (∑ x, ∑ y, K x y ^ 2) := by
  have h (x y : T) :
      expect (componentCov K d) (radius x * radius y) =
        (d : ℝ) ^ 2 * G ^ 2 + 2 * d * K x y ^ 2 := by
    simp only [expect_dot_radius K hK, hdiag]
    ring
  rw [pow_two, sum_mul_sum]
  simp only [map_sum, h, sum_add_distrib]
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  ring

private theorem green_double_sum (s : ℕ) [NeZero s] :
    (∑ x : Site s s, ∑ y : Site s s, Bg.torusGreen (y - x) ^ 2) =
      ((s : ℝ) ^ 2) ^ 2 * driftGreenMeanSq s := by
  have h (x : Site s s) : (∑ y : Site s s, Bg.torusGreen (y - x) ^ 2) =
      ∑ y : Site s s, Bg.torusGreen y ^ 2 :=
    (Equiv.subRight x).sum_comp (fun y => Bg.torusGreen y ^ 2)
  have hv : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Bg.TorusGreenLemmas.site_card,
    driftGreenMeanSq]
  field_simp

end DriftMicroscopicMoments

open DriftMicroscopicMoments in
theorem DriftMicroscopicMoments.proof : DriftMicroscopicMoments.Stmt := by
  intro d s _ _ hs
  dsimp only
  let K : Matrix (Site s s) (Site s s) ℝ := fun x y => Bg.torusGreen (y - x)
  let G := Bg.torusGreen (0 : Site s s)
  let F := driftGreenMeanSq s
  let v := (s : ℝ) ^ 2
  let r := driftEdgeVariance s
  let E := expect (componentCov K d)
  let R : Site s s → Poly (Site s s) d := radius
  let U := ∑ x, R x
  let V := ∑ x, R x ^ 2
  let B₂ := ∑ x, ∑ i : Fin 2, (R x - R (x + step s s i)) ^ 2
  let B₃ := ∑ x, ∑ i : Fin 2, (R x - R (x + step s s i)) ^ 2 * (R x + R (x + step s s i))
  obtain ⟨_, _, _, hK, _, _, _, _, _, _, _, _, _, _, hedge⟩ :=
    Bg.TorusGreen.proof s s hs hs
  have hdiag (x : Site s s) : K x x = G := by simp [K, G]
  have hstep (x : Site s s) (i : Fin 2) : K x (x + step s s i) = G - r / 2 := by
    have h := (hedge rfl).2 (i, true)
    rw [Bg.TorusGreenLemmas.reduce_signed] at h
    change Bg.torusGreen ((x + step s s i) - x) = G - r / 2
    rw [add_sub_cancel_left]
    norm_num [G, r, driftEdgeVariance, pow_two, div_div] at h ⊢
    exact h
  have hcard : (Fintype.card (Site s s) : ℝ) = v := by
    change (Fintype.card (Site s s) : ℝ) = (s : ℝ) ^ 2
    rw [Bg.TorusGreenLemmas.site_card, pow_two]
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hv : v ≠ 0 := pow_ne_zero _ hs0
  have hR (x : Site s s) : E (R x) = d * G := by
    change expect (componentCov K d) (dot x x) = _
    rw [expect_dot K hK, hdiag]
  have hR₂ (x : Site s s) : E (R x ^ 2) = d * (d + 2) * G ^ 2 := by
    change expect (componentCov K d) ((dot x x) ^ 2) = _
    rw [pow_two, expect_dot_radius K hK, hdiag]
    ring
  have hU : E U = v * (d * G) := by
    simp only [U, map_sum, hR, sum_const, card_univ, nsmul_eq_mul, hcard]
  have hV : E V = v * (d * (d + 2) * G ^ 2) := by
    simp only [V, map_sum, hR₂, sum_const, card_univ, nsmul_eq_mul, hcard]
  have hU₂ : E (U ^ 2) = v ^ 2 * (d : ℝ) ^ 2 * G ^ 2 + 2 * d * (v ^ 2 * F) := by
    simpa only [E, U, R, hcard, K, green_double_sum] using
      (expect_sum_radius_sq (d := d) K hK G hdiag)
  have hBond₂ (x : Site s s) (i : Fin 2) :
      E ((R x - R (x + step s s i)) ^ 2) = 4 * d * (G ^ 2 - (G - r / 2) ^ 2) := by
    dsimp only [E, R]
    rw [expect_bond_sq K hK x _ G (hdiag _) (hdiag _), hstep]
  have hBond₃ (x : Site s s) (i : Fin 2) :
      E ((R x - R (x + step s s i)) ^ 2 * (R x + R (x + step s s i))) =
        8 * d * (d + 2) * G * (G ^ 2 - (G - r / 2) ^ 2) := by
    dsimp only [E, R]
    rw [expect_bond_cubic K hK x _ G (hdiag _) (hdiag _), hstep]
  have hB₂ : E B₂ = 2 * v * (4 * d * (G ^ 2 - (G - r / 2) ^ 2)) := by
    simp only [B₂, map_sum, hBond₂, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcard, Nat.cast_ofNat]
    ring
  have hB₃ : E B₃ = 2 * v * (8 * d * (d + 2) * G * (G ^ 2 - (G - r / 2) ^ 2)) := by
    simp only [B₃, map_sum, hBond₃, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcard, Nat.cast_ofNat]
    ring
  constructor
  · calc
      driftMicroA d s = E (C ((1 - d / v) / 2) * U - C (1 / 8) * B₂) := by
        change (∫ z, driftMicroL₁ z ∂driftMicroscopicGaussian d s) =
          ∫ z, (C ((1 - d / v) / 2) * U - C (1 / 8) * B₂).eval z
            ∂driftMicroscopicGaussian d s
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          simp only [driftMicroL₁, v, U, B₂, R, map_sum, eval_sub, eval_mul, eval_C,
            eval_pow, eval_radius, driftRadiusSq]
          ring
      _ = d * v * r ^ 2 / 4 - (d : ℝ) * (d - 1) * G / 2 := by
        simp only [← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul, hU, hB₂]
        dsimp only [r, driftEdgeVariance, v]
        field_simp [hs0]
        ring
  · calc
      (∫ z, driftMicroL₂ z ∂driftMicroscopicGaussian d s) =
          E (C (1 / 4 - d / (8 * v)) * V - C (d / (8 * v ^ 2)) * U ^ 2 -
            C (1 / 16) * B₃) := by
        change (∫ z, driftMicroL₂ z ∂driftMicroscopicGaussian d s) =
          ∫ z, (C (1 / 4 - d / (8 * v)) * V - C (d / (8 * v ^ 2)) * U ^ 2 -
            C (1 / 16) * B₃).eval z ∂driftMicroscopicGaussian d s
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          simp only [driftMicroL₂, v, V, U, B₃, R, map_sum, eval_sub, eval_mul, eval_C,
            eval_pow, eval_add, eval_radius, driftRadiusSq]
          ring
      _ = d * (d + 2) * ((v / 4 - d / 8) * G ^ 2 - v * r * G ^ 2 + v * r ^ 2 * G / 4) -
          (d : ℝ) ^ 3 * G ^ 2 / 8 - (d : ℝ) ^ 2 * F / 4 := by
        rw [← smul_eq_C_mul V (1 / 4 - d / (8 * v))]
        simp only [← smul_eq_C_mul, map_sub, map_smul, smul_eq_mul, hV, hU₂, hB₃]
        field_simp [hv]
        ring

end

end SigmaModel
