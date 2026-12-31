module

public import SigmaModel.Statements.Screen.Bracket
import SigmaModel.Proofs.Bg.Forms.Codifferential.Adjoint
import SigmaModel.Proofs.Bg.Forms.Mixed.SiteProjection
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# ScreenRotationWedgeDivergence

The two rotation scores and the equal-site term in the wedge divergence at L6029.
-/

public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel
namespace ScreenCommutators

open FormCalc Bg Bg.Codifferential

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev rotationEnd (A : Matrix (Fin n) (Fin n) ℝ) : Amb n →L[ℝ] Amb n :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A

private theorem rotationEnd_skew {A : Mat n} (hA : A.transpose = -A) :
    SpinSkew (rotationEnd A) := by
  have hs : star A = -A := by
    change A.conjTranspose = -A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hA]
  have h := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) A
  rw [hs, map_neg, ContinuousLinearMap.star_eq_adjoint] at h
  intro u v
  have he : ContinuousLinearMap.adjoint (rotationEnd A) = -rotationEnd A := h.symm
  rw [← ContinuousLinearMap.adjoint_inner_right, he]
  simp

private theorem rotationEnd_self {A : Mat n} (hA : A.transpose = -A) (u : Amb n) :
    ⟪u, rotationEnd A u⟫_ℝ = 0 := by
  linarith [rotationEnd_skew hA u u, real_inner_comm u (rotationEnd A u)]

private theorem plane_skew (i j : Fin n) : (planeGen i j).transpose = -planeGen i j := by
  simp [planeGen, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]

private abbrev velocity [DecidableEq ι] (x : ι) (A : Mat n) :
    (ι → Amb n) →L[ℝ] (ι → Amb n) := siteGenerator x (rotationEnd A)

private theorem velocity_apply [DecidableEq ι] (x z : ι) (A : Mat n) (u : ι → Amb n) :
    velocity x A u z = if z = x then rotationEnd A (u z) else 0 := by
  by_cases h : z = x <;> simp [siteGenerator, ContinuousLinearMap.single_apply, h]

/-- The finite pair potential is smooth on the ambient product. -/
theorem pairPotential_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (pairPotential β c g) := by
  unfold pairPotential
  have hi (i : ι) := contDiff_apply (𝕜 := ℝ) (Amb n) (n := ↑(⊤ : ℕ∞)) i
  exact ((contDiff_const.mul (((ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    contDiff_const.mul ((hi i).inner ℝ (hi j))).div_const 2).add
      (ContDiff.sum fun i _ => contDiff_const.inner ℝ (hi i)))).neg)

omit [Fintype ι] in
/-- Continuity of a rotation field restricted to the product of spheres. -/
theorem rotField_continuous (A : Matrix (Fin n) (Fin n) ℝ) (x : ι) :
    Continuous (fun q : Config ι n => rotField A q x) :=
  (rotationEnd A).continuous.comp ((continuous_apply x).comp continuous_ambient)

private theorem wedge_array [DecidableEq ι] (x y : ι) (B C : Mat n)
    (q : Config ι n) (I : Idx ι n 2) :
    screenRotationWedge x y B C q I =
      coord (I 0).1 (I 0).2 (velocity x B (ambient q)) *
        coord (I 1).1 (I 1).2 (velocity y C (ambient q)) -
      coord (I 0).1 (I 0).2 (velocity y C (ambient q)) *
        coord (I 1).1 (I 1).2 (velocity x B (ambient q)) := by
  have h (z : ι) (A : Mat n) (b : ι × Fin n) :
      rotArr (𝕜 := ℝ) (fun i => if i = z then 1 else 0) (fun _ => A) q (fun _ => b) =
        coord b.1 b.2 (velocity z A (ambient q)) := by
    rw [coord_apply, velocity_apply]
    by_cases hz : b.1 = z
    · change (if b.1 = z then (1 : ℝ) else 0) *
        rotationEnd A (ambient q b.1) b.2 = _
      rw [ite_eq_left hz, ite_eq_left hz, one_mul]
    · change (if b.1 = z then (1 : ℝ) else 0) *
        rotationEnd A (ambient q b.1) b.2 = _
      rw [ite_eq_right hz, ite_eq_right hz, zero_mul]
      rfl
  simp only [screenRotationWedge, wedgeArr, wedgeCoeffs, h]
  ring

/-- Each rotation wedge has continuous coefficients on configuration space. -/
theorem rotationWedge_continuous [DecidableEq ι] (x y : ι)
    (B C : Matrix (Fin n) (Fin n) ℝ) (I : Idx ι n 2) :
    Continuous (fun q : Config ι n => screenRotationWedge x y B C q I) := by
  simp_rw [wedge_array]
  exact (((coord (I 0).1 (I 0).2).comp (velocity x B)).continuous.comp continuous_ambient |>.mul
    (((coord (I 1).1 (I 1).2).comp (velocity y C)).continuous.comp continuous_ambient)).sub
    ((((coord (I 0).1 (I 0).2).comp (velocity y C)).continuous.comp continuous_ambient).mul
      (((coord (I 1).1 (I 1).2).comp (velocity x B)).continuous.comp continuous_ambient))

/-- The score is continuous as a function on the ambient product. -/
theorem rotScore_continuous (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (f : ι → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (rotScore (𝕜 := ℝ) β c g f A) := by
  change Continuous (fun u : ι → Amb n => -(β * ((∑ x, ∑ y, c x y * (f x - f y) *
    ⟪rotationEnd A (u x), u y⟫_ℝ) / 2 + ∑ x, f x * ⟪rotationEnd A (u x), g x⟫_ℝ)))
  have h (x : ι) : Continuous (fun u : ι → Amb n => rotationEnd A (u x)) :=
    (rotationEnd A).continuous.comp (continuous_apply x)
  exact (continuous_const.mul (((continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => continuous_const.mul ((h x).inner
      (continuous_apply y))).div_const 2).add (continuous_finsetSum _ fun x _ =>
        continuous_const.mul ((h x).inner continuous_const)))).neg

private theorem pairPotential_line_deriv (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (u v : ι → Amb n) :
    HasDerivAt (fun t : ℝ => pairPotential β c g (u + t • v))
      (-(β * ((∑ i, ∑ j, c i j * (⟪v i, u j⟫_ℝ + ⟪u i, v j⟫_ℝ)) / 2 +
        ∑ i, ⟪g i, v i⟫_ℝ))) 0 := by
  let L (i : ι) (t : ℝ) := u i + t • v i
  have hL (i : ι) : HasDerivAt (L i) (v i) 0 := by
    simpa [L] using ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (u i)
  have h1 (i j : ι) : HasDerivAt (fun t => c i j * ⟪L i t, L j t⟫_ℝ)
      (c i j * (⟪v i, u j⟫_ℝ + ⟪u i, v j⟫_ℝ)) 0 := by
    simpa [L, add_comm] using ((hL i).inner ℝ (hL j)).const_mul (c i j)
  have h2 (i : ι) : HasDerivAt (fun t => ⟪g i, L i t⟫_ℝ) ⟪g i, v i⟫_ℝ 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (g i)).inner ℝ (hL i)
  have h3 := HasDerivAt.fun_sum (u := (univ : Finset ι)) fun i _ =>
    HasDerivAt.fun_sum (u := (univ : Finset ι)) fun j _ => h1 i j
  have h4 := HasDerivAt.fun_sum (u := (univ : Finset ι)) fun i _ => h2 i
  exact (((h3.div_const 2).add h4).const_mul β).neg

private theorem pairPotential_deriv (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (u v : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u v =
      -(β * ((∑ i, ∑ j, c i j * (⟪v i, u j⟫_ℝ + ⟪u i, v j⟫_ℝ)) / 2 +
        ∑ i, ⟪g i, v i⟫_ℝ)) := by
  have hcurve : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hD := (pairPotential_smooth β c g).differentiable (by simp) u |>.hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => pairPotential β c g (u + t • v))
      (fderiv ℝ (pairPotential β c g) u v) 0 := by
    have h0 : u = u + (0 : ℝ) • v := by simp
    exact (h0 ▸ hD :
      HasFDerivAt (pairPotential β c g) (fderiv ℝ (pairPotential β c g) u) (u + (0 : ℝ) • v))
      |>.comp_hasDerivAt 0 hcurve
  exact h.unique (pairPotential_line_deriv β c g u v)

private theorem score_eq_deriv [DecidableEq ι] (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (x : ι) (A : Mat n) (ha : A.transpose = -A)
    (u : ι → Amb n) :
    fderiv ℝ (pairPotential β c g) u (velocity x A u) =
      rotScore (𝕜 := ℝ) β c g (fun i => if i = x then 1 else 0) A u := by
  let f (i : ι) : ℝ := if i = x then 1 else 0
  have hv (i : ι) : velocity x A u i = f i • rotationEnd A (u i) := by
    rw [velocity_apply]
    split_ifs <;> simp_all [f]
  rw [pairPotential_deriv]
  change _ = -(β * ((∑ i, ∑ j, c i j * (f i - f j) *
    ⟪rotationEnd A (u i), u j⟫_ℝ) / 2 + ∑ i, f i * ⟪rotationEnd A (u i), g i⟫_ℝ))
  simp only [hv, real_inner_smul_left, real_inner_smul_right]
  have hs (i j : ι) :
      ⟪u i, rotationEnd A (u j)⟫_ℝ = -⟪rotationEnd A (u i), u j⟫_ℝ := by
    rw [rotationEnd_skew ha]
    ring
  have hb (i j : ι) :
      c i j * (f i * ⟪rotationEnd A (u i), u j⟫_ℝ +
        f j * ⟪u i, rotationEnd A (u j)⟫_ℝ) =
      c i j * (f i - f j) * ⟪rotationEnd A (u i), u j⟫_ℝ := by rw [hs]; ring
  simp_rw [hb, real_inner_comm (g _) (rotationEnd A _)]

private theorem rotation_frame_sum [DecidableEq ι] (q : Config ι n)
    (x : ι) (A : Mat n) (hA : A.transpose = -A) :
    (∑ b : ι × Fin n, coord b.1 b.2 (velocity x A (ambient q)) • frame q b) =
      velocity x A (ambient q) := by
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp_rw [coord_apply, velocity_apply, ite_true]
    rw [frame_sum, tang]
    change atSite x (rotationEnd A (ambient q x) -
      ⟪ambient q x, rotationEnd A (ambient q x)⟫_ℝ • ambient q x) = _
    rw [rotationEnd_self hA, zero_smul, sub_zero]
    funext z
    rw [Bg.MixedSmooth.siteInclusion_apply, velocity_apply]
    by_cases hz : z = x <;> simp [hz]
  · intro z _ hz
    simp [coord_apply, velocity_apply, hz]
  · simp

private theorem rotation_coord_trace (A : Mat n) (hA : A.transpose = -A) (v : Amb n) :
    (∑ i, rotationEnd A (tang v (basisVec i)) i) = 0 := by
  have hd (i : Fin n) : rotationEnd A (basisVec i) i = 0 := by
    have h := rotationEnd_self hA (basisVec i)
    rwa [real_inner_comm, Bg.FormClasses.inner_basisVec] at h
  simp only [tang, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hd, zero_sub,
    sum_neg_distrib, Bg.FormClasses.inner_basisVec, smul_eq_mul]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, neg_eq_zero]
    using rotationEnd_self hA v

private theorem rotation_trace [DecidableEq ι] (q : Config ι n)
    (x : ι) (A : Mat n) (hA : A.transpose = -A) :
    (∑ b : ι × Fin n, coord b.1 b.2 (velocity x A (frame q b))) = 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp only [coord_apply, velocity_apply, ite_true]
    have h (i : Fin n) : frame q (x, i) x = tang (q x) (basisVec i) := by
      simp [frame, ambFrame, ambient]
    simp_rw [h]
    exact rotation_coord_trace A hA (q x)
  · intro z _ hz
    simp [coord_apply, velocity_apply, hz]
  · simp

private abbrev Coord (ι : Type) (n : ℕ) := ι × Fin n

private abbrev siteCoord (V : (ι → Amb n) →L[ℝ] (ι → Amb n)) (b : Coord ι n) :=
  (coord b.1 b.2).comp V

private def ambientWedge (X Y : (ι → Amb n) →L[ℝ] (ι → Amb n)) (I : Idx ι n 2)
    (u : ι → Amb n) : ℝ :=
  siteCoord X (I 0) u * siteCoord Y (I 1) u - siteCoord Y (I 0) u * siteCoord X (I 1) u

private theorem ambientWedge_smooth (X Y : (ι → Amb n) →L[ℝ] (ι → Amb n))
    (I : Idx ι n 2) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (ambientWedge X Y I) :=
  ((siteCoord X (I 0)).contDiff.mul (siteCoord Y (I 1)).contDiff).sub
    ((siteCoord Y (I 0)).contDiff.mul (siteCoord X (I 1)).contDiff)

private theorem wedge_fibre [DecidableEq ι] (x y : ι) (B C : Mat n)
    (hB : B.transpose = -B) (hC : C.transpose = -C) (q : Config ι n) :
    arr (fun I => ambientWedge (velocity x B) (velocity y C) I (ambient q)) ∈ fibre ℝ q 2 := by
  classical
  let X := velocity x B
  let Y := velocity y C
  have hrad (z x : ι) (A : Mat n) (hA : A.transpose = -A) :
      (∑ i, (q z : Amb n) i * siteCoord (velocity x A) (z, i) (ambient q)) = 0 := by
    simp only [siteCoord, ContinuousLinearMap.comp_apply, coord_apply, velocity_apply]
    by_cases hz : z = x
    · simp only [hz, ite_true]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, ambient]
        using rotationEnd_self hA (q x : Amb n)
    · simp [hz]
  constructor
  · intro I k l hkl
    fin_cases k <;> fin_cases l
    all_goals first | contradiction | (norm_num [arr, ambientWedge, Function.comp_def]; ring)
  · intro I k z
    have hx := hrad z x B hB
    have hy := hrad z y C hC
    let a : ℝ := (Real.sqrt (2 : ℕ).factorial)⁻¹
    change (∑ i, (q z : Amb n) i *
      (a * ambientWedge X Y (Function.update I k (z, i)) (ambient q))) = 0
    fin_cases k
    · have he (i : Fin n) :
          (q z : Amb n) i * (a * ambientWedge X Y (Function.update I 0 (z, i)) (ambient q)) =
          (a * siteCoord Y (I 1) (ambient q)) *
            ((q z : Amb n) i * siteCoord X (z, i) (ambient q)) -
          (a * siteCoord X (I 1) (ambient q)) *
            ((q z : Amb n) i * siteCoord Y (z, i) (ambient q)) := by
        simp only [ambientWedge, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        ring
      change (∑ i, (q z : Amb n) i *
        (a * ambientWedge X Y (Function.update I 0 (z, i)) (ambient q))) = 0
      rw [sum_congr rfl (fun i _ => he i)]
      simp only [sum_sub_distrib, ← mul_sum, X, Y, hx, hy, mul_zero, sub_self]
    · have he (i : Fin n) :
          (q z : Amb n) i * (a * ambientWedge X Y (Function.update I 1 (z, i)) (ambient q)) =
          (a * siteCoord X (I 0) (ambient q)) *
            ((q z : Amb n) i * siteCoord Y (z, i) (ambient q)) -
          (a * siteCoord Y (I 0) (ambient q)) *
            ((q z : Amb n) i * siteCoord X (z, i) (ambient q)) := by
        simp only [ambientWedge, Function.update_self, Function.update_of_ne (Fin.zero_ne_one)]
        ring
      change (∑ i, (q z : Amb n) i *
        (a * ambientWedge X Y (Function.update I 1 (z, i)) (ambient q))) = 0
      rw [sum_congr rfl (fun i _ => he i)]
      simp only [sum_sub_distrib, ← mul_sum, X, Y, hx, hy, mul_zero, sub_self]

private theorem ambientWedge_deriv (X Y : (ι → Amb n) →L[ℝ] (ι → Amb n)) (I : Idx ι n 2)
    (u v : ι → Amb n) :
    fderiv ℝ (ambientWedge X Y I) u v =
      (siteCoord X (I 0) v * siteCoord Y (I 1) u +
        siteCoord X (I 0) u * siteCoord Y (I 1) v) -
      (siteCoord Y (I 0) v * siteCoord X (I 1) u +
        siteCoord Y (I 0) u * siteCoord X (I 1) v) := by
  have h (V : (ι → Amb n) →L[ℝ] (ι → Amb n)) (b : Coord ι n) :=
    (siteCoord V b).hasFDerivAt (x := u)
  have hd := (((h X (I 0)).mul (h Y (I 1))).sub ((h Y (I 0)).mul (h X (I 1)))).fderiv
  have he : fderiv ℝ (ambientWedge X Y I) u = _ := hd
  rw [he]
  simp only [_root_.sub_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

private theorem sum_coord_frame (q : Config ι n) (V : (ι → Amb n) →L[ℝ] (ι → Amb n))
    (hV : (∑ b : Coord ι n, siteCoord V b (ambient q) • frame q b) = V (ambient q))
    (L : (ι → Amb n) →L[ℝ] ℝ) :
    (∑ b : Coord ι n, siteCoord V b (ambient q) * L (frame q b)) = L (V (ambient q)) := by
  rw [← hV, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem contract_potential (q : Config ι n) (X Y : (ι → Amb n) →L[ℝ] (ι → Amb n))
    (hX : (∑ b : Coord ι n, siteCoord X b (ambient q) • frame q b) = X (ambient q))
    (hY : (∑ b : Coord ι n, siteCoord Y b (ambient q) • frame q b) = Y (ambient q))
    (L : (ι → Amb n) →L[ℝ] ℝ) (I : Idx ι n 1) :
    (∑ b : Coord ι n, L (frame q b) * ambientWedge X Y (Fin.cons b I) (ambient q)) =
      L (X (ambient q)) * siteCoord Y (I 0) (ambient q) -
      L (Y (ambient q)) * siteCoord X (I 0) (ambient q) := by
  simp only [ambientWedge, Fin.cons_zero, Fin.cons_one, mul_sub, sum_sub_distrib, ← mul_assoc,
    ← sum_mul]
  simp_rw [mul_comm (L (frame q _)), sum_coord_frame q X hX, sum_coord_frame q Y hY]

private theorem contract_deriv (q : Config ι n) (X Y : (ι → Amb n) →L[ℝ] (ι → Amb n))
    (hX : (∑ b : Coord ι n, siteCoord X b (ambient q) • frame q b) = X (ambient q))
    (hY : (∑ b : Coord ι n, siteCoord Y b (ambient q) • frame q b) = Y (ambient q))
    (tX : (∑ b : Coord ι n, siteCoord X b (frame q b)) = 0)
    (tY : (∑ b : Coord ι n, siteCoord Y b (frame q b)) = 0)
    (I : Idx ι n 1) :
    (∑ b : Coord ι n, fderiv ℝ (ambientWedge X Y (Fin.cons b I)) (ambient q) (frame q b)) =
      siteCoord Y (I 0) (X (ambient q)) - siteCoord X (I 0) (Y (ambient q)) := by
  simp only [ambientWedge_deriv, Fin.cons_zero, Fin.cons_one, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, tX, tY, zero_mul, zero_add, sum_coord_frame q X hX, sum_coord_frame q Y hY]

private theorem velocity_comm [DecidableEq ι] (x y z : ι) (B C : Mat n) (u : ι → Amb n) :
    velocity x B (velocity y C u) z - velocity y C (velocity x B u) z =
      if x = y ∧ z = x then rotationEnd (screenComm B C) (u z) else 0 := by
  by_cases hxy : x = y
  · subst y
    by_cases hz : z = x
    · simp [velocity_apply, hz, screenComm, map_sub, map_mul]
    · simp [velocity_apply, hz]
  · by_cases hx : z = x <;> by_cases hy : z = y <;>
      simp_all [velocity_apply]

private theorem wedge_codiff [DecidableEq ι] (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (x y : ι) (B C : Mat n) (hB : B.transpose = -B) (hC : C.transpose = -C)
    (a : Smooth ℝ ι n 2) (ha : ∀ q I, a.val q I = screenRotationWedge x y B C q I)
    (q : Config ι n) (I : Idx ι n 1) :
    let S := fun z A => rotScore (𝕜 := ℝ) β c g (fun i => if i = z then 1 else 0) A (ambient q)
    a.codiff (pairPotential β c g) (fun _ => 1) q I =
      oneArr (fun z i =>
        ((if z = y then S x B • rotField C q z else 0) -
          (if z = x then S y C • rotField B q z else 0) +
          (if x = y ∧ z = x then rotField (screenComm B C) q z else 0)) i) I := by
  let X := velocity x B
  let Y := velocity y C
  let L := fderiv ℝ (pairPotential β c g) (ambient q)
  have hv (q' : Config ι n) (J : Idx ι n 2) :
      a.coeff J (ambient q') = ambientWedge X Y J (ambient q') :=
    (ha q' J).trans (wedge_array x y B C q' J)
  have hd (b : Coord ι n) :
      fderiv ℝ (a.coeff (Fin.cons b I)) (ambient q) (frame q b) =
        fderiv ℝ (ambientWedge X Y (Fin.cons b I)) (ambient q) (frame q b) := by
    let J : Idx ι n 2 := Fin.cons b I
    have hzero : ∀ q' : Config ι n, (a.coeff J - ambientWedge X Y J) (ambient q') = 0 :=
      fun q' => sub_eq_zero.mpr (hv q' J)
    have h1 := (smooth_coeff a J).differentiable (by simp) (ambient q)
    have h2 := (ambientWedge_smooth X Y J).differentiable (by simp) (ambient q)
    have h := fderiv_frame_eq_zero hzero q b (h1.sub h2)
    rwa [fderiv_sub h1 h2, _root_.sub_apply, sub_eq_zero] at h
  simp only [Smooth.codiff, RCLike.ofReal_real_eq_id, id_eq, one_mul, Smooth.val, hv, hd,
    sum_sub_distrib]
  change (∑ b : Coord ι n, L (frame q b) * ambientWedge X Y (Fin.cons b I) (ambient q)) -
    (∑ b : Coord ι n, fderiv ℝ (ambientWedge X Y (Fin.cons b I)) (ambient q) (frame q b)) = _
  have hX := rotation_frame_sum q x B hB
  have hY := rotation_frame_sum q y C hC
  rw [contract_potential q X Y hX hY, contract_deriv q X Y hX hY
    (rotation_trace q x B hB) (rotation_trace q y C hC)]
  dsimp only [X, Y, L, oneArr, siteCoord, ContinuousLinearMap.comp_apply]
  rw [score_eq_deriv β c g x B hB, score_eq_deriv β c g y C hC]
  simp only [coord_apply]
  have hh := congrArg (fun v : Amb n => v (I 0).2) (velocity_comm x y (I 0).1 B C (ambient q))
  simp only [PiLp.sub_apply] at hh
  simp only [PiLp.add_apply, PiLp.sub_apply]
  rw [← show _ = (if x = y ∧ (I 0).1 = x then
    rotField (screenComm B C) q (I 0).1 else 0) (I 0).2 from hh]
  simp only [velocity_apply, rotField, ambient]
  split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul]
  ring

end
end ScreenCommutators

open ScreenCommutators FormCalc

theorem ScreenRotationWedgeDivergence.proof : ScreenRotationWedgeDivergence.Stmt := by
  classical
  intro ι _ _ n β c g _ _ x y b b' _ _
  let B := planeGen b.1 b.2
  let C := planeGen b'.1 b'.2
  have hB := plane_skew b.1 b.2
  have hC := plane_skew b'.1 b'.2
  let W := ambientWedge (velocity x B) (velocity y C)
  obtain ⟨a, ha⟩ := Bg.SmoothFormOfArray.proof ℝ ι n 2 W
    (ambientWedge_smooth _ _) (wedge_fibre x y B C hB hC)
  have hval : a.val = screenRotationWedge x y B C := by
    funext q I
    exact (ha q I).trans (wedge_array x y B C q I).symm
  have h := (Bg.SmoothFormCodiff.proof ℝ ι n 1 _ (pairPotential_smooth β c g) (fun _ => 1) a).2
  rw [hval] at h
  convert h using 1
  unfold oneCls
  congr 1
  funext q I
  exact (wedge_codiff β c g x y B C hB hC a (congrFun₂ hval) q I).symm

end SigmaModel
