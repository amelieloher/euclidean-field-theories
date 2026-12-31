module

public import SigmaModel.Proofs.Spin.Divergence.Projection
public import SigmaModel.Proofs.Lift.Pushforward.RotationDivergence

/-!
# Eliminating unused normal coordinates in the inverse divergence

L3293, L3302 and L3364. The inverse is constant under normal
translations, so projecting its values does not change the Euclidean trace.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace SigmaModel.SpinDivergence

open Bg LiftPushforward LiftFlatScore

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

def projectedCoords (e : Sph n) : (X × Fin n → ℝ) →L[ℝ] (X × Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => (EuclideanSpace.proj i.2).comp
    ((ambientProj e).comp (siteVector i.1))

omit [DecidableEq X] in
theorem projected_coords_apply (e : Sph n) (z : X × Fin n → ℝ) (x : X) (j : Fin n) :
    projectedCoords e z (x,j) = z (x,j) -
      inner ℝ (e : Amb n) (siteVector x z) * (e : Amb n) j := by
  simp [projectedCoords, ambientProj_apply, spinProj, siteVector_apply]

omit [DecidableEq X] in
private theorem zero_normal_fderiv (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (hu : Differentiable ℝ u) (a : X × Fin n → ℝ)
    (h : ∀ z (t : ℝ), u (z + t • a) = u z) (z : X × Fin n → ℝ) :
    fderiv ℝ u z a = 0 := by
  have ha : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
  have hd := (hu (z + (0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 ha
  simp only [zero_smul, add_zero] at hd
  change HasDerivAt (fun t => u (z + t • a)) _ 0 at hd
  simp_rw [h] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (u z))

/-- The trace of the projected inverse is its original trace, since the
derivative vanishes in each discarded normal direction. -/
theorem projected_trace (e : Sph n) (u : (X × Fin n → ℝ) → X × Fin n → ℝ)
    (hu : Differentiable ℝ u)
    (h : ∀ x z (t : ℝ), u (z + t • siteEmbed x (e : Amb n)) = u z)
    (z : X × Fin n → ℝ) :
    (∑ i, coordDeriv i (fun w => projectedCoords e (u w) i) z) =
      ∑ i, coordDeriv i (fun w => u w i) z := by
  let M := fderiv ℝ u z
  have hder (i : X × Fin n) :
      coordDeriv i (fun w => projectedCoords e (u w) i) z =
      projectedCoords e (M (Pi.single i 1)) i := by
    let L := (ContinuousLinearMap.proj i : (X × Fin n → ℝ) →L[ℝ] ℝ).comp (projectedCoords e)
    have hd := L.hasFDerivAt.comp z (hu z).hasFDerivAt
    change HasFDerivAt (fun w => projectedCoords e (u w) i) _ z at hd
    rw [coordDeriv,hd.fderiv]
    rfl
  have hder' (i : X × Fin n) :
      coordDeriv i (fun w => u w i) z = M (Pi.single i 1) i := by
    have hd := (ContinuousLinearMap.proj i : (X × Fin n → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
      (hu z).hasFDerivAt
    change HasFDerivAt (fun w => u w i) _ z at hd
    rw [coordDeriv,hd.fderiv]
    rfl
  simp_rw [hder,hder', Fintype.sum_prod_type, projected_coords_apply,
    Finset.sum_sub_distrib]
  have hnormal (x : X) :
      (∑ j : Fin n, inner ℝ (e : Amb n) (siteVector x (M (Pi.single (x,j) 1))) *
        (e : Amb n) j) = 0 := by
    let L := (innerSL ℝ (e : Amb n)).comp ((siteVector x).comp M)
    have he : (∑ j : Fin n, (e : Amb n) j • Pi.single (x,j) (1 : ℝ)) = siteEmbed x e := by
      funext ⟨y,k⟩
      by_cases hy : y = x
      · subst y
        simp [Finset.sum_apply, Pi.single_apply, siteEmbed, Prod.mk.injEq]
      · simp [Finset.sum_apply, siteEmbed, hy]
    calc
      _ = ∑ j : Fin n, L ((e : Amb n) j • Pi.single (x,j) (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [L, mul_comm]
      _ = L (siteEmbed x e) := by rw [← map_sum, he]
      _ = 0 := by
        have hzero := zero_normal_fderiv u hu _ (h x) z
        change inner ℝ (e : Amb n) (siteVector x (M (siteEmbed x e))) = 0
        rw [show M (siteEmbed x e) = 0 from hzero, map_zero, inner_zero_right]
  rw [Finset.sum_eq_zero (fun x _ => hnormal x), sub_zero]

omit [DecidableEq X] in
/-- Applying the projected inverse to a tangent linear score gives the
same scalar contraction. -/
theorem projected_score_pairing (e : Sph n) (s : X × Fin n → ℝ)
    (hs : ∀ x, inner ℝ (e : Amb n) (siteVector x s) = 0) (v : X × Fin n → ℝ) :
    (∑ i, s i * projectedCoords e v i) = ∑ i, s i * v i := by
  simp_rw [Fintype.sum_prod_type, projected_coords_apply, mul_sub, Finset.sum_sub_distrib]
  have hzero (x : X) : (∑ j : Fin n, s (x,j) *
      (inner ℝ (e : Amb n) (siteVector x v) * (e : Amb n) j)) = 0 := by
    have he : (∑ j : Fin n, s (x,j) * (e : Amb n) j) = 0 := by
      have h := hs x
      rw [PiLp.inner_apply] at h
      simpa [RCLike.inner_apply, siteVector_apply] using h
    simp_rw [mul_left_comm (s (x,_)), ← Finset.mul_sum, he, mul_zero]
  rw [Finset.sum_eq_zero (fun x _ => hzero x), sub_zero]

/-- Multiplication by the scalar cutoff yields the product rule for
the divergence, including its cutoff derivative. -/
theorem projected_cutoff_divergence (e : Sph n)
    (u : (X × Fin n → ℝ) → X × Fin n → ℝ) (hu : Differentiable ℝ u)
    (h : ∀ x z (t : ℝ), u (z + t • siteEmbed x (e : Amb n)) = u z)
    (s : (X × Fin n → ℝ) → X × Fin n → ℝ) (χ : (X × Fin n → ℝ) → ℝ)
    (hχ : Differentiable ℝ χ) (z : X × Fin n → ℝ)
    (hs : ∀ x, inner ℝ (e : Amb n) (siteVector x (s z)) = 0) :
    coordDiv s (fun w => χ w • projectedCoords e (u w)) z =
      χ z * coordDiv s u z - fderiv ℝ χ z (projectedCoords e (u z)) := by
  have hprod (i : X × Fin n) :
      coordDeriv i (fun w => (χ w • projectedCoords e (u w)) i) z =
        χ z * coordDeriv i (fun w => projectedCoords e (u w) i) z +
          projectedCoords e (u z) i * coordDeriv i χ z := by
    let L := (ContinuousLinearMap.proj i : (X × Fin n → ℝ) →L[ℝ] ℝ).comp (projectedCoords e)
    change coordDeriv i (fun w => χ w * L (u w)) z = _
    have hL : DifferentiableAt ℝ (fun w => L (u w)) z := L.differentiableAt.comp z (hu z)
    rw [coordDeriv, fderiv_fun_mul (hχ z) hL]
    simp only [_root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coordDeriv]
    rfl
  unfold coordDiv
  simp_rw [hprod, Pi.smul_apply, smul_eq_mul, mul_left_comm (s z _), sub_add_eq_sub_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, projected_score_pairing e (s z) hs,
    projected_trace e u hu h, ← mul_sub]
  rw [GaussianInverse.fderiv_eq_coord_sum]
  rw [Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end

end SigmaModel.SpinDivergence
