module

public import SigmaModel.Proofs.Euclid.Gibbs.Convexity
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite weighted matrix estimates
P2:L2505, L2566, L3122–3125. Weighted coercivity implies a blockwise bound
for the solution of a finite linear system.
-/

public section

open Finset Matrix
open scoped Matrix

namespace SigmaModel.EuclidGibbs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

omit [DecidableEq ι] in
private theorem hilbert_norm_sq (u : EuclidCoords ι d) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (EuclidCoord ι d))‖ ^ 2 = ∑ c, u c ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

omit [Fintype ι] [DecidableEq ι] in
private theorem site_norm_sq (u : EuclidCoords ι d) (x : ι) :
    ‖euclidSite u x‖ ^ 2 = ∑ k, u (x,k) ^ 2 := by
  simp [euclidSite, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
private theorem site_norm_le (u : EuclidCoords ι d) (x : ι) :
    ‖euclidSite u x‖ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (EuclidCoord ι d))‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), site_norm_sq, hilbert_norm_sq,
    Fintype.sum_prod_type]
  exact single_le_sum (fun i _ => sum_nonneg fun k _ => sq_nonneg (u (i,k))) (mem_univ x)

omit [DecidableEq ι] in
/-- A coercive matrix is injective, hence surjective in the finite coordinate space. -/
theorem matrix_bijective
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) {m : ℝ} (hm : 0 < m)
    (hA : ∀ u : EuclidCoords ι d, m * (∑ c, u c ^ 2) ≤ ∑ c, u c * (A *ᵥ u) c) :
    Function.Bijective A.mulVecLin := by
  have hn (u : EuclidCoords ι d) (hu : A *ᵥ u = 0) : u = 0 := by
    have h := hA u
    simp [hu] at h
    have hs := (nonpos_of_mul_nonpos_right h hm)
    have hsq := (norm_sq_le_sum_sq u).trans hs
    have hn : ‖u‖ = 0 := by nlinarith
    exact norm_eq_zero.mp hn
  have hinj : Function.Injective A.mulVecLin := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hn
    change A.mulVecLin (u - v) = 0
    rw [map_sub, huv, sub_self]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [DecidableEq ι] in
theorem weighted_norm_bound
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) {m : ℝ} (hm : 0 < m)
    (w : ι → ℝ)
    (hA : ∀ v : EuclidCoords ι d, m * (∑ c, v c ^ 2) ≤
      ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * A c e * v e)
    (u f : EuclidCoords ι d) (hu : A *ᵥ u = f) :
    ‖(WithLp.toLp 2 (fun c => Real.exp (w c.1) * u c) :
        EuclideanSpace ℝ (EuclidCoord ι d))‖ ≤
      m⁻¹ * ‖(WithLp.toLp 2 (fun c => Real.exp (w c.1) * f c) :
        EuclideanSpace ℝ (EuclidCoord ι d))‖ := by
  let v : EuclidCoords ι d := fun c => Real.exp (w c.1) * u c
  let g : EuclidCoords ι d := fun c => Real.exp (w c.1) * f c
  let V : EuclideanSpace ℝ (EuclidCoord ι d) := WithLp.toLp 2 v
  let G : EuclideanSpace ℝ (EuclidCoord ι d) := WithLp.toLp 2 g
  have heq : ∑ c, ∑ e, Real.exp (w c.1 - w e.1) * v c * A c e * v e =
      ∑ c, v c * g c := by
    apply sum_congr rfl
    intro c _
    have hc := congrFun hu c
    change (∑ e, A c e * u e) = f c at hc
    rw [show g c = Real.exp (w c.1) * f c from rfl, ← hc, mul_sum, mul_sum]
    apply sum_congr rfl
    intro e _
    dsimp [v]
    rw [Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  have h := (hA v).trans_eq heq
  have hi : ∑ c, v c * g c = inner ℝ G V := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [V, G, dotProduct]
  rw [← hilbert_norm_sq v, hi] at h
  have hh := h.trans (real_inner_le_norm G V)
  change m * ‖V‖ ^ 2 ≤ ‖G‖ * ‖V‖ at hh
  change ‖V‖ ≤ m⁻¹ * ‖G‖
  by_cases hv : ‖V‖ = 0
  · rw [hv]
    positivity
  have hv' : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
  have hh' : (m * ‖V‖) * ‖V‖ ≤ ‖G‖ * ‖V‖ := by nlinarith
  have hle := le_of_mul_le_mul_right hh' hv'
  calc ‖V‖ ≤ ‖G‖ / m := (le_div_iff₀ hm).mpr (by linarith)
    _ = _ := by ring

private theorem weighted_site_bound [PseudoMetricSpace ι]
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    {m r : ℝ} (hm : 0 < m) (y : ι)
    (hA : ∀ v : EuclidCoords ι d, m * (∑ c, v c ^ 2) ≤
      ∑ c, ∑ e, Real.exp (r * dist c.1 y - r * dist e.1 y) * v c * A c e * v e)
    (u f : EuclidCoords ι d)
    (hu : A *ᵥ u = fun c => if c.1 = y then f c else 0) (x : ι) :
    ‖euclidSite u x‖ ≤ m⁻¹ * Real.exp (-r * dist x y) * ‖euclidSite f y‖ := by
  let w (c : ι) := r * dist c y
  let g : EuclidCoords ι d := fun c => if c.1 = y then f c else 0
  let U : EuclidCoords ι d := fun c => Real.exp (w c.1) * u c
  let F : EuclidCoords ι d := fun c => Real.exp (w c.1) * g c
  have h := weighted_norm_bound A hm w hA u g hu
  have hF : ‖(WithLp.toLp 2 F : EuclideanSpace ℝ (EuclidCoord ι d))‖ =
      ‖euclidSite f y‖ := by
    have hsq : ‖(WithLp.toLp 2 F : EuclideanSpace ℝ (EuclidCoord ι d))‖ ^ 2 =
        ‖euclidSite f y‖ ^ 2 := by
      rw [hilbert_norm_sq, site_norm_sq, Fintype.sum_prod_type]
      rw [sum_eq_single y]
      · simp [F, g, w]
      · intro j _ hj
        simp [F, g, hj]
      · simp
    nlinarith [norm_nonneg (WithLp.toLp 2 F : EuclideanSpace ℝ (EuclidCoord ι d)),
      norm_nonneg (euclidSite f y)]
  have hU : euclidSite U x = Real.exp (w x) • euclidSite u x := by
    rfl
  have hs := (site_norm_le U x).trans h
  change ‖euclidSite U x‖ ≤ m⁻¹ *
    ‖(WithLp.toLp 2 F : EuclideanSpace ℝ (EuclidCoord ι d))‖ at hs
  rw [hU, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), hF] at hs
  have he := (le_div_iff₀ (Real.exp_pos (w x))).2 (by linarith :
    ‖euclidSite u x‖ * Real.exp (w x) ≤ m⁻¹ * ‖euclidSite f y‖)
  calc
    _ ≤ m⁻¹ * ‖euclidSite f y‖ / Real.exp (w x) := he
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg]; dsimp [w]; ring_nf

theorem matrix_displacement [PseudoMetricSpace ι]
    (A : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    {m r : ℝ} (hm : 0 < m)
    (hA : ∀ u : EuclidCoords ι d, m * (∑ c, u c ^ 2) ≤ ∑ c, u c * (A *ᵥ u) c)
    (hAw : ∀ y (v : EuclidCoords ι d), m * (∑ c, v c ^ 2) ≤
      ∑ c, ∑ e, Real.exp (r * dist c.1 y - r * dist e.1 y) * v c * A c e * v e)
    (u f : EuclidCoords ι d) (hu : A *ᵥ u = f) (x : ι) :
    ‖euclidSite u x‖ ≤ ∑ y, m⁻¹ * Real.exp (-r * dist x y) * ‖euclidSite f y‖ := by
  classical
  have hbij := matrix_bijective A hm hA
  choose V hV using fun y : ι => hbij.2 (fun c => if c.1 = y then f c else 0)
  have hsum : ∑ y, V y = u := by
    apply hbij.1
    rw [map_sum]
    simp_rw [hV]
    rw [Matrix.mulVecLin_apply, hu]
    ext c
    simp [Finset.sum_apply]
  have hs : euclidSite u x = ∑ y, euclidSite (V y) x := by
    rw [← hsum]
    ext k
    simp [euclidSite, Finset.sum_apply]
  rw [hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  exact weighted_site_bound A hm y (hAw y) (V y) f (hV y) x

end SigmaModel.EuclidGibbs
