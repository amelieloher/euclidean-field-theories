module

public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame
import all SigmaModel.Proofs.Bg.Forms.Codifferential.Frame

/-!
# The scalar Laplacian on spin monomials

The finite-product area generator from L213–L226 has a triangular action on ambient
coordinate monomials. Each off-diagonal term removes two factors at a site.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace SigmaModel.Bg.FiniteGap

open FormCalc Codifferential

noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- A natural-number tag allows a coordinate to occur more than once. -/
abbrev Slot (ι : Type) (n : ℕ) := ℕ × (ι × Fin n)

def slotCoord (a : Slot ι n) := coord a.2.1 a.2.2

/-- A finite product of ambient spin coordinates. -/
def monomial (s : Finset (Slot ι n)) (u : ι → Amb n) : ℝ :=
  ∏ a ∈ s, slotCoord a u

theorem monomial_smooth (s : Finset (Slot ι n)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (monomial s) :=
  contDiff_prod fun a _ => (slotCoord a).contDiff

omit [Fintype ι] in
theorem monomial_insert [DecidableEq ι] {s : Finset (Slot ι n)} {a : Slot ι n}
    (ha : a ∉ s) (u : ι → Amb n) :
    monomial (insert a s) u = coord a.2.1 a.2.2 u * monomial s u :=
  prod_insert (f := fun b => slotCoord b u) ha

/-- A derivative in the ambient extension of the projected frame. -/
def frameDiff {𝕜 : Type} [RCLike 𝕜] (b : ι × Fin n) (F : (ι → Amb n) → 𝕜)
    (u : ι → Amb n) : 𝕜 :=
  fderiv ℝ F u (ambFrame u b)

/-- The nonnegative scalar Laplacian for unit speeds and product area. -/
def areaLaplacian {𝕜 : Type} [RCLike 𝕜] (F : (ι → Amb n) → 𝕜) (u : ι → Amb n) : 𝕜 :=
  -∑ b : ι × Fin n, frameDiff b (frameDiff b F) u

omit [Fintype ι] in
open Classical in
private theorem frameCoord (q : Config ι n) (x y : ι) (i j : Fin n) :
    coord x i (frame q (y, j)) =
      if x = y then (if i = j then 1 else 0) - (q y : Amb n) i * (q y : Amb n) j
      else 0 := by
  classical
  rw [coord_apply, frame, ambFrame_eq, coord_apply]
  by_cases h : x = y
  · subst y
    simp [atSite, ambient, basisVec, PiLp.single_apply, PiLp.sub_apply,
      PiLp.smul_apply, mul_comm]
  · simp [atSite, h]

omit [Fintype ι] in
private theorem sum_coord_frame (q : Config ι n) (x : ι) :
    (∑ j, coord x j (frame q (x, j))) = (n : ℝ) - 1 := by
  classical
  have hn := mem_sphere_zero_iff_norm.mp (q x).property
  have hs : ∑ j, (q x : Amb n) j ^ 2 = 1 := by
    have hsq : ‖(q x : Amb n)‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  simp [frameCoord, sum_sub_distrib, ← pow_two, hs]

private theorem sum_frame_drift (q : Config ι n) (x : ι) :
    (∑ j, fderiv ℝ (ambFrame · (x, j)) (ambient q) (frame q (x, j))) =
      -((n : ℝ) - 1) • atSite x (q x : Amb n) := by
  classical
  have hx (j : Fin n) : atSite x (frame q (x, j) x) = frame q (x, j) := by
    rw [show frame q (x, j) = atSite x (tang (q x) (basisVec j)) from rfl]
    simp [atSite]
  simp only [fderiv_ambFrame, hx, sum_sub_distrib]
  rw [sum_neg_distrib, ← sum_smul, sum_coord_frame]
  simp_rw [coord_apply, ambient]
  rw [radial_frame_sum, sub_zero, neg_smul]

private theorem sum_coord_twice (q : Config ι n) (a : Slot ι n) :
    (∑ b : ι × Fin n, frameDiff b (frameDiff b (slotCoord a)) (ambient q)) =
      -((n : ℝ) - 1) * slotCoord a (ambient q) := by
  classical
  have h (b : ι × Fin n) :
      frameDiff b (frameDiff b (slotCoord a)) (ambient q) =
        slotCoord a (fderiv ℝ (ambFrame · b) (ambient q) (frame q b)) := by
    have hh : frameDiff b (slotCoord a) = slotCoord a ∘ (ambFrame · b) := by
      funext z
      rw [frameDiff, ContinuousLinearMap.fderiv]
      rfl
    rw [frameDiff, hh, ((slotCoord a).hasFDerivAt.comp (ambient q)
      ((smooth_ambFrame b).differentiable (by simp) _).hasFDerivAt).fderiv]
    rfl
  rw [sum_congr rfl (fun b _ => h b), Fintype.sum_prod_type]
  have hh (x : ι) :
      (∑ j, slotCoord a (fderiv ℝ (ambFrame · (x, j)) (ambient q) (frame q (x, j)))) =
        -((n : ℝ) - 1) • slotCoord a (atSite x (q x)) := by
    rw [← map_sum (slotCoord a), sum_frame_drift, map_smul]
  simp_rw [hh]
  rw [sum_eq_single a.2.1]
  · simp [slotCoord, coord_apply, atSite, ambient, smul_eq_mul]
  · intro x _ hx
    simp [slotCoord, coord_apply, atSite, Pi.single_eq_of_ne hx.symm]
  · simp

open Classical in
private theorem sum_coord_cross (q : Config ι n) (a c : Slot ι n) :
    (∑ b : ι × Fin n, slotCoord a (frame q b) * slotCoord c (frame q b)) =
      (if a.2 = c.2 then 1 else 0) -
        if a.2.1 = c.2.1 then slotCoord a (ambient q) * slotCoord c (ambient q) else 0 := by
  classical
  rw [Fintype.sum_prod_type, sum_eq_single c.2.1]
  · have hs (j : Fin n) : slotCoord c (frame q (c.2.1, j)) =
        frame q (c.2.1, c.2.2) c.2.1 j := by
      rw [← coord_apply c.2.1 j (frame q (c.2.1, c.2.2)), slotCoord, frameCoord, frameCoord]
      simp [eq_comm, mul_comm]
    have h := congrArg (slotCoord a) (frame_project_sum q c.2.1 c.2.1 c.2.2)
    simp only [ite_true, map_sum, map_smul, smul_eq_mul] at h
    simp_rw [hs, mul_comm (slotCoord a _)]
    rw [h]
    rw [slotCoord, frameCoord]
    simp only [slotCoord, Prod.ext_iff, coord_apply, ambient]
    by_cases he : a.2.1 = c.2.1
    · simp [he, mul_comm]
    · simp [he]
  · intro x _ hx
    refine sum_eq_zero fun j _ => ?_
    simp [slotCoord, frameCoord, hx.symm]
  · simp

private theorem frameDiff_monomial [DecidableEq ι] (b : ι × Fin n) (s : Finset (Slot ι n)) :
    frameDiff b (monomial s) =
      fun u => ∑ a ∈ s, slotCoord a (ambFrame u b) * monomial (s.erase a) u := by
  funext u
  unfold frameDiff monomial
  rw [(HasFDerivAt.finsetProd (u := s) (fun a _ => (slotCoord a).hasFDerivAt)).fderiv]
  simp [mul_comm]

private theorem frameDiff_twice [DecidableEq ι] (b : ι × Fin n)
    (s : Finset (Slot ι n)) (u : ι → Amb n) :
    frameDiff b (frameDiff b (monomial s)) u =
      ∑ a ∈ s, (frameDiff b (frameDiff b (slotCoord a)) u * monomial (s.erase a) u +
        ∑ c ∈ s.erase a, (slotCoord a (ambFrame u b) * slotCoord c (ambFrame u b)) *
          monomial ((s.erase a).erase c) u) := by
  let X (a : Slot ι n) := fun z => slotCoord a (ambFrame z b)
  have hX (a : Slot ι n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (X a) :=
    (slotCoord a).contDiff.comp (smooth_ambFrame b)
  conv_lhs => rw [frameDiff_monomial, frameDiff]
  change (fderiv ℝ (fun z => ∑ a ∈ s, X a z * monomial (s.erase a) z) u) _ = _
  have hs (a : Slot ι n) (_ : a ∈ s) :
      DifferentiableAt ℝ (fun z => X a z * monomial (s.erase a) z) u :=
    ((hX a).differentiable (by simp) u).mul
      ((monomial_smooth (s.erase a)).differentiable (by simp) u)
  rw [fderiv_fun_sum hs, _root_.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [fderiv_fun_mul ((hX a).differentiable (by simp) u)
    ((monomial_smooth (s.erase a)).differentiable (by simp) u)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  change X a u * frameDiff b (monomial (s.erase a)) u +
    monomial (s.erase a) u * frameDiff b (X a) u = _
  rw [add_comm]
  have h : frameDiff b (slotCoord a) = X a := by
    funext z
    simp [frameDiff, X, ContinuousLinearMap.fderiv]
  rw [h, frameDiff_monomial, mul_comm (monomial (s.erase a) u), mul_sum]
  congr 1
  exact sum_congr rfl fun c _ => (mul_assoc _ _ _).symm

/-- The diagonal entry for a monomial, counting its single slots and same-site ordered pairs. -/
def monomialRate [DecidableEq ι] (s : Finset (Slot ι n)) : ℝ :=
  ((n : ℝ) - 1) * s.card + ∑ a ∈ s, ∑ c ∈ s.erase a, if a.2.1 = c.2.1 then 1 else 0

omit [Fintype ι] in
theorem monomialRate_lower [DecidableEq ι] (hn : 2 ≤ n) {s : Finset (Slot ι n)}
    (hs : s.Nonempty) : (n : ℝ) - 1 ≤ monomialRate s := by
  have h₁ : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : 0 ≤ ∑ a ∈ s, ∑ c ∈ s.erase a, (if a.2.1 = c.2.1 then (1 : ℝ) else 0) :=
    sum_nonneg fun a _ => sum_nonneg fun c _ => by split <;> norm_num
  simpa only [monomialRate, mul_one] using
    (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hn')) h₂)

theorem areaLaplacian_monomial [DecidableEq ι] (s : Finset (Slot ι n)) (q : Config ι n) :
    areaLaplacian (monomial s) (ambient q) =
      monomialRate s * monomial s (ambient q) -
        ∑ a ∈ s, ∑ c ∈ s.erase a,
          if a.2 = c.2 then monomial ((s.erase a).erase c) (ambient q) else 0 := by
  unfold areaLaplacian
  simp_rw [frameDiff_twice]
  rw [sum_comm]
  have cross (a : Slot ι n) (ha : a ∈ s) :
      (∑ b : ι × Fin n, ∑ c ∈ s.erase a,
        (slotCoord a (frame q b) * slotCoord c (frame q b)) *
          monomial ((s.erase a).erase c) (ambient q)) =
        ∑ c ∈ s.erase a, ((if a.2 = c.2 then
          monomial ((s.erase a).erase c) (ambient q) else 0) -
          (if a.2.1 = c.2.1 then monomial s (ambient q) else 0)) := by
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    rw [← sum_mul, sum_coord_cross, sub_mul]
    have he : slotCoord a (ambient q) * slotCoord c (ambient q) *
        monomial ((s.erase a).erase c) (ambient q) = monomial s (ambient q) := by
      simp only [monomial]
      rw [mul_assoc, mul_prod_erase _ (fun b => slotCoord b (ambient q)) hc]
      exact mul_prod_erase _ (fun b => slotCoord b (ambient q)) ha
    split_ifs <;> simp [he]
  have main (a : Slot ι n) (ha : a ∈ s) :
      (∑ b : ι × Fin n, frameDiff b (frameDiff b (slotCoord a)) (ambient q) *
        monomial (s.erase a) (ambient q)) =
        -((n : ℝ) - 1) * monomial s (ambient q) := by
    rw [← sum_mul, sum_coord_twice, mul_assoc]
    congr 1
    exact mul_prod_erase _ (fun b => slotCoord b (ambient q)) ha
  simp_rw [show ∀ b, ambFrame (ambient q) b = frame q b from fun _ => rfl]
  rw [sum_congr rfl (fun a ha =>
    sum_add_distrib.trans (congrArg₂ (· + ·) (main a ha) (cross a ha)))]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, monomialRate, add_mul]
  have hi (a : Slot ι n) (c : Slot ι n) :
      (if a.2.1 = c.2.1 then monomial s (ambient q) else 0) =
        (if a.2.1 = c.2.1 then 1 else (0 : ℝ)) * monomial s (ambient q) := by
    split <;> simp
  simp_rw [hi, ← sum_mul]
  ring

end

end SigmaModel.Bg.FiniteGap

