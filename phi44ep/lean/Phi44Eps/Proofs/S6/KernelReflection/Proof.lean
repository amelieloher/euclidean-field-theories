module

public import Phi44Eps.Statements.S6.Reflection
import Phi44Eps.Proofs.Foundations.HeatLine.Basic
import Phi44Eps.Proofs.Foundations.HeatLine.Product
import Phi44Eps.Proofs.Foundations.HeatShape.Shape
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Periodisation.RowSums
import Mathlib.Tactic.Linarith

/-!
# The kernels decrease under reflections

The target is `kernelReflection` (`paper/phi44eps.tex`, e.bubble.Jreflect, line 1524; proof line 1527). Off the diagonal `J_R` is the part of the subordination integral with the heat
times `t ≤ R²`, so the claim follows from the same claim for the heat kernels `p_t`. These are products of one-dimensional kernels. For the planes orthogonal to a coordinate direction one
factor changes, and it decreases with the distance. For the planes `x_i - x_j = m` two factors change, with the same sum of the arguments, and the claim is the log-concavity of the
one-dimensional kernel; this replaces the reflection of paths in the paper.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace ReflectKernel

/-- Two numbers of the same sign are closer to each other than each is to the opposite of the other. -/
private theorem abs_sub_le_abs_add {a b : ℤ} (h : 0 < a * b) : |a - b| ≤ |a + b| :=
  sq_le_sq.mp (by linarith [show (a + b) ^ 2 - (a - b) ^ 2 = 4 * (a * b) by ring])

/-- The heat kernel decreases if one point is reflected to the other side of a plane. -/
private theorem heatKernel_reflect_le {t : ℝ} (ht : 0 ≤ t) (P : LatticePlane) {x y : Site} (h : P.SameSide x y) :
    heatKernel t (x - P.reflect y) ≤ heatKernel t (x - y) := by
  obtain ⟨hpair, hmono⟩ := lineHeatKernelShape t ht
  have habs := abs_sub_le_abs_add h
  have hnn (s : Finset (Fin 3)) (z : Site) : 0 ≤ ∏ k ∈ s, lineHeatKernel t (z k) :=
    Finset.prod_nonneg fun k _ => (lineHeatKernelBasic.1 t ht).1 _
  rw [heatKernelProduct t _, heatKernelProduct t _]
  cases P with
  | coord i m =>
    have hrest : ∏ k ∈ Finset.univ.erase i, lineHeatKernel t ((x - (LatticePlane.coord i m).reflect y) k) =
        ∏ k ∈ Finset.univ.erase i, lineHeatKernel t ((x - y) k) :=
      Finset.prod_congr rfl fun k hk => by simp [LatticePlane.reflect, Finset.ne_of_mem_erase hk]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hrest]
    refine mul_le_mul_of_nonneg_right (hmono _ _ ?_) (hnn _ _)
    simp only [LatticePlane.height] at habs
    simp only [Pi.sub_apply, LatticePlane.reflect, ite_true]
    rw [show 2 * x i - m - (2 * y i - m) = 2 * (x i - y i) by ring,
      show 2 * x i - m + (2 * y i - m) = 2 * (x i - (m - y i)) by ring, abs_mul, abs_mul] at habs
    exact le_of_mul_le_mul_left habs (by norm_num)
  | diag i j hij m =>
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, lineHeatKernel t ((x - (LatticePlane.diag i j hij m).reflect y) k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, lineHeatKernel t ((x - y) k) :=
      Finset.prod_congr rfl fun k hk => by
        simp [LatticePlane.reflect, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj, hrest, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (hpair _ _ _ _ ?_ ?_) (hnn _ _)
    · simp only [Pi.sub_apply, LatticePlane.reflect, ite_true, hij.symm, ite_false]
      ring
    · simp only [LatticePlane.height] at habs
      simp only [Pi.sub_apply, LatticePlane.reflect, ite_true, hij.symm, ite_false]
      convert habs using 2 <;> ring

/-- A point is not the reflection of a point on its side. -/
private theorem sub_reflect_ne_zero {P : LatticePlane} {x y : Site} (h : P.SameSide x y) : x - P.reflect y ≠ 0 := by
  intro h0
  have h1 : 0 < P.height x * P.height y := h
  rw [sub_eq_zero.mp h0, P.height_reflect] at h1
  linarith [mul_self_nonneg (P.height y)]

/-- Off the diagonal the interaction contains the heat times of a fixed set of positive times. -/
private theorem exists_interactionKernel_eq {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {D : Site → ℝ} (hD : IsCutoff ε D) :
    ∃ s : Set ℝ, MeasurableSet s ∧ s ⊆ Ioi 0 ∧ ∀ (lam : ℝ) (z : Site), z ≠ 0 →
      interactionKernel ε lam D z = subordConst ε * ∫ t in s, heatKernel t z * t ^ (-1 - alphaExp ε / 2) := by
  obtain ⟨-, hsub, -⟩ := kernelRowSums ε hε
  rcases hD with rfl | ⟨R, hR, rfl⟩
  · refine ⟨Ioi 0, measurableSet_Ioi, subset_rfl, fun lam z hz => ?_⟩
    rw [← (hsub z hz).2]
    simp [interactionKernel, hz]
  · have hR2 : 0 < R ^ 2 := by positivity
    refine ⟨Ioc 0 (R ^ 2), measurableSet_Ioc, Ioc_subset_Ioi_self, fun lam z hz => ?_⟩
    obtain ⟨hint, heq⟩ := hsub z hz
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hR2.le))
    rw [Ioc_union_Ioi_eq_Ioi hR2.le] at hsplit
    rw [hsplit, mul_add] at heq
    simp only [interactionKernel, cutKernel, hz, ite_false]
    linarith

end ReflectKernel

open ReflectKernel

/-- **The interaction decreases under reflections** (`Phi44Eps.KernelReflection.Stmt`, e.bubble.Jreflect, line 1524). -/
theorem kernelReflection : Phi44Eps.KernelReflection.Stmt := by
  intro ε hε hε5 lam D hD P x y hxy h
  obtain ⟨-, hsub, -⟩ := kernelRowSums ε ⟨hε, hε5⟩
  obtain ⟨s, hs, hs0, hJ⟩ := exists_interactionKernel_eq ⟨hε, hε5⟩ hD
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hz' := sub_reflect_ne_zero h
  have hc : 0 ≤ subordConst ε := by
    have hG : 0 < Real.Gamma (1 - alphaExp ε / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp]; linarith)
    have hα : 0 ≤ alphaExp ε / 2 := by rw [alphaExp]; linarith
    exact div_nonneg hα hG.le
  rw [hJ lam _ hz, hJ lam _ hz']
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((hsub _ hz').1.mono_set hs0) ((hsub _ hz).1.mono_set hs0) hs fun t ht => ?_) hc
  have ht0 : 0 < t := hs0 ht
  exact mul_le_mul_of_nonneg_right (heatKernel_reflect_le ht0.le P h) (Real.rpow_nonneg ht0.le _)

end Phi44Eps.Proofs
