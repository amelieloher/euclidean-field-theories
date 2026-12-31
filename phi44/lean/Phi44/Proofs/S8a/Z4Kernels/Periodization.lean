module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
public import Phi44.Defs.S8a.StepObjectsZ4
public import Phi44.Defs.S7.ReferenceLaw
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Differentiating the periodisation of the precision kernel

At the upper mass endpoint the summable bound controls difference quotients
from the left. The finite-torus kernel is differentiable on the open
positive-mass domain.
-/

open Filter Set
open scoped Topology Matrix

namespace Phi44.Proofs.Z4Kernels

/-- Differentiate a summable family with a summable uniform derivative bound. -/
private theorem derivative_tsum_on {ι : Type*} {f d : ι → ℝ → ℝ} {M : ι → ℝ}
    {s : Set ℝ} (hs : Convex ℝ s) {t : ℝ} (ht : t ∈ s)
    (hM : Summable M) (hf : ∀ u ∈ s, Summable (fun i => f i u))
    (hd : ∀ u ∈ s, ∀ i, HasDerivWithinAt (f i) (d i u) s u)
    (hb : ∀ u ∈ s, ∀ i, ‖d i u‖ ≤ M i) :
    HasDerivWithinAt (fun u => ∑' i, f i u) (∑' i, d i t) s t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_tsum_of_dominated_convergence hM
    (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht i)) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu i
    have hu' : u ∈ s := hu.1
    have hut : u ≠ t := fun e => hu.2 (mem_singleton_iff.mpr e)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => hd v hv i) (fun v hv => hb v hv i) hs ht hu'
    rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hut))).mpr h
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [slope_def_module, smul_eq_mul, ← (hf u hu.1).tsum_sub (hf t ht), tsum_mul_left]

/-- The precision derivative is the sum of the periodised lattice derivative. -/
public theorem periodizedDerivative (h1 : ReferenceZ4.limit.Stmt)
    (h3 : GaussianReference.onZ4.Stmt) (h5 : ReferenceMatrices.contDiff.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : TorusSite N) :
    DifferentiableAt ℝ (fun u => (refCov b m N ν u)⁻¹ x y) t ∧
    HasSum (fun v : Site => refInvDerivTZ4 b m ν t (torusLift x - torusLift y + (N : ℤ) • v))
      (refInvDerivT b m N ν t x y) := by
  obtain ⟨c, hc, C, hC, hG⟩ := h3
  let z (v : Site) := torusLift x - torusLift y + (N : ℤ) • v
  let f (v : Site) (u : ℝ) := refInvZ4 b m ν u (z v)
  let d (v : Site) (u : ℝ) := refInvDerivTZ4 b m ν u (z v)
  let M (v : Site) := C * Real.exp (-c * siteNorm (z v))
  have hM : Summable M := by
    let w := torusLift x - torusLift y
    have ha : 0 < c * (N : ℝ) := mul_pos hc (Nat.cast_pos.mpr (NeZero.pos N))
    refine ((refZ4_exp_summable ha 0).mul_left (C * Real.exp (c * siteNorm w))).of_nonneg_of_le
      (fun v => mul_nonneg hC.le (Real.exp_pos _).le) ?_
    · intro v
      have h := refZ4_siteNorm_add_le (z v) (-w)
      have hz : z v + -w = (N : ℤ) • v := by
        dsimp [z, w]
        abel
      rw [hz, refZ4_siteNorm_smul, refZ4_siteNorm_neg] at h
      have he : -c * siteNorm (z v) ≤ c * siteNorm w + -(c * (N : ℝ)) * siteNorm v := by
        nlinarith only [mul_le_mul_of_nonneg_left h hc.le]
      simp only [M, sub_zero, mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hC.le
  have hd (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (v : Site) :
      HasDerivWithinAt (f v) (d v u) (Ioc 0 1) u := by
    have hh := ((hG b hb ho m ν hν u ⟨hu.1.le, hu.2⟩).2.2.2.2.2.2.2.2.2.1 (z v) 0).2
    rw [sub_zero] at hh
    have huniq : UniqueDiffWithinAt ℝ (Ici 0) u :=
      (uniqueDiffOn_Ici (0 : ℝ)) u hu.1.le
    change HasDerivWithinAt _ (refInvDerivTZ4 b m ν u (z v)) _ _
    rw [refInvDerivTZ4, hh.derivWithin huniq]
    exact hh.mono fun _ hv => hv.1.le
  have hb' (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (v : Site) : ‖d v u‖ ≤ M v := by
    have H := (hG b hb ho m ν hν u ⟨hu.1.le, hu.2⟩).2.2.2.2.1 (z v)
    rw [Real.norm_eq_abs]
    exact (le_add_of_nonneg_left (by positivity :
      0 ≤ |refInvZ4 b m ν u (z v)| + |deriv (fun ν' => refInvZ4 b m ν' u (z v)) ν|)).trans H
  have hp (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :
      HasSum (fun v => f v u) ((refCov b m N ν u)⁻¹ x y) :=
    ((h1 b hb ho m ν hν).2.1 N hN u hu).2.1 x y
  have hder := derivative_tsum_on (convex_Ioc 0 1) ht hM
    (fun u hu => (hp u hu).summable) hd hb'
  have hνpos : 0 < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hmem : (ν, t) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := ⟨hνpos, ht.1⟩
  have hct := ((h5 b N m).1 x y).2.contDiffAt
    ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds hmem)
  have hline : DifferentiableAt ℝ (fun u : ℝ => (ν, u)) t := by fun_prop
  have hdiff : DifferentiableAt ℝ (fun u => (refCov b m N ν u)⁻¹ x y) t :=
    (hct.differentiableAt (by simp)).comp t hline
  have hder' := hder.congr (fun u hu => (hp u hu).tsum_eq.symm) (hp t ht).tsum_eq.symm
  have he := hder'.derivWithin (uniqueDiffOn_Ioc (0 : ℝ) 1 t ht)
  rw [hdiff.derivWithin (uniqueDiffOn_Ioc (0 : ℝ) 1 t ht)] at he
  refine ⟨hdiff, ?_⟩
  change HasSum (fun v => d v t) (deriv (fun u => (refCov b m N ν u)⁻¹ x y) t)
  rw [he]
  exact (hM.of_norm_bounded (hb' t ht)).hasSum

end Phi44.Proofs.Z4Kernels
