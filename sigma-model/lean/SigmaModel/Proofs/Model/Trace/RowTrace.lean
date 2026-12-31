module

public import SigmaModel.Statements.Model.Trace
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import SigmaModel.Proofs.Bg.Oper.Gram.Cycle
import SigmaModel.Proofs.Bg.Oper.Powers.Eigenbasis
import SigmaModel.Proofs.Bg.Oper.Powers.Eigenvalues
import SigmaModel.Proofs.Bg.Oper.Powers.KernelPowers
import SigmaModel.Proofs.Bg.Oper.Reflection.Coupling
import SigmaModel.Proofs.Model.Plane.RowPartitionCycle

/-!
# Row transfer trace

Proves `RowTrace` for the row transfer kernel and its cyclic partition integral (L275–L284).
Positivity follows from the tensor expansion at L2779 after factoring the within-row weights.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open Bg

namespace RowTrace

private abbrev Row (n w : ℕ) := Config (Fin w) n

private noncomputable def rowFeature {n w : ℕ} (β : ℝ) (q : Row n w) :
    EuclideanSpace ℝ (Fin w × Fin n) :=
  WithLp.toLp 2 fun j => Real.sqrt β * (q j.1 : Amb n).ofLp j.2

private theorem continuous_rowFeature {n w : ℕ} (β : ℝ) :
    Continuous (rowFeature (n := n) (w := w) β) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact continuous_const.mul ((PiLp.continuous_apply 2 _ j.2).comp
    (continuous_subtype_val.comp (continuous_apply j.1)))

private theorem rowFeature_inner {n w : ℕ} {β : ℝ} (hβ : 0 ≤ β) (q r : Row n w) :
    ⟪rowFeature β q, rowFeature β r⟫_ℝ =
      β * ∑ i, ⟪(q i : Amb n), (r i : Amb n)⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    rowFeature, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Real.sq_sqrt hβ]
  ring

private theorem joiningEnergy_eq {n w : ℕ} {β : ℝ} (hβ : 0 ≤ β) (q r : Row n w) :
    β / 2 * ∑ i, ‖(q i : Amb n) - (r i : Amb n)‖ ^ 2 =
      β * (w : ℝ) - ⟪rowFeature β q, rowFeature β r⟫_ℝ := by
  rw [rowFeature_inner hβ, Finset.mul_sum, Finset.mul_sum]
  rw [show β * (w : ℝ) = ∑ _ : Fin w, β by simp [mul_comm], ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have unit (x : Sph n) : ‖(x : Amb n)‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp x.property
  rw [norm_sub_sq_real, unit, unit]
  ring

private noncomputable def rowWeight {n w : ℕ} (β : ℝ) (q : Row n w) : ℝ :=
  Real.exp (-β * (w : ℝ) / 2 -
    β / 4 * ∑ i, ‖(q i : Amb n) - (q (cycleNext i) : Amb n)‖ ^ 2)

private theorem rowTransferKernel_factor {n w : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : Row n w × Row n w) :
    rowTransferKernel β p =
      (rowWeight β p.1 * rowWeight β p.2 *
        Real.exp ⟪rowFeature β p.1, rowFeature β p.2⟫_ℝ : ℝ) := by
  unfold rowTransferKernel rowWeight
  rw [Finset.sum_add_distrib, joiningEnergy_eq hβ, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem continuous_rowWeight {n w : ℕ} (β : ℝ) :
    Continuous (rowWeight (n := n) (w := w) β) := by
  unfold rowWeight
  fun_prop

private theorem continuous_rowKernel {n w : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    Continuous (rowTransferKernel (n := n) (w := w) β) := by
  simp only [funext (rowTransferKernel_factor (n := n) (w := w) hβ)]
  have hw := continuous_rowWeight (n := n) (w := w) β
  have hb := continuous_rowFeature (n := n) (w := w) β
  exact Complex.continuous_ofReal.comp
    (((hw.comp continuous_fst).mul (hw.comp continuous_snd)).mul
      (((hb.comp continuous_fst).inner (𝕜 := ℝ) (hb.comp continuous_snd)).rexp))

private theorem bounded_rowForm_nonneg {n w : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Row n w)) [IsFiniteMeasure ν] (f : Row n w → ℂ) (hf : Measurable f)
    (C : ℝ) (hC : ∀ q, ‖f q‖ ≤ C) :
    let a := ∫ p, star (f p.1) * rowTransferKernel β p * f p.2 ∂ν.prod ν
    0 ≤ a.re ∧ a.im = 0 := by
  let F (q : Row n w) : ℂ := (rowWeight β q : ℂ) * f q
  have hb := continuous_rowFeature (n := n) (w := w) β
  have hw := continuous_rowWeight (n := n) (w := w) β
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hb.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hF : Measurable F := (Complex.continuous_ofReal.comp hw).measurable.mul hf
  have hFC (q : Row n w) : ‖F q‖ ≤ D * C := by
    change ‖(rowWeight β q : ℂ) * f q‖ ≤ D * C
    rw [norm_mul, Complex.norm_real]
    have hd := hD q (Set.mem_univ q)
    exact mul_le_mul hd (hC q) (norm_nonneg _) ((norm_nonneg _).trans hd)
  have hp := ReflectionCoupling.proof _ _ ν (rowFeature β) R hb.measurable
    (fun q => hR q (Set.mem_univ q)) F F (D * C) hF hF (fun q => ⟨hFC q, hFC q⟩)
  have ha :
      (∫ p, star (f p.1) * rowTransferKernel β p * f p.2 ∂ν.prod ν) =
        ReflectionPositivity.coupledForm ν (rowFeature β) F F := by
    unfold ReflectionPositivity.coupledForm
    congr 1
    funext p
    rw [rowTransferKernel_factor hβ]
    simp only [F, Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  dsimp only
  rw [ha]
  exact ⟨hp.1, hp.2.1⟩

private theorem rowOperator_positive {n w : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (ν : Measure (Row n w)) [IsFiniteMeasure ν]
    {K : OperatorL2 ν →L[ℂ] OperatorL2 ν}
    (hK : RepresentsKernel ν ν (rowTransferKernel β) K)
    (hk : MemLp (rowTransferKernel β) 2 (ν.prod ν)) : K.IsPositive := by
  let form (u : OperatorL2 ν) : ℂ := ⟪u, K u⟫_ℂ
  have hform : Continuous form := continuous_id.inner K.continuous
  have hclosed : IsClosed {u : OperatorL2 ν | 0 ≤ (form u).re ∧ (form u).im = 0} :=
    (isClosed_le continuous_const (Complex.continuous_re.comp hform)).inter
      (isClosed_eq (Complex.continuous_im.comp hform) continuous_const)
  have hpos : ∀ u : OperatorL2 ν, 0 ≤ (form u).re ∧ (form u).im = 0 := by
    refine isClosed_property (Lp.simpleFunc.denseRange (p := 2) (by simp)) hclosed ?_
    intro s
    let f := Lp.simpleFunc.toSimpleFunc s
    obtain ⟨C, hC⟩ := (f.finite_range.image (norm : ℂ → ℝ)).bddAbove
    have hCf (q : Row n w) : ‖f q‖ ≤ C := hC ⟨f q, ⟨q, rfl⟩, rfl⟩
    have hs : (s : OperatorL2 ν) =ᵐ[ν] f := (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm
    have heq : form s = ∫ p, star (f p.1) * rowTransferKernel β p * f p.2 ∂ν.prod ν := by
      change ⟪(s : OperatorL2 ν), K s⟫_ℂ = _
      rw [KernelProof.inner_kernel hk hK]
      apply integral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hs,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hs] with p hp hq
      change (s : OperatorL2 ν) p.1 = f p.1 at hp
      change (s : OperatorL2 ν) p.2 = f p.2 at hq
      rw [hp, hq]
    rw [heq]
    exact bounded_rowForm_nonneg hβ ν f f.measurable C hCf
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro u
  change (↑(⟪K u, u⟫_ℂ).re : ℂ) = ⟪K u, u⟫_ℂ ∧ 0 ≤ (⟪K u, u⟫_ℂ).re
  rw [← inner_conj_symm (𝕜 := ℂ) (K u) u]
  change (↑((starRingEnd ℂ) (form u)).re : ℂ) = (starRingEnd ℂ) (form u) ∧
    0 ≤ ((starRingEnd ℂ) (form u)).re
  simp only [Complex.conj_re]
  exact ⟨Complex.ext (by simp) (by simp [(hpos u).2]), (hpos u).1⟩

end RowTrace

open RowTrace in
theorem RowTrace.proof : RowTrace.Stmt := by
  intro n hn β hβ w _ _ ν k
  have := isProbabilityMeasure_sphUnif (n := n) (by omega)
  have : IsProbabilityMeasure ν := by
    unfold ν productUnif
    infer_instance
  have hc : Continuous k := continuous_rowKernel hβ.le
  have hk : MemLp k 2 (ν.prod ν) := OperatorPowers.memLp_of_continuous hc
  obtain ⟨hex, hcompact⟩ := TraceKernelOperator.proof (Row n w) ν k hc
  refine ⟨hex, fun K hK => ?_⟩
  have hpos := rowOperator_positive hβ.le ν hK hk
  have hKc := hcompact K hK
  refine ⟨hpos, hKc, TraceEigenbasis.proof _ K hKc hpos, ?_⟩
  intro ι e ev he
  refine ⟨(HSEigenvalues.proof _ ν k hk K hK ι e ev he).1, ?_⟩
  intro t _ ht
  obtain ⟨_, hs, htrace⟩ := HSKernelCycle.proof _ ν k hk K hK ι e t (by omega)
  exact ⟨hs, htrace.trans (RowPartitionCycle.proof n (by omega) β t w).2.symm⟩

end SigmaModel
