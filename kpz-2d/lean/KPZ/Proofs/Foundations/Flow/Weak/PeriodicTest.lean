module

public import KPZ.Defs.Heights
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Periodic integration by parts on the fundamental cell

The boundary integrals of the Green identity cancel in pairs by spatial
periodicity. Closing the cell changes the domain only on a null set.
-/

open Filter MeasureTheory InnerProductSpace Laplacian Set WithLp
open scoped ENNReal ContDiff

namespace KPZ.Foundations

private abbrev Coord := Fin 2 → ℝ

private noncomputable def L : Coord ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private noncomputable def e : OrthonormalBasis (Fin 2) ℝ Plane :=
  EuclideanSpace.basisFun (Fin 2) ℝ

private theorem L_single (i : Fin 2) : L (Pi.single i (1 : ℝ)) = e i := by
  rw [e, EuclideanSpace.basisFun_apply]
  rfl

private theorem cell_preimage {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) :
    L ⁻¹' cell l = Set.pi univ (fun _ : Fin 2 => Ioo (-(l.toReal / 2)) (l.toReal / 2)) := by
  have ha := ENNReal.toReal_pos hl.ne' hlt.ne
  ext x
  simp only [mem_preimage, cell, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Ioo]
  refine forall_congr' fun i => ?_
  change ENNReal.ofReal (2 * |x i|) < l ↔ _
  conv_lhs => rhs; rw [← ENNReal.ofReal_toReal hlt.ne]
  rw [ENNReal.ofReal_lt_ofReal_iff ha, ← abs_lt]
  constructor <;> intro h <;> linarith only [h]

private theorem integral_cell_eq_box {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤) (f : Plane → ℝ) :
    ∫ x in cell l, f x =
      ∫ y in Icc (fun _ : Fin 2 => -(l.toReal / 2)) (fun _ => l.toReal / 2), f (L y) := by
  have hL : MeasurePreserving L (volume : Measure Coord) (volume : Measure Plane) :=
    PiLp.volume_preserving_toLp (Fin 2)
  rw [← hL.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding, cell_preimage hl hlt]
  rw [volume_pi]
  exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

private theorem fderiv_periodic {l : ℝ≥0∞} {f : Plane → ℝ} (hf : IsPeriodic l f)
    {w : Plane} (hw : w ∈ lattice l) (x : Plane) :
    fderiv ℝ f (x + w) = fderiv ℝ f x := by
  have he : (fun y => f (y + w)) = f := funext (hf w hw)
  have hc := fderiv_comp_add_right (𝕜 := ℝ) (x := x) (f := f) w
  rw [he] at hc
  exact hc.symm

private theorem faces_translate (l : ℝ≥0∞) (i : Fin 2) (z : Fin 1 → ℝ) :
    L (i.insertNth (l.toReal / 2) z) =
      L (i.insertNth (-(l.toReal / 2)) z) + l.toReal • e i := by
  rw [← L_single, ← map_smul, ← map_add]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Fin.insertNth_apply_same, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one]
    ring
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_of_ne (Fin.succAbove_ne _ _), smul_zero, add_zero]

private theorem basis_mem_lattice (l : ℝ≥0∞) (i : Fin 2) : l.toReal • e i ∈ lattice l := by
  refine ⟨Pi.single i (1 : ℤ), ?_⟩
  rw [← L_single]
  ext j
  change l.toReal * (↑((Pi.single i (1 : ℤ) : Fin 2 → ℤ) j) : ℝ) =
    l.toReal * (Pi.single i (1 : ℝ) : Coord) j
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, Int.cast_one]
  · simp only [Pi.single_eq_of_ne hj, Int.cast_zero]

private theorem fderiv_direction {f : Plane → ℝ} (hf : ContDiff ℝ 2 f) (x u : Plane) :
    fderiv ℝ (fun y => fderiv ℝ f y u) x u = iteratedFDeriv ℝ 2 f x ![u, u] := by
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
  have h : HasFDerivAt (fun y => fderiv ℝ f y u)
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (hDf x).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    iteratedFDeriv_two_apply]
  rfl

private theorem divergence_component {f g : Plane → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x u : Plane) :
    fderiv ℝ (fun y => f y * fderiv ℝ g y u - g y * fderiv ℝ f y u) x u =
      f x * iteratedFDeriv ℝ 2 g x ![u, u] - g x * iteratedFDeriv ℝ 2 f x ![u, u] := by
  have hDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
  have hDg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiable one_ne_zero
  have hfu : DifferentiableAt ℝ (fun y => fderiv ℝ f y u) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp x (hDf x)
  have hgu : DifferentiableAt ℝ (fun y => fderiv ℝ g y u) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp x (hDg x)
  have hf' : DifferentiableAt ℝ f x := hf.differentiable (by norm_num) x
  have hg' : DifferentiableAt ℝ g x := hg.differentiable (by norm_num) x
  rw [fderiv_fun_sub (hf'.fun_mul hgu) (hg'.fun_mul hfu), sub_apply,
    fderiv_fun_mul hf' hgu, fderiv_fun_mul hg' hfu]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_direction hf, fderiv_direction hg]
  ring

/-- On the fundamental cell the Laplacian can be transferred to the periodic test function. -/
public theorem flowWeak_periodic_laplacian {l : ℝ≥0∞} (hl : 0 < l) (hlt : l < ⊤)
    {f g : Plane → ℝ} (hfp : IsPeriodic l f) (hgp : IsPeriodic l g)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    (∫ x in cell l, f x * Δ g x) = ∫ x in cell l, g x * Δ f x := by
  let a : Coord := fun _ => -(l.toReal / 2)
  let b : Coord := fun _ => l.toReal / 2
  let V (i : Fin 2) (x : Plane) :=
    f x * fderiv ℝ g x (e i) - g x * fderiv ℝ f x (e i)
  let U (i : Fin 2) (y : Coord) := V i (L y)
  have hV (i : Fin 2) : ContDiff ℝ 1 (V i) := by
    have hDf := hf.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    have hDg := hg.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    exact ((hf.of_le (by norm_num)).mul ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hDg)).sub
      ((hg.of_le (by norm_num)).mul ((ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hDf))
  have hU (i : Fin 2) : ContDiff ℝ 1 (U i) := (hV i).comp L.contDiff
  have h₀ : a ≤ b := fun _ => by dsimp only [a, b]; linarith only [ENNReal.toReal_nonneg (a := l)]
  have he (y : Coord) (i : Fin 2) :
      fderiv ℝ (U i) y (Pi.single i 1) =
        f (L y) * iteratedFDeriv ℝ 2 g (L y) ![e i, e i] -
          g (L y) * iteratedFDeriv ℝ 2 f (L y) ![e i, e i] := by
    have hD : HasFDerivAt (U i) ((fderiv ℝ (V i) (L y)).comp L.toContinuousLinearMap) y :=
      (((hV i).differentiable one_ne_zero) (L y)).hasFDerivAt.comp y L.hasFDerivAt
    rw [hD.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, L_single]
    exact divergence_component hf hg (L y) (e i)
  have hdiv (y : Coord) : (∑ i, fderiv ℝ (U i) y (Pi.single i 1)) =
      f (L y) * Δ g (L y) - g (L y) * Δ f (L y) := by
    simp only [he, Finset.sum_sub_distrib,
      laplacian_eq_iteratedFDeriv_orthonormalBasis f e,
      laplacian_eq_iteratedFDeriv_orthonormalBasis g e, Finset.mul_sum]
  have hi : IntegrableOn (fun y => ∑ i, fderiv ℝ (U i) y (Pi.single i 1)) (Icc a b) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    refine (continuous_finsetSum _ fun i _ => ?_).continuousOn
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
      ((hU i).continuous_fderiv (by norm_num))
  have hz :=
    integral_divergence_of_hasFDerivAt_off_countable' a b h₀ U (fun i y => fderiv ℝ (U i) y)
      ∅ countable_empty (fun i => (hU i).continuous.continuousOn)
      (fun y _ i => ((hU i).differentiable one_ne_zero y).hasFDerivAt) hi
  have hfaces (i : Fin 2) (z : Fin 1 → ℝ) : U i (i.insertNth (b i) z) = U i (i.insertNth (a i) z) := by
    change V i (L (i.insertNth (l.toReal / 2) z)) = V i (L (i.insertNth (-(l.toReal / 2)) z))
    rw [faces_translate]
    dsimp only [V]
    rw [hfp _ (basis_mem_lattice l i), hgp _ (basis_mem_lattice l i),
      fderiv_periodic hfp (basis_mem_lattice l i), fderiv_periodic hgp (basis_mem_lattice l i)]
  simp only [hdiv, hfaces, sub_self, Finset.sum_const_zero] at hz
  have hcont {k : Plane → ℝ} (hk : ContDiff ℝ 2 k) : Continuous (Δ k) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis k e]
    exact continuous_finsetSum _ fun i _ => (continuous_eval_const ![e i, e i]).comp
      (hk.continuous_iteratedFDeriv (by norm_num))
  have hfg : IntegrableOn (fun y => f (L y) * Δ g (L y)) (Icc a b) :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      (((hf.continuous.comp L.continuous).mul ((hcont hg).comp L.continuous)).continuousOn)
  have hgf : IntegrableOn (fun y => g (L y) * Δ f (L y)) (Icc a b) :=
    ContinuousOn.integrableOn_compact isCompact_Icc
      (((hg.continuous.comp L.continuous).mul ((hcont hf).comp L.continuous)).continuousOn)
  rw [integral_sub hfg hgf] at hz
  rw [integral_cell_eq_box hl hlt (fun x => f x * Δ g x),
    integral_cell_eq_box hl hlt (fun x => g x * Δ f x)]
  exact sub_eq_zero.mp hz

end KPZ.Foundations
