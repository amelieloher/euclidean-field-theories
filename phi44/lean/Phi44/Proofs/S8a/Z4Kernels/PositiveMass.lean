module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differentiability of the conditional kernels at positive mass

Joint smoothness in mass and momentum supplies an integrable derivative
bound locally at every positive mass, including mass one.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Kernels

private abbrev Momentum := Fin 4 → ℝ
private abbrev U : Set (ℝ × Momentum) := {p | 0 < p.1}

private theorem open_U : IsOpen U := isOpen_lt continuous_const continuous_fst

private theorem aliasWeight_smooth (s : ℕ) [NeZero s] (hs : Odd s) (k : Fin 4 → Fin s) :
    ContDiff ℝ 1 (fun q => aliasF s q k) := by
  have he (x : ℝ) : aliasFactor s x = (s : ℝ)⁻¹ * ∑ u ∈ Finset.range s,
      Real.cos (((u : ℝ) - (((s : ℤ) - 1) / 2 : ℤ)) * x) := by
    have H := congrArg Complex.re (referenceChainCenteredFactor_ofReal s hs x)
    rw [referenceChainCenteredFactor] at H
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum,
      Complex.ofReal_re] at H
    rw [← H]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    rfl
  have h' : ContDiff ℝ 1 (aliasFactor s) := by
    change ContDiff ℝ 1 (fun x => aliasFactor s x)
    simp_rw [he]
    fun_prop
  unfold aliasF
  exact contDiff_prod fun j _ => h'.comp (by unfold aliasMomentum; fun_prop)

private theorem omega_nonneg (q : Momentum) : 0 ≤ omegaSymbol q :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q j)))

private theorem smoother_pos (q : Momentum) : 0 < 1 - omegaSymbol q / 64 := by
  have h : omegaSymbol q ≤ 16 := calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by linarith [Real.neg_one_le_cos (q j)]
    _ = _ := by norm_num
  linarith only [h]

private theorem energy_smooth (s : ℕ) (ν : ℝ) (k : Fin 4 → Fin s) :
    ContDiff ℝ 1 (fun p : ℝ × Momentum => aliasA s ν p.1 p.2 k) := by
  have h : ContDiff ℝ 1 (fun p : ℝ × Momentum => omegaSymbol (aliasMomentum s p.2 k)) := by
    unfold omegaSymbol aliasMomentum
    fun_prop
  unfold aliasA
  exact ((contDiff_const.mul h).div (contDiff_const.sub (h.div_const _))
    (fun p => (smoother_pos (aliasMomentum s p.2 k)).ne')).add contDiff_fst

private theorem cov_smooth {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) {ν : ℝ}
    (hν : 0 ≤ ν) : ContDiffOn ℝ 1 (fun p : ℝ × Momentum => refSymbol b m ν p.1 p.2) U := by
  unfold refSymbol
  apply ContDiffOn.add contDiffOn_const
  apply ContDiffOn.sum
  intro k _
  refine (((aliasWeight_smooth (b ^ m) ho.pow k).comp contDiff_snd).pow 2).contDiffOn.div
    (energy_smooth _ _ _).contDiffOn fun p hp => ?_
  exact (add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (mul_nonneg hν (sq_nonneg _))
    (omega_nonneg _)) (smoother_pos _).le) hp).ne'

private theorem cov_fold_smooth {b : ℕ} [NeZero b] (ho : Odd b) (m s : ℕ)
    {ν : ℝ} (hν : 0 ≤ ν) {a : ℝ} (ha : 0 < a) (k : Fin 4 → Fin s) :
    ContDiffOn ℝ 1 (fun p : ℝ × Momentum => refSymbol b m ν (p.1 * a) (aliasMomentum s p.2 k)) U := by
  let g (p : ℝ × Momentum) := (p.1 * a, aliasMomentum s p.2 k)
  have hg : ContDiff ℝ 1 g := by unfold g aliasMomentum; fun_prop
  have hm : MapsTo g U U := fun p hp => mul_pos hp ha
  exact (cov_smooth ho m hν).comp (f := g) hg.contDiffOn hm

private theorem gamma_smooth {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) {ν : ℝ}
    (hν : 0 ≤ ν) (k l : Fin 4 → Fin b) :
    ContDiffOn ℝ 1 (fun p : ℝ × Momentum => gammaSymbol b m ν p.1 p.2 k l) U := by
  have hf (k : Fin 4 → Fin b) : ContDiffOn ℝ 1 (fun p : ℝ × Momentum => aliasF b p.2 k) U :=
    ((aliasWeight_smooth b ho k).comp contDiff_snd).contDiffOn
  have ha (k : Fin 4 → Fin b) : ContDiffOn ℝ 1
      (fun p : ℝ × Momentum => refSymbol b m ν p.1 (aliasMomentum b p.2 k)) U := by
    simpa only [mul_one] using cov_fold_smooth ho m b hν zero_lt_one k
  have hd : ContDiffOn ℝ 1 (fun p : ℝ × Momentum => linkDenom b m ν p.1 p.2) U := by
    unfold linkDenom
    exact contDiffOn_const.add (ContDiffOn.sum fun k _ => ((hf k).pow 2).mul (ha k))
  have hn (p : ℝ × Momentum) (hp : p ∈ U) : linkDenom b m ν p.1 p.2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _)
        (referenceChain_refSymbol_nonneg m hν (show 0 < p.1 from hp).le _))).ne'
  unfold gammaSymbol
  apply ContDiffOn.sub _ ((((hf k).mul (hf l)).mul (ha k)).mul (ha l) |>.div hd hn)
  split_ifs
  · exact ha k
  · exact contDiffOn_const

private theorem differentiable_integral_positive {F : (ℝ × Momentum) → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun u => ∫ q in momentumBox, F (u, q)) t := by
  let e : ℝ × Momentum := (1, 0)
  let D (p : ℝ × Momentum) := fderiv ℝ F p e
  have hD : ContinuousOn D U :=
    (hF.continuousOn_fderiv_of_isOpen open_U le_rfl).clm_apply continuousOn_const
  have hf (u : ℝ) (hu : 0 < u) : Continuous (fun q => F (u, q)) :=
    hF.continuousOn.comp_continuous (f := fun q => (u, q)) (continuous_const.prodMk continuous_id) (fun _ => hu)
  have hd (u : ℝ) (hu : 0 < u) : Continuous (fun q => D (u, q)) :=
    hD.comp_continuous (f := fun q => (u, q)) (continuous_const.prodMk continuous_id) (fun _ => hu)
  have hz (u : ℝ) (hu : 0 < u) (q : Momentum) :
      HasDerivAt (fun v => F (v, q)) (D (u, q)) u := by
    have hh : HasDerivAt (fun v : ℝ => (v, q)) e u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u q)
    exact (hF.differentiableOn one_ne_zero (u, q) hu |>.differentiableAt (open_U.mem_nhds hu)
      |>.hasFDerivAt).comp_hasDerivAt u hh
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Icc (t / 2) (t + 1) ×ˢ momentumBox ⊆ U :=
    fun p hp => (half_pos ht).trans_le hp.1.1
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn (hD.mono hsub)
  have : IsFiniteMeasure ((volume : Measure Momentum).restrict momentumBox) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt hc.measure_lt_top⟩
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u q => F (u, q)) (F' := fun u q => D (u, q))
    (μ := volume.restrict momentumBox) (bound := fun _ => K)
    (Icc_mem_nhds (half_lt_self ht) (by linarith : t < t + 1))
    ((show ∀ᶠ u in 𝓝 t, 0 < u from Ioi_mem_nhds ht).mono fun u hu => (hf u hu).aestronglyMeasurable)
    ((hf t ht).continuousOn.integrableOn_compact hc) (hd t ht).aestronglyMeasurable
    ((show ∀ᵐ q ∂(volume : Measure Momentum).restrict momentumBox, q ∈ momentumBox from
      self_mem_ae_restrict hc.measurableSet).mono fun q hq u hu => hK (u, q) ⟨hu, hq⟩)
    (integrable_const _) (Eventually.of_forall fun q u hu => hz u ((half_pos ht).trans_le hu.1) q)
  exact hh.2.differentiableAt

/-- At positive mass the conditioned lattice covariance is differentiable. -/
public theorem gammaDifferentiableAt {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    DifferentiableAt ℝ (fun u => refGammaZ4 b m ν u x y) t := by
  unfold refGammaZ4
  apply DifferentiableAt.const_mul
  refine differentiable_integral_positive (F := fun p => ∑ k : Fin 4 → Fin b, ∑ l : Fin 4 → Fin b,
    gammaSymbol b m ν p.1 p.2 k l *
      Real.cos (∑ j, (aliasMomentum b p.2 k j * (x j : ℝ) - aliasMomentum b p.2 l j * (y j : ℝ)))) ?_ ht
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.sum
  intro l _
  apply (gamma_smooth ho m hν k l).mul
  apply ContDiff.contDiffOn
  unfold aliasMomentum
  fun_prop

/-- At positive mass the lattice conditional mean is differentiable. -/
public theorem meanDifferentiableAt {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    DifferentiableAt ℝ (fun u => condMeanZ4 b 0 m ν u x y) t := by
  unfold condMeanZ4
  apply DifferentiableAt.const_mul
  refine differentiable_integral_positive (F := fun p => ∑ k : Fin 4 → Fin (b ^ (m - 0)),
    condMeanSymbol b 0 m ν p.1 p.2 k *
      Real.cos (∑ j, aliasMomentum (b ^ (m - 0)) p.2 k j *
        ((x j : ℝ) - ((b ^ (m - 0) : ℕ) : ℝ) * (y j : ℝ)))) ?_ ht
  apply ContDiffOn.sum
  intro k _
  apply ContDiffOn.mul
  · unfold condMeanSymbol
    have hs : 0 < (((b : ℝ) ^ (m - 0)) ^ 2)⁻¹ := inv_pos.mpr (pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _)
    have h := cov_fold_smooth ho 0 (b ^ (m - 0)) hν hs k
    simp only [← div_eq_mul_inv] at h
    exact ((((aliasWeight_smooth _ ho.pow k).comp contDiff_snd).contDiffOn.mul h).div
      (cov_smooth ho m hν) fun p hp => (refZ4_cov_pos m hν hp _).ne')
  · apply ContDiff.contDiffOn
    unfold aliasMomentum
    fun_prop

end Phi44.Proofs.Z4Kernels
