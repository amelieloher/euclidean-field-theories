module

public import Phi44.Defs.S7.ReferenceZ4
import Phi44.Proofs.Foundations.S7.RefZ4.Aliases
import Phi44.Proofs.S7.RefZ4Kernels.MassLimit
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth Fourier integrands at positive mass

This includes masses above one, as required for the derivative of the
precision kernel at the upper endpoint of Proposition 7.1 on the lattice.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs.RefZ4MassSmooth

private theorem factor_continuous (s : ℕ) [NeZero s] (hs : Odd s) :
    Continuous (aliasFactor s) := by
  let G (p : ℝ) := (referenceChainCenteredFactor s (p : ℂ)).re
  have hg : Continuous G := by unfold G referenceChainCenteredFactor; fun_prop
  simpa only [G, referenceChainCenteredFactor_ofReal s hs, Complex.ofReal_re] using hg

@[local fun_prop] private theorem weight_continuous (s : ℕ) [NeZero s] (hs : Odd s)
    (k : Fin 4 → Fin s) : Continuous (fun q => aliasF s q k) := by
  unfold aliasF
  exact continuous_finsetProd _ fun j _ =>
    (factor_continuous s hs).comp (by unfold aliasMomentum; fun_prop)

private theorem omega_nonneg (q : Fin 4 → ℝ) : 0 ≤ omegaSymbol q :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q j)))

private theorem smoother_pos (q : Fin 4 → ℝ) : 0 < 1 - omegaSymbol q / 64 := by
  have h : omegaSymbol q ≤ 16 := calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by linarith [Real.neg_one_le_cos (q j)]
    _ = _ := by norm_num
  linarith only [h]

private theorem energy_pos {s : ℕ} (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s)
    (hν : 0 ≤ ν) (ht : 0 < t) : 0 < aliasA s ν t q k :=
  add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (mul_nonneg hν (sq_nonneg _))
    (omega_nonneg _)) (smoother_pos _).le) ht

private theorem energy_continuous (s : ℕ) (ν : ℝ) (k : Fin 4 → Fin s) :
    Continuous (fun p : ℝ × (Fin 4 → ℝ) => aliasA s ν p.1 p.2 k) := by
  unfold aliasA
  apply Continuous.add _ continuous_fst
  apply Continuous.div
  · unfold omegaSymbol aliasMomentum
    fun_prop
  · unfold omegaSymbol aliasMomentum
    fun_prop
  · exact fun _ => (smoother_pos _).ne'

private theorem covariance_continuous {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ)
    {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => refSymbol b m ν p.1 p.2) {p | 0 < p.1} := by
  unfold refSymbol
  apply ContinuousOn.const_add
  refine continuousOn_finsetSum _ fun k _ => ContinuousOn.div ?_
    (energy_continuous _ _ _).continuousOn (fun p hp => (energy_pos ν p.1 p.2 k hν hp).ne')
  exact (((weight_continuous (b ^ m) hb.pow k).comp continuous_snd).pow 2).continuousOn

private theorem mean_continuous {b : ℕ} [NeZero b] (hb : Odd b) (i m : ℕ)
    {ν : ℝ} (hν : 0 ≤ ν) (k : Fin 4 → Fin (b ^ (m - i))) :
    ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => condMeanSymbol b i m ν p.1 p.2 k) {p | 0 < p.1} := by
  have hs : 0 < ((b : ℝ) ^ (m - i)) ^ 2 := pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _
  let Q := ℝ × (Fin 4 → ℝ)
  let U : Set Q := {p | 0 < p.1}
  let g (p : Q) := (p.1 / ((b : ℝ) ^ (m - i)) ^ 2, aliasMomentum (b ^ (m - i)) p.2 k)
  have hc : Continuous g := by
    exact (continuous_fst.div_const _).prodMk (by unfold aliasMomentum; fun_prop)
  have hm : Set.MapsTo g U U := fun _ hp => div_pos hp hs
  have hc' : ContinuousOn (fun p : Q => refSymbol b i ν (g p).1 (g p).2) U :=
    (covariance_continuous hb i hν).comp (f := g) hc.continuousOn hm
  have hw : ContinuousOn (fun p : Q => aliasF (b ^ (m - i)) p.2 k) U :=
    ((weight_continuous _ hb.pow k).comp continuous_snd).continuousOn
  have hd : ContinuousOn (fun p : Q => refSymbol b m ν p.1 p.2) U :=
    covariance_continuous hb m hν
  exact (hw.mul hc').div hd (fun p hp => (refZ4_cov_pos m hν hp p.2).ne')

/-- The conditional mean varies continuously with positive mass. -/
public theorem mean_continuousAt {b : ℕ} [NeZero b] (hb : Odd b) (i m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x y : Site) :
    ContinuousAt (fun u => condMeanZ4 b i m ν u x y) t := by
  let F (u : ℝ) (q : Fin 4 → ℝ) :=
    ∑ k : Fin 4 → Fin (b ^ (m - i)), condMeanSymbol b i m ν u q k *
      Real.cos (∑ j, aliasMomentum (b ^ (m - i)) q k j *
        ((x j : ℝ) - ((b ^ (m - i) : ℕ) : ℝ) * (y j : ℝ)))
  have hF : ContinuousOn F.uncurry {p | 0 < p.1} := by
    unfold F Function.uncurry
    refine continuousOn_finsetSum _ fun k _ => (mean_continuous hb i m hν k).mul ?_
    apply Continuous.continuousOn
    unfold aliasMomentum
    fun_prop
  let G (u : ℝ) (q : Fin 4 → ℝ) := F (max (t / 2) u) q
  let g (p : ℝ × (Fin 4 → ℝ)) := (max (t / 2) p.1, p.2)
  have hg : Continuous g := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hG : Continuous G.uncurry :=
    hF.comp_continuous (f := g) hg (fun p => (half_pos ht).trans_le (le_max_left _ p.1))
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hh := (continuous_parametric_integral_of_continuous (μ := volume) hG hc).continuousAt (x := t)
  unfold condMeanZ4
  apply ContinuousAt.const_mul
  apply hh.congr
  filter_upwards [Ioi_mem_nhds (half_lt_self ht)] with u hu
  simp only [G, max_eq_right hu.le, F]

private noncomputable def massSlope (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  (∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k ^ 2) /
    refSymbol b m ν t q ^ 2

private theorem slope_continuous {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => massSlope b m ν p.1 p.2) {p | 0 < p.1} := by
  unfold massSlope
  apply ContinuousOn.div _ ((covariance_continuous hb m hν).pow 2)
    (fun p hp => pow_ne_zero _ (refZ4_cov_pos m hν hp p.2).ne')
  refine continuousOn_finsetSum _ fun k _ =>
    (((weight_continuous (b ^ m) hb.pow k).comp continuous_snd).pow 2).continuousOn.div
      ((energy_continuous _ _ _).pow 2).continuousOn
      (fun p hp => pow_ne_zero _ (energy_pos ν p.1 p.2 k hν hp).ne')

private theorem inv_hasDeriv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 ≤ ν) (ht : 0 < t) (q : Fin 4 → ℝ) :
    HasDerivAt (fun u => (refSymbol b m ν u q)⁻¹) (massSlope b m ν t q) t := by
  have hC : HasDerivAt (fun u => refSymbol b m ν u q)
      (-(∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 / aliasA (b ^ m) ν t q k ^ 2)) t := by
    unfold refSymbol
    rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro k _
    have ha : HasDerivAt (fun u => aliasA (b ^ m) ν u q k) 1 t := by
      unfold aliasA
      exact (hasDerivAt_id t).const_add _
    convert (hasDerivAt_const t (aliasF (b ^ m) q k ^ 2)).div ha
      (energy_pos ν t q k hν ht).ne' using 1
    ring
  change HasDerivAt ((fun u => refSymbol b m ν u q)⁻¹) (massSlope b m ν t q) t
  simpa only [massSlope, neg_neg] using hC.inv (refZ4_cov_pos m hν ht q).ne'

/-- The precision integral is differentiable in an open neighborhood of any positive mass. -/
public theorem inv_differentiableAt {b : ℕ} [NeZero b] (hb : Odd b) (m : ℕ)
    {ν t : ℝ} (hν : 0 ≤ ν) (ht : 0 < t) (x : Site) :
    DifferentiableAt ℝ (fun u => refInvZ4 b m ν u x) t := by
  let F (v : ℝ) (q : Fin 4 → ℝ) := (refSymbol b m ν v q)⁻¹ * Real.cos (momentumDot q x)
  let D (v : ℝ) (q : Fin 4 → ℝ) := massSlope b m ν v q * Real.cos (momentumDot q x)
  let S := Set.Icc (t / 2) (t + 1)
  have hn : S ∈ 𝓝 t := Icc_mem_nhds (half_lt_self ht) (by linarith)
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  let U : Set (ℝ × (Fin 4 → ℝ)) := {p | 0 < p.1}
  have hw : Continuous (fun p : ℝ × (Fin 4 → ℝ) => Real.cos (momentumDot p.2 x)) := by
    unfold momentumDot
    fun_prop
  have hC : ContinuousOn (fun p : ℝ × (Fin 4 → ℝ) => refSymbol b m ν p.1 p.2) U :=
    covariance_continuous hb m hν
  have hSF : ContinuousOn F.uncurry U :=
    (hC.inv₀ (fun p hp => (refZ4_cov_pos m hν hp p.2).ne')).mul hw.continuousOn
  have hSD : ContinuousOn D.uncurry U :=
    (slope_continuous hb m hν).mul hw.continuousOn
  have hsub : S ×ˢ momentumBox ⊆ {p : ℝ × (Fin 4 → ℝ) | 0 < p.1} :=
    fun p hp => (half_pos ht).trans_le hp.1.1
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn (hSD.mono hsub)
  have hF {v : ℝ} (hv : 0 < v) : Continuous (F v) := by
    exact hSF.comp_continuous (f := fun q => (v, q))
      (continuous_const.prodMk continuous_id) (fun _ => hv)
  have hD : Continuous (D t) :=
    hSD.comp_continuous (f := fun q => (t, q)) (continuous_const.prodMk continuous_id) (fun _ => ht)
  have : IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict momentumBox) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt hc.measure_lt_top⟩
  have hq : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, q ∈ momentumBox :=
    self_mem_ae_restrict hc.measurableSet
  have hpos : ∀ᶠ v in 𝓝 t, 0 < v := Ioi_mem_nhds ht
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (μ := volume.restrict momentumBox) (bound := fun _ => K) hn
    (hpos.mono fun _ hv => (hF hv).aestronglyMeasurable)
    ((hF ht).continuousOn.integrableOn_compact hc) hD.aestronglyMeasurable
    (hq.mono fun q hq v hv => hK (v, q) ⟨hv, hq⟩)
    (integrable_const _) (Eventually.of_forall fun q v hv =>
      (inv_hasDeriv m hν ((half_pos ht).trans_le hv.1) q).mul_const (Real.cos (momentumDot q x)))
  exact (hh.2.const_mul _).differentiableAt

end Phi44.Proofs.RefZ4MassSmooth
