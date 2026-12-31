module

public import KPZ.Defs.SHF.Polymer
public import KPZ.Proofs.SHF.Polymer.ProductLaw
public import KPZ.Proofs.SHF.Polymer.PiecesMean
public import KPZ.Proofs.SHF.Polymer.Chain
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integrand of the flow with gaps, and its truncation

Source: `paper-shf/sections/07-polymer.tex:8-12` ((e.flow.gaps)) and the proof of Lemma 7.1
(`07-polymer.tex:39-45`): "`N^ς(ψ)` and `N^{*,ς}(ψ)` are the integrals against these product
measures of the bounded continuous function
`Φ' = p_1(x_0) ψ(x_0,…,x_m) p_1(x_m) ∏ p_ς(x_i'-x_{i-1})`
… for every `λ > 0` there is such an `h` for which the integral of `|Φ'|(1-h)` has a mean of at
most `λ`."

For times `t_0 < … < t_{m+1}` with gaps larger than `ς > 0`:
* `gapIntervals`: the pieces `[t_0, t_1]`, `[t_i + ς, t_{i+1}]`; `gapPieces Z ς t` is the product of
  the pieces of `Z` on them (`gapPieces_eq`), and they are disjoint (`disjoint_gapIntervals`);
* `gapIntegrand b ς ψ`: the integrand of `gapIntegral`, continuous for continuous `ψ`, and bounded
  by `‖ψ‖ chainR` where `ofReal chainR = chainWeight m b b ς 0 0` (the chain of heat kernels of
  `Chain.lean`);
* `cut R z = ∏_i χ_R(z_i)`, compactly supported cut-offs with values in `[0, 1]`, equal to one where
  all `|z_i| ≤ R`;
* `gap_pathwise`: if `∫ chainWeight dμ < ∞`, the integrals of `gapIntegrand ψ · cut R` tend to the
  integral of `gapIntegrand ψ` as `R → ∞`, with an error at most `‖ψ‖ ∫ chainWeight (1 - cut R) dμ`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction CompactlySupported

namespace KPZ.SHF.PolymerProof

variable {m : ℕ}

section Intervals

variable (ς : ℝ) (t : Fin (m + 2) → ℝ) (hgap : ∀ i : Fin (m + 1), ς < t i.succ - t i.castSucc)
  (hς : 0 < ς)

/-- The intervals `[t_0, t_1]` and `[t_i + ς, t_{i+1}]`, `1 ≤ i ≤ m`. -/
@[expose] public def gapIntervals : Fin (m + 1) → TimeInterval := fun i =>
  ⟨(if i = 0 then t 0 else t i.castSucc + ς, t i.succ), by
    have h := hgap i
    split_ifs with hi
    · subst hi
      simp only [Fin.castSucc_zero] at h
      dsimp only
      linarith
    · dsimp only
      linarith⟩

public theorem gapPieces_eq {Ω : Type*} (Z : Flow Ω) (ω : Ω) :
    gapPieces Z ς t ω = piecesMeasure Z (gapIntervals ς t hgap hς) ω := rfl

public theorem disjoint_gapIntervals (hmono : StrictMono t) :
    DisjointIntervals (gapIntervals ς t hgap hς) := by
  have key : ∀ i j : Fin (m + 1), i < j →
      Disjoint (Icc (gapIntervals ς t hgap hς i).1.1 (gapIntervals ς t hgap hς i).1.2)
        (Icc (gapIntervals ς t hgap hς j).1.1 (gapIntervals ς t hgap hς j).1.2) := by
    intro i j hij
    have hj : j ≠ 0 := fun h => by simp [h] at hij
    have hle : t i.succ ≤ t j.castSucc := hmono.monotone (by
      rw [Fin.le_iff_val_le_val]
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact hij)
    refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
    simp only [gapIntervals, hj, ite_false, mem_Icc] at hx1 hx2
    linarith [hx1.2, hx2.1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

end Intervals

section Integrand

variable (b ς : ℝ)

/-- The integrand of `gapIntegral`. -/
@[expose] public noncomputable def gapIntegrand (ψ : (Fin (m + 2) → Plane) → ℝ)
    (z : Fin (m + 1) → Plane × Plane) : ℝ :=
  heatKernel b (gapPositions z 0) * ψ (gapPositions z) *
    heatKernel b (gapPositions z (Fin.last (m + 1))) *
    ∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2)

public theorem gapIntegral_eq {Ω : Type*} (Z : Flow Ω) (t : Fin (m + 2) → ℝ)
    (ψ : (Fin (m + 2) → Plane) → ℝ) (ω : Ω) :
    gapIntegral Z b ς t ψ ω = ∫ z, gapIntegrand b ς ψ z ∂(gapPieces Z ς t ω) := rfl

/-- The chain of heat kernels, as a real function. -/
@[expose] public noncomputable def chainR (z : Fin (m + 1) → Plane × Plane) : ℝ :=
  heatKernel b ((z 0).1) * (∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2)) *
    heatKernel b ((z (Fin.last m)).2)

theorem gapPositions_zero (z : Fin (m + 1) → Plane × Plane) : gapPositions z 0 = (z 0).1 :=
  Fin.cons_zero _ _

theorem gapPositions_last (z : Fin (m + 1) → Plane × Plane) :
    gapPositions z (Fin.last (m + 1)) = (z (Fin.last m)).2 := by
  rw [← Fin.succ_last]
  exact Fin.cons_succ _ _ _

public theorem continuous_gapPositions :
    Continuous (gapPositions : (Fin (m + 1) → Plane × Plane) → Fin (m + 2) → Plane) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [gapPositions, Fin.cons_zero]
    exact continuous_fst.comp (continuous_apply 0)
  · simp only [gapPositions, Fin.cons_succ]
    exact continuous_snd.comp (continuous_apply j)

theorem continuous_heatKernel' (s : ℝ) : Continuous (heatKernel s) := by
  unfold heatKernel
  fun_prop

public theorem continuous_gapIntegrand {ψ : (Fin (m + 2) → Plane) → ℝ} (hψ : Continuous ψ) :
    Continuous (gapIntegrand b ς ψ) := by
  unfold gapIntegrand
  refine Continuous.mul (Continuous.mul (Continuous.mul ?_ (hψ.comp continuous_gapPositions))
    ?_) (continuous_finsetProd _ fun i _ => ?_)
  · exact (continuous_heatKernel' b).comp ((continuous_apply 0).comp continuous_gapPositions)
  · exact (continuous_heatKernel' b).comp
      ((continuous_apply (Fin.last (m + 1))).comp continuous_gapPositions)
  · exact (continuous_heatKernel' ς).comp ((continuous_fst.comp (continuous_apply _)).sub
      (continuous_snd.comp (continuous_apply _)))

public theorem continuous_chainR : Continuous (chainR (m := m) b ς) := by
  unfold chainR
  refine Continuous.mul (Continuous.mul ?_ (continuous_finsetProd _ fun i _ => ?_)) ?_
  · exact (continuous_heatKernel' b).comp (continuous_fst.comp (continuous_apply 0))
  · exact (continuous_heatKernel' ς).comp ((continuous_fst.comp (continuous_apply _)).sub
      (continuous_snd.comp (continuous_apply _)))
  · exact (continuous_heatKernel' b).comp (continuous_snd.comp (continuous_apply _))

variable {b ς}

theorem heat_nonneg {s : ℝ} (hs : 0 < s) (x : Plane) : 0 ≤ heatKernel s x :=
  (Foundations.HeightHeat.kernel_pos hs x).le

public theorem chainR_nonneg (hb : 0 < b) (hς : 0 < ς) (z : Fin (m + 1) → Plane × Plane) :
    0 ≤ chainR b ς z :=
  mul_nonneg (mul_nonneg (heat_nonneg hb _) (Finset.prod_nonneg fun _ _ => heat_nonneg hς _))
    (heat_nonneg hb _)

public theorem ofReal_chainR (hb : 0 < b) (hς : 0 < ς) (z : Fin (m + 1) → Plane × Plane) :
    ENNReal.ofReal (chainR b ς z) = chainWeight m b b ς 0 0 z := by
  unfold chainR chainWeight
  rw [ENNReal.ofReal_mul (mul_nonneg (heat_nonneg hb _)
      (Finset.prod_nonneg fun i _ => heat_nonneg hς _)),
    ENNReal.ofReal_mul (heat_nonneg hb _), ENNReal.ofReal_prod_of_nonneg
      fun i _ => heat_nonneg hς _, sub_zero, zero_sub]
  congr 2
  simp only [heatKernel, norm_neg]

public theorem abs_gapIntegrand_le (hb : 0 < b) (hς : 0 < ς) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ)
    (z : Fin (m + 1) → Plane × Plane) : |gapIntegrand b ς ψ z| ≤ ‖ψ‖ * chainR b ς z := by
  unfold gapIntegrand chainR
  rw [gapPositions_zero, gapPositions_last]
  have h1 := heat_nonneg hb (z 0).1
  have h2 := heat_nonneg hb (z (Fin.last m)).2
  have h3 : 0 ≤ ∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2) :=
    Finset.prod_nonneg fun i _ => heat_nonneg hς _
  have hψ : |ψ (gapPositions z)| ≤ ‖ψ‖ := by
    rw [← Real.norm_eq_abs]
    exact ψ.norm_coe_le_norm _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3]
  calc heatKernel b (z 0).1 * |ψ (gapPositions z)| * heatKernel b (z (Fin.last m)).2 *
        ∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2)
      ≤ heatKernel b (z 0).1 * ‖ψ‖ * heatKernel b (z (Fin.last m)).2 *
        ∏ i : Fin m, heatKernel ς ((z i.succ).1 - (z i.castSucc).2) := by gcongr
    _ = _ := by ring

end Integrand

section Cut

/-- A choice of cut-offs `χ_R`: one on the closed ball of radius `R`, values in `[0, 1]`. -/
public noncomputable def cutoff (R : ℝ) : C_c(Plane × Plane, ℝ) := (exists_cutoff R).choose

public theorem cutoff_spec (R : ℝ) : EqOn (cutoff R) 1 (Metric.closedBall 0 R) ∧
    ∀ x, cutoff R x ∈ Icc (0 : ℝ) 1 :=
  ⟨(exists_cutoff R).choose_spec.1, (exists_cutoff R).choose_spec.2.2⟩

/-- The cut-off `∏_i χ_R(z_i)` on `(ℝ² × ℝ²)^{m+1}`. -/
@[expose] public noncomputable def cut (R : ℝ) (z : Fin (m + 1) → Plane × Plane) : ℝ :=
  prodTest (fun _ => cutoff R) z

public theorem cut_mem (R : ℝ) (z : Fin (m + 1) → Plane × Plane) :
    cut R z ∈ Icc (0 : ℝ) 1 := by
  unfold cut prodTest
  exact ⟨Finset.prod_nonneg fun i _ => ((cutoff_spec R).2 _).1,
    Finset.prod_le_one₀ (fun _ _ => ((cutoff_spec R).2 _).1) fun _ _ => ((cutoff_spec R).2 _).2⟩

public theorem continuous_cut (R : ℝ) :
    Continuous (cut (m := m) R) ∧ HasCompactSupport (cut (m := m) R) :=
  continuous_and_hasCompactSupport_of_mem_prodSpan (prodTest_mem_prodSpan _)

public theorem eventually_cut_eq_one (z : Fin (m + 1) → Plane × Plane) :
    ∀ᶠ R : ℕ in atTop, cut (R : ℝ) z = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  filter_upwards [eventually_ge_atTop N] with R hR
  refine prodTest_const_eq_one (cutoff_spec R).1 fun i => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_pi_norm z i).trans (hN.trans (by exact_mod_cast hR))

end Cut

section Pathwise

variable {b ς : ℝ} (hb : 0 < b) (hς : 0 < ς)

include hb hς in
/-- **The truncation, pathwise.** If `∫ chainWeight dμ < ∞`: the integrals of `gapIntegrand ψ`
and of `gapIntegrand ψ · cut R` exist, differ by at most `‖ψ‖ ∫ chainWeight (1 - cut R) dμ`, and
the latter tend to the former. -/
public theorem gap_pathwise {μ : Measure (Fin (m + 1) → Plane × Plane)}
    (hfin : ∫⁻ z, chainWeight m b b ς 0 0 z ∂μ < ⊤) (ψ : (Fin (m + 2) → Plane) →ᵇ ℝ) :
    Integrable (gapIntegrand b ς ψ) μ ∧
    (∀ R : ℝ, ENNReal.ofReal |∫ z, gapIntegrand b ς ψ z * cut R z ∂μ -
        ∫ z, gapIntegrand b ς ψ z ∂μ| ≤
      ENNReal.ofReal ‖ψ‖ * ∫⁻ z, chainWeight m b b ς 0 0 z * ENNReal.ofReal (1 - cut R z) ∂μ) ∧
    Tendsto (fun R : ℕ => ∫ z, gapIntegrand b ς ψ z * cut (R : ℝ) z ∂μ) atTop
      (𝓝 (∫ z, gapIntegrand b ς ψ z ∂μ)) := by
  have hcR : Integrable (chainR b ς) μ := by
    refine ⟨(continuous_chainR b ς).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (chainR_nonneg hb hς))]
    simp_rw [ofReal_chainR hb hς]
    exact hfin
  have hgm := (continuous_gapIntegrand b ς ψ.continuous).aestronglyMeasurable (μ := μ)
  have hint : Integrable (gapIntegrand b ς ψ) μ :=
    (hcR.const_mul ‖ψ‖).mono' hgm (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_gapIntegrand_le hb hς ψ z)
  have hcutm : ∀ R : ℝ, AEStronglyMeasurable (fun z => gapIntegrand b ς ψ z * cut R z) μ :=
    fun R => hgm.mul (continuous_cut R).1.aestronglyMeasurable
  have hcutle : ∀ R : ℝ, ∀ z, ‖gapIntegrand b ς ψ z * cut R z‖ ≤ ‖gapIntegrand b ς ψ z‖ := by
    intro R z
    rw [norm_mul]
    have := cut_mem R z
    rw [Real.norm_eq_abs (cut R z), abs_of_nonneg this.1]
    exact mul_le_of_le_one_right (norm_nonneg _) this.2
  have hint' : ∀ R : ℝ, Integrable (fun z => gapIntegrand b ς ψ z * cut R z) μ := fun R =>
    hint.mono (hcutm R) (Eventually.of_forall (hcutle R))
  refine ⟨hint, fun R => ?_, ?_⟩
  · rw [← integral_sub (hint' R) hint, ← Real.enorm_eq_ofReal_abs]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    have hc := cut_mem R z
    rw [Real.enorm_eq_ofReal_abs, ← ofReal_chainR hb hς,
      ← ENNReal.ofReal_mul (chainR_nonneg hb hς z), ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : gapIntegrand b ς ψ z * cut R z - gapIntegrand b ς ψ z =
        -(gapIntegrand b ς ψ z * (1 - cut R z)) := by ring
    rw [he, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 hc.2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_gapIntegrand_le hb hς ψ z) (sub_nonneg.2 hc.2)
  · refine tendsto_integral_of_dominated_convergence (fun z => ‖gapIntegrand b ς ψ z‖)
      (fun R => hcutm R) hint.norm (fun R => Eventually.of_forall (hcutle R)) ?_
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cut_eq_one z] with R hR
    rw [hR, mul_one]

end Pathwise

end KPZ.SHF.PolymerProof
