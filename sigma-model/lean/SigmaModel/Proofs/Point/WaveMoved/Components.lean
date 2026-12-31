module

public import SigmaModel.Proofs.Point.WaveMoved.Estimate
public import SigmaModel.Proofs.Point.WaveMoved.Energy

/-! From the Hilbert wave difference to the componentwise L² difference (L7429–L7435). -/

public section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

namespace SigmaModel.WaveMoved

noncomputable section

variable {n t w : ℕ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]

local notation "Ω" => Config (Site t w) n
local notation "V" => RangeState μ

private theorem lp_enorm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} (a : Lp E 2 ν) :
    eLpNorm a 2 ν ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

/-- The scalar and finite-coordinate quotients are bounded by the squared norm in the full
wave Hilbert space. -/
theorem component_turn_bound {β : ℝ} (L : GibbsData β μ)
    (I : Finset (Site t w)) (y : Site t w) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (p : V) (a : I → Fin n → FunL2 μ) (ha : IsRangeComponents I p.snd a) :
    eLpNorm (fun q => p.fst (turn y g q) - p.fst q) 2 μ ^ 2 +
      ∑ x, ∑ i, eLpNorm (fun q => a x i (turn y g q) - a x i q) 2 μ ^ 2 ≤
      ENNReal.ofReal (‖pairMap (pullScalar L y g) (pullForm L y g) p - p‖ ^ 2) := by
  let f := pullScalar L y g p.fst - p.fst
  let d := pullForm L y g p.snd - p.snd
  have hf : f =ᵐ[μ] fun q => p.fst (turn y g q) - p.fst q := by
    filter_upwards [Lp.coeFn_sub (pullScalar L y g p.fst) p.fst,
      pullScalar_ae L y g p.fst] with q h₁ h₂
    exact h₁.trans (congrArg (fun z : ℂ => z - p.fst q) h₂)
  have hd (x : I) : ∀ᵐ q ∂μ, d (q, x.val) =
      p.snd (turn y g q, x.val) - p.snd (q, x.val) := by
    filter_upwards [(slice_quasi (μ := μ) x.val).ae_eq_comp
      (Lp.coeFn_sub (pullForm L y g p.snd) p.snd),
      (slice_quasi (μ := μ) x.val).ae_eq_comp (pullForm_ae L y g p.snd)] with q h₁ h₂
    simp only [Function.comp_apply, Pi.sub_apply, formTurn] at h₁ h₂
    exact h₁.trans (congrArg (fun v => v - p.snd (q, x.val)) h₂)
  have hcomp (x : I) (i : Fin n) : (fun q => a x i (turn y g q) - a x i q) =ᵐ[μ]
      fun q => d (q, x.val) i := by
    filter_upwards [ha x i, (turn_quasi L y g).ae_eq_comp (ha x i), hd x] with q h₁ h₂ h₃
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂, h₃, PiLp.sub_apply]
  rw [← eLpNorm_congr_ae hf, lp_enorm_sq, pairMap_apply]
  have hnorm : ‖WithLp.toLp 2 (pullScalar L y g p.fst, pullForm L y g p.snd) - p‖ ^ 2 =
      ‖f‖ ^ 2 + ‖d‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
  rw [hnorm, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  gcongr
  have hd_meas (x : I) (i : Fin n) :
      Measurable (fun q => ENNReal.ofReal (‖d (q, x.val) i‖ ^ 2)) :=
    (((PiLp.continuous_apply 2 _ i).measurable.comp
      ((Lp.stronglyMeasurable d).measurable.comp
        (measurable_id.prodMk measurable_const))).norm.pow_const 2).ennreal_ofReal
  have hnormComp (x : I) (i : Fin n) :
      eLpNorm (fun q => a x i (turn y g q) - a x i q) 2 μ ^ 2 =
        ∫⁻ q, ENNReal.ofReal (‖d (q, x.val) i‖ ^ 2) ∂μ := by
    rw [eLpNorm_congr_ae (hcomp x i)]
    apply CostAdjoint.eLpNorm_two_sq
    exact ((PiLp.continuous_apply 2 _ i).measurable.comp
      ((Lp.stronglyMeasurable d).measurable.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  simp_rw [hnormComp, ← lintegral_finsetSum _ (fun i _ => hd_meas _ i)]
  rw [← lintegral_finsetSum _ (fun x _ => Finset.measurable_fun_sum _ fun i _ => hd_meas x i)]
  have hm : Measurable (fun z : Ω × Site t w => ENNReal.ofReal (‖d z‖ ^ 2)) :=
    ((Lp.stronglyMeasurable d).measurable.norm.pow_const 2).ennreal_ofReal
  rw [lp_sq, lintegral_prod _ hm.aemeasurable]
  apply lintegral_mono
  intro q
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← PiLp.norm_sq_eq_of_L2]
  rw [lintegral_count]
  calc
    _ = ∑ x ∈ I, ENNReal.ofReal (‖d (q, x)‖ ^ 2) :=
      Finset.sum_coe_sort I (fun x => ENNReal.ofReal (‖d (q, x)‖ ^ 2))
    _ ≤ _ := ENNReal.sum_le_tsum I

end

end SigmaModel.WaveMoved
