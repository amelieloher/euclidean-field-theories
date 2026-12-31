module

public import SigmaModel.Proofs.Point.FreeHeat.Geometry
public import SigmaModel.Proofs.Point.FreeHeat.Density
public import SigmaModel.Proofs.Bg.Laws.Tower.Disintegration

/-! # PointFreeMarginal, L7400, L7458–L7463 and survey §3.3.
The uniform density comparison holds in both directions. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

namespace FreeHeat

open FormCalc Bg Bg.CostSmooth

variable {n t w m : ℕ}

/-- The normalized free law is the exponential law of the normalized pair potential. -/
theorem freeLaw_eq (hn : 0 < n) (β : ℝ) (I : Finset (Site t w)) :
    rangeFreeLaw (n := n) β I = expLaw (normalizedPotential
      (pairPotential β (bondCount (Subtype.val : I → Site t w)) (fun _ => 0))) := by
  unfold rangeFreeLaw
  apply normalize_expLaw_eq hn
  unfold pairPotential
  fun_prop

/-- Uniform two-sided conditional/free-law comparison on every square. -/
theorem conditional_comparison (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β)
    (o : Site t w) (m : ℕ) (η : Config (Site t w) n) :
    let I := square o m
    let c := ENNReal.ofReal (Real.exp (32 * β * m))
    condLaw β I η ≤ c • rangeFreeLaw β I ∧
      rangeFreeLaw β I ≤ c • condLaw β I η := by
  dsimp only
  let I := square o m
  let U := pairPotential β (bondCount (Subtype.val : I → Site t w)) (exteriorField I η)
  let V : (I → Amb n) → ℝ :=
    pairPotential β (bondCount (Subtype.val : I → Site t w)) (fun _ => 0)
  have hU : Continuous U := by unfold U pairPotential; fun_prop
  have hdiff (q : Config I n) : |U (ambient q) - V (ambient q)| ≤ 16 * β * m := by
    have he : U (ambient q) - V (ambient q) =
        -β * ∑ x : I, inner ℝ (exteriorField I η x) (q x : Amb n) := by
      simp only [U, V, pairPotential, inner_zero_left, Finset.sum_const_zero, add_zero, ambient]
      ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg hβ]
    calc
      _ ≤ β * (16 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (exterior_energy_bound o η q) hβ
      _ = _ := by ring
  have huv := expLaw_le_of_abs_sub_le hdiff
  have hvu := expLaw_le_of_abs_sub_le (U := V) (V := U) (B := 16 * β * m)
    (fun q => by rw [abs_sub_comm]; exact hdiff q)
  have hcond : condLaw β I η = normalize (expLaw U) := by
    rw [condLaw_normalizedPotential hn, normalize_expLaw_eq hn U hU]
  have hc0 : ENNReal.ofReal (Real.exp (16 * β * m)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hc : ENNReal.ofReal (Real.exp (16 * β * m)) ^ 2 =
      ENNReal.ofReal (Real.exp (32 * β * m)) := by
    rw [pow_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  change condLaw β I η ≤ _ • normalize (expLaw V) ∧
    normalize (expLaw V) ≤ _ • condLaw β I η
  rw [hcond, ← hc]
  exact ⟨normalize_le_of_two_sided hc0 ENNReal.ofReal_ne_top huv hvu,
    normalize_le_of_two_sided hc0 ENNReal.ofReal_ne_top hvu huv⟩

/-- The marginal of any Gibbs law is comparable to the free law on the square. -/
theorem marginal_comparison (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β)
    (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ] (hμ : IsGibbsLaw β μ)
    (o : Site t w) (m : ℕ) :
    let I := square o m
    let c := ENNReal.ofReal (Real.exp (32 * β * m))
    μ.map I.restrict ≤ c • rangeFreeLaw β I ∧
      rangeFreeLaw β I ≤ c • μ.map I.restrict := by
  dsimp only
  let I := square o m
  let ν := rangeFreeLaw (n := n) β I
  let c := ENNReal.ofReal (Real.exp (32 * β * m))
  obtain ⟨κ, hκ, he, hj⟩ := CondLawDisintegration.proof n t w hn β I
  have hx : Measurable (exterior I : Config (Site t w) n → _) :=
    Measurable.of_eval fun x => measurable_pi_apply (x : Site t w)
  have hr : Measurable (I.restrict : Config (Site t w) n → Config I n) :=
    Finset.measurable_restrict I
  have heval (s : Set (Config I n)) (hs : MeasurableSet s) :
      μ.map I.restrict s = ∫⁻ q, condLaw β I q s ∂μ := by
    have h := congrArg (fun M : Measure
      (Config {x : Site t w // x ∉ I} n × Config I n) => M (Set.univ ×ˢ s))
      (hj μ (hμ.2 I))
    rw [Measure.compProd_apply_prod MeasurableSet.univ hs, Measure.restrict_univ,
      lintegral_map (κ.measurable_coe hs) hx,
      Measure.map_apply (hx.prodMk hr) (MeasurableSet.univ.prod hs)] at h
    simpa only [he, Set.mk_preimage_prod, Set.preimage_univ, Set.univ_inter,
      Measure.map_apply hr hs] using h.symm
  constructor
  · apply Measure.le_iff.mpr
    intro s hs
    change μ.map I.restrict s ≤ (c • ν) s
    rw [heval s hs]
    calc
      _ ≤ ∫⁻ _q, (c • ν) s ∂μ := lintegral_mono fun q =>
        (conditional_comparison hn hβ o m q).1 s
      _ = _ := by simp
  · apply Measure.le_iff.mpr
    intro s hs
    change ν s ≤ (c • μ.map I.restrict) s
    rw [Measure.smul_apply, smul_eq_mul, heval s hs, ← lintegral_const_mul'']
    calc
      ν s = ∫⁻ _q, ν s ∂μ := by simp
      _ ≤ _ := lintegral_mono fun q => (conditional_comparison hn hβ o m q).2 s
    exact ((κ.measurable_coe hs).comp hx).aemeasurable.congr
      (Filter.Eventually.of_forall fun q => congrArg (fun M => M s) (he q))

end FreeHeat

theorem PointFreeMarginal.proof : PointFreeMarginal.Stmt := by
  refine ⟨32, by norm_num, ?_⟩
  intro n t w hn _ _ β hβ μ _ hμ o m
  exact (FreeHeat.marginal_comparison (by omega) hβ.le μ hμ o m).1

end SigmaModel
