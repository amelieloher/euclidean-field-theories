module

public import SigmaModel.Proofs.Point.FreeHeat.WeakTest

/-! The free-box adjoint equation tested against the conditional density,
for PointFreeGenerator, L239–L246 and L7458–L7463. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.FreeHeat

open Bg FormCalc

noncomputable section

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} {ν : Measure (Config ι n)} [IsFiniteMeasure ν]

/-- The weak equation on a finite spin product, expressed through a smooth test. -/
private theorem weak_integral {d : FormL2 ν} {h : FunL2 ν}
    (ha : GraphAdjoint (gradGraph ν) d h) (F : LocalFun ι n) :
    (∫ q, star (h q) * F.val q ∂ν) =
      ∫ q, ∑ x : ι, ⟪d (q, x), F.grad q x⟫_ℂ ∂ν := by
  obtain ⟨a, e, ha', he', hg⟩ := exists_local_pair (ν := ν) F
  have hscalar : ⟪h, a⟫_ℂ = ∫ q, star (h q) * F.val q ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha'] with q hq
    rw [hq, RCLike.inner_apply]
    exact mul_comm _ _
  have hform : ⟪d, e⟫_ℂ = ∫ q, ∑ x : ι, ⟪d (q, x), F.grad q x⟫_ℂ ∂ν := by
    rw [L2.inner_def]
    have he : (fun z => ⟪d z, e z⟫_ℂ) =ᵐ[ν.prod Measure.count]
        fun z => ⟪d z, F.grad z.1 z.2⟫_ℂ :=
      he'.mono fun z hz => congrArg (fun w => ⟪d z, w⟫_ℂ) hz
    rw [integral_congr_ae he, integral_prod _ ((L2.integrable_inner d e).congr he)]
    simp_rw [integral_count]
  rw [← hscalar, ← hform]
  exact ha _ hg

omit [MeasurableSingletonClass ι] [IsFiniteMeasure ν] in
/-- In pairing a weighted gradient with a tangent field, the normal component cancels. -/
private theorem weighted_inner (β c : ℝ) (g : ι → Amb n) (F : LocalFun ι n)
    (d : FormL2 ν) (q : Config ι n) (x : ι)
    (ht : ∑ i, ((q x : Amb n) i : ℂ) * d (q, x) i = 0) :
    ⟪d (q, x), (weightedTest β c g F).grad q x⟫_ℂ =
      (fieldWeight β c g (ambient q) : ℂ) *
        (⟪d (q, x), F.grad q x⟫_ℂ +
          (β : ℂ) * star (∑ i : Fin n, (g x i : ℂ) * d (q, x) i) * F.val q) := by
  have hs : ∑ i, ((q x : Amb n) i : ℂ) * star (d (q, x) i) = 0 := by
    have hh := congrArg (starRingEnd ℂ) ht
    simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero, Complex.star_def] using hh
  simp only [PiLp.inner_apply, RCLike.inner_apply, weightedTest_grad,
    Complex.ofReal_mul, Complex.ofReal_sub, star_sum, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hz : (∑ i : Fin n, (starRingEnd ℂ) (d (q, x) i) * ((q x : Amb n) i : ℂ)) = 0 := by
    simpa only [← Complex.star_def, mul_comm] using hs
  -- Collect the coefficient of the normal component before using tangentiality.
  calc
    _ = (fieldWeight β c g (ambient q) : ℂ) *
        (∑ i : Fin n, F.grad q x i * (starRingEnd ℂ) (d (q, x) i)) +
        ((fieldWeight β c g (ambient q) : ℂ) * (β : ℂ) * F.val q) *
        (∑ i : Fin n, (g x i : ℂ) * (starRingEnd ℂ) (d (q, x) i)) -
        ((fieldWeight β c g (ambient q) : ℂ) * (β : ℂ) * F.val q *
          (inner ℝ (g x) (q x : Amb n) : ℂ)) *
        (∑ i : Fin n, (starRingEnd ℂ) (d (q, x) i) * ((q x : Amb n) i : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        PiLp.inner_apply, RCLike.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [hz, mul_zero, sub_zero]
      have he : (∑ i : Fin n, (g x i : ℂ) * (starRingEnd ℂ) (d (q, x) i)) =
          ∑ i : Fin n, (starRingEnd ℂ) (d (q, x) i) * (g x i : ℂ) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [he]
      ring

end

noncomputable section

variable {n t w : ℕ} (I : Finset (Site t w)) (β : ℝ)

private theorem weight_density_integral (c : ℝ) (g : I → Amb n)
    (ν : Measure (Config I n)) (F : Config I n → ℂ) :
    (∫ q, F q ∂ν.withDensity (fun q =>
      ENNReal.ofReal (fieldWeight β c g (ambient q)))) =
      ∫ q, (fieldWeight β c g (ambient q) : ℂ) * F q ∂ν := by
  let W (q : Config I n) : NNReal := Real.toNNReal (fieldWeight β c g (ambient q))
  have hm : Measurable W := by
    unfold W fieldWeight ambient
    fun_prop
  have hW (q : Config I n) : 0 ≤ fieldWeight β c g (ambient q) := Real.exp_nonneg _
  rw [show (fun q : Config I n => ENNReal.ofReal (fieldWeight β c g (ambient q))) =
    fun q => (W q : ENNReal) from rfl, integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  change ((W q : ℝ) : ℂ) * F q = _
  rw [Real.coe_toNNReal _ (hW q)]

/-- The weak generator equation on each conditional fibre after inserting the density. -/
theorem conditional_weak (hn : 0 < n) (o : Site t w) (m : ℕ)
    (η : Config (Site t w) n) (F : LocalFun (square o m) n)
    {f h : FunL2 (rangeFreeLaw (n := n) β (square o m))}
    {d : FormL2 (rangeFreeLaw (n := n) β (square o m))}
    (hg : WithLp.toLp 2 (f, d) ∈ gradGraph (rangeFreeLaw β (square o m)))
    (ha : GraphAdjoint (gradGraph (rangeFreeLaw β (square o m))) d h) :
    let Q := square o m
    ∫ q, star (h q - (β : ℂ) * ∑ x : Q, ∑ i : Fin n,
      (exteriorField Q η x i : ℂ) * d (q, x) i) * F.val q -
      ∑ x : Q, ⟪d (q, x), F.grad q x⟫_ℂ ∂condLaw β Q η = 0 := by
  dsimp only
  let Q := square o m
  let ν := rangeFreeLaw (n := n) β Q
  have : IsProbabilityMeasure ν := by
    rw [show ν = rangeFreeLaw β Q from rfl, freeLaw_eq hn β Q]
    apply Bg.CostSmooth.normalizedLaw_probability hn
    unfold pairPotential
    fun_prop
  let g := exteriorField Q η
  obtain ⟨c, hc⟩ := conditional_density hn β Q η
  let G := weightedTest β c g F
  have hs := weak_integral ha G
  have hz : (∫ q, star (h q) * G.val q - ∑ x : Q, ⟪d (q, x), G.grad q x⟫_ℂ ∂ν) = 0 := by
    obtain ⟨a, e, h₁, h₂, _⟩ := exists_local_pair (ν := ν) G
    have h1 : Integrable (fun q => star (h q) * G.val q) ν := by
      apply (L2.integrable_inner h a).congr
      filter_upwards [h₁] with q hq
      rw [hq, RCLike.inner_apply]
      exact mul_comm _ _
    have h2 : Integrable (fun q => ∑ x : Q, ⟪d (q, x), G.grad q x⟫_ℂ) ν := by
      have he : (fun z => ⟪d z, e z⟫_ℂ) =ᵐ[ν.prod Measure.count]
          fun z => ⟪d z, G.grad z.1 z.2⟫_ℂ :=
        h₂.mono fun z hz => congrArg (fun w => ⟪d z, w⟫_ℂ) hz
      simpa only [integral_count] using ((L2.integrable_inner d e).congr he).integral_prod_left
    rw [integral_sub h1 h2, hs, sub_self]
  rw [hc, weight_density_integral Q β]
  rw [← hz]
  apply integral_congr_ae
  filter_upwards [gradient_tangent hn hg] with q hq
  simp only [G, weightedTest_val, weighted_inner β c g F d q _ (hq _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, star_sub,
    star_mul, star_sum, Complex.star_def, Complex.conj_ofReal, g]
  ring

end

end SigmaModel.FreeHeat


