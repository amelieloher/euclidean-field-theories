module

public import SigmaModel.Proofs.Grad.HistoryCoupling.Bounds
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Second moments on the joint law (towards `GradHistoryCoupling`, P2:L3557–3560)

The joint law is the composition of the compact coupling with the history kernel. A bound for
almost every value of the first coordinate gives the second moment on the joint law. The
remaining lemmas treat the change of velocity, the moving spins and the norms of the velocities.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.GradHistoryCoupling

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]

/-- The first marginal of a composition whose kernel has mass one almost everywhere. -/
theorem measurePreserving_fst_compProd (ν : Measure α) [SFinite ν] (κ : Kernel α β)
    [IsSFiniteKernel κ] (h : ∀ᵐ a ∂ν, κ a Set.univ = 1) :
    MeasurePreserving Prod.fst (ν.compProd κ) ν := by
  refine ⟨measurable_fst, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_fst hs, Measure.compProd_apply (measurable_fst hs),
    ← lintegral_indicator_one hs]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  by_cases has : a ∈ s
  · have e : Prod.mk a ⁻¹' (Prod.fst ⁻¹' s) = (Set.univ : Set β) :=
      Set.eq_univ_of_forall fun _ => has
    rw [e, ha, Set.indicator_of_mem has, Pi.one_apply]
  · have e : Prod.mk a ⁻¹' (Prod.fst ⁻¹' s) = (∅ : Set β) :=
      Set.eq_empty_of_forall_notMem fun _ h => has h
    rw [e, measure_empty, Set.indicator_of_notMem has]

/-- The second moment on a composition from a bound for each value of the first coordinate. -/
theorem memLp_compProd (ν : Measure α) [SFinite ν] (κ : Kernel α β) [IsSFiniteKernel κ]
    {f : α × β → E} (hf : AEStronglyMeasurable f (ν.compProd κ))
    (hfm : Measurable fun p => ‖f p‖) (G : α → ℝ) (hG : Integrable G ν) (hG0 : ∀ a, 0 ≤ G a)
    (h : ∀ᵐ a ∂ν, ∫⁻ b, ENNReal.ofReal (‖f (a, b)‖ ^ 2) ∂κ a ≤ ENNReal.ofReal (G a))
    {M : ℝ} (hM : 0 ≤ M) (hGM : ∫ a, G a ∂ν ≤ M ^ 2) :
    MemLp f 2 (ν.compProd κ) ∧ euclidLp (ν.compProd κ) 2 f ≤ M := by
  refine memLp_two_of_lintegral hf hM ?_
  rw [Measure.lintegral_compProd (hfm.pow_const 2).ennreal_ofReal]
  refine (lintegral_mono_ae h).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hG (.of_forall hG0)]
  exact ENNReal.ofReal_le_ofReal hGM

/-- The change of a velocity which is controlled block by block. -/
theorem memLp_compProd_block (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β)
    [IsSFiniteKernel κ] {X Y : Type*} [Fintype X] [DecidableEq Y] (idx : X → Y)
    (V : α × β → X → E) (v : α → X → E) (w : Y → E) (Hb : Y → ℝ) {C M k : ℝ} (hC : 0 ≤ C)
    (hk : 0 ≤ k) (x : X) (hH : 0 ≤ Hb (idx x))
    (hcard : ((Finset.univ.filter fun x' => idx x' = idx x).card : ℝ) ≤ C)
    (hm : AEStronglyMeasurable (fun p => V p x - v p.1 x) (ν.compProd κ))
    (hmn : Measurable fun p => ‖V p x - v p.1 x‖)
    (hv : ∀ x', MemLp (fun a => v a x') 2 ν)
    (hvb : ∀ x', idx x' = idx x → euclidLp ν 2 (fun a => v a x') ≤ M * Hb (idx x))
    (hw : ‖w (idx x)‖ ≤ Hb (idx x))
    (hbl : ∀ᵐ a ∂ν,
      Integrable (fun b => ∑ x', if idx x' = idx x then ‖V (a, b) x' - v a x'‖ ^ 2 else 0)
        (κ a) ∧
      (∫ b, ∑ x', (if idx x' = idx x then ‖V (a, b) x' - v a x'‖ ^ 2 else 0) ∂κ a) ≤
        k * (∑ x' ∈ Finset.univ.filter (fun x' => idx x' = idx x), ‖v a x'‖ ^ 2 +
          ‖w (idx x)‖ ^ 2)) :
    MemLp (fun p => V p x - v p.1 x) 2 (ν.compProd κ) ∧
      euclidLp (ν.compProd κ) 2 (fun p => V p x - v p.1 x) ≤
        Real.sqrt (k * (C * M ^ 2 + 1)) * Hb (idx x) := by
  set T := Finset.univ.filter fun x' => idx x' = idx x with hT
  have hsq : ∀ x', Integrable (fun a => ‖v a x'‖ ^ 2) ν := fun x' => (hv x').norm.integrable_sq
  set G := fun a => k * (∑ x' ∈ T, ‖v a x'‖ ^ 2 + ‖w (idx x)‖ ^ 2) with hG
  have hGi : Integrable G ν :=
    ((integrable_finsetSum _ fun x' _ => hsq x').add (integrable_const _)).const_mul _
  have hG0 : ∀ a, 0 ≤ G a := fun a => mul_nonneg hk (by positivity)
  refine memLp_compProd ν κ hm hmn G hGi hG0 ?_ (mul_nonneg (Real.sqrt_nonneg _) hH) ?_
  · filter_upwards [hbl] with a ha
    have hF0 : ∀ b, 0 ≤ ∑ x', if idx x' = idx x then ‖V (a, b) x' - v a x'‖ ^ 2 else 0 :=
      fun b => Finset.sum_nonneg fun _ _ => by
        split
        exacts [sq_nonneg _, le_rfl]
    have hle : ∀ b, ‖V (a, b) x - v a x‖ ^ 2 ≤
        ∑ x', if idx x' = idx x then ‖V (a, b) x' - v a x'‖ ^ 2 else 0 := by
      intro b
      have h1 := Finset.single_le_sum
        (f := fun x' => if idx x' = idx x then ‖V (a, b) x' - v a x'‖ ^ 2 else 0)
        (fun _ _ => by
          split
          exacts [sq_nonneg _, le_rfl]) (Finset.mem_univ x)
      rwa [ite_eq_left rfl] at h1
    refine (lintegral_mono fun b => ENNReal.ofReal_le_ofReal (hle b)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ha.1 (.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal ha.2
  · have h1 : ∀ x' ∈ T, ∫ a, ‖v a x'‖ ^ 2 ∂ν ≤ (M * Hb (idx x)) ^ 2 := by
      intro x' hx'
      rw [integral_norm_sq (hv x')]
      exact pow_le_pow_left₀ (euclidLp_two_nonneg _) (hvb x' (Finset.mem_filter.1 hx').2) 2
    have h2 : ∫ a, G a ∂ν = k * (∑ x' ∈ T, ∫ a, ‖v a x'‖ ^ 2 ∂ν + ‖w (idx x)‖ ^ 2) := by
      rw [hG, integral_const_mul,
        integral_add (integrable_finsetSum _ fun x' _ => hsq x') (integrable_const _),
        integral_finsetSum _ fun x' _ => hsq x', integral_const, probReal_univ, one_smul]
    have h3 : ∑ x' ∈ T, ∫ a, ‖v a x'‖ ^ 2 ∂ν ≤ C * (M * Hb (idx x)) ^ 2 := by
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have h4 : ‖w (idx x)‖ ^ 2 ≤ Hb (idx x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h5 : 0 ≤ k * (C * M ^ 2 + 1) :=
      mul_nonneg hk (add_nonneg (mul_nonneg hC (sq_nonneg _)) zero_le_one)
    rw [h2, mul_pow (Real.sqrt _), Real.sq_sqrt h5]
    refine (mul_le_mul_of_nonneg_left (add_le_add h3 h4) hk).trans (le_of_eq ?_)
    ring

/-- A bounded change on an event of small probability. -/
theorem memLp_compProd_event (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α β)
    [IsSFiniteKernel κ] {f : α × β → E} (hm : AEStronglyMeasurable f (ν.compProd κ))
    (hmn : Measurable fun p => ‖f p‖) (S : α → Set β) {m : ℝ} (hm0 : 0 ≤ m)
    (h : ∀ᵐ a ∂ν, MeasurableSet (S a) ∧ κ a (S a) ≤ ENNReal.ofReal m ∧
      (∀ b ∈ S a, ‖f (a, b)‖ ≤ 2) ∧ ∀ b ∉ S a, f (a, b) = 0) :
    MemLp f 2 (ν.compProd κ) ∧ euclidLp (ν.compProd κ) 2 f ≤ 2 * Real.sqrt m := by
  refine memLp_compProd ν κ hm hmn (fun _ => 4 * m) (integrable_const _)
    (fun _ => by positivity) ?_ (by positivity) ?_
  swap
  · rw [integral_const, probReal_univ, one_smul, mul_pow, Real.sq_sqrt hm0]
    exact le_of_eq (by ring)
  filter_upwards [h] with a ⟨hSm, hS, h2, h0⟩
  have hle : ∀ b, ENNReal.ofReal (‖f (a, b)‖ ^ 2) ≤
      (S a).indicator (fun _ => ENNReal.ofReal 4) b := by
    intro b
    by_cases hb : b ∈ S a
    · rw [Set.indicator_of_mem hb]
      refine ENNReal.ofReal_le_ofReal ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (h2 b hb) 2
      exact this.trans (by norm_num)
    · rw [h0 b hb, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
      exact zero_le
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_indicator_const hSm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  gcongr

/-! ### Norms of the velocities -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Transport of a second moment along a measure preserving map. -/
theorem memLp_two_comp {P' : Measure α} {φ : Ω → α} (hφ : MeasurePreserving φ P P')
    {k : α → E} (hk : MemLp k 2 P') :
    MemLp (fun a => k (φ a)) 2 P ∧ euclidLp P 2 (fun a => k (φ a)) = euclidLp P' 2 k :=
  ⟨hk.comp_measurePreserving hφ,
    congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hk.aestronglyMeasurable hφ)⟩

theorem memLp_two_norm {f : Ω → E} (hf : MemLp f 2 P) :
    MemLp (fun ω => ‖f ω‖) 2 P ∧ euclidLp P 2 (fun ω => ‖f ω‖) = euclidLp P 2 f :=
  ⟨hf.norm, congrArg ENNReal.toReal (eLpNorm_norm f hf.aestronglyMeasurable)⟩

theorem memLp_two_add {f g : Ω → E} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {a b : ℝ}
    (ha : euclidLp P 2 f ≤ a) (hb : euclidLp P 2 g ≤ b) :
    MemLp (fun ω => f ω + g ω) 2 P ∧ euclidLp P 2 (fun ω => f ω + g ω) ≤ a + b :=
  ⟨hf.add hg, (euclidLp_two_add_le hf hg).trans (add_le_add ha hb)⟩

/-- The sizes of the two velocities of the comparison. -/
theorem memLp_two_norm_add_norm {Y v : Ω → E} (hv : MemLp v 2 P)
    (hd : MemLp (fun ω => Y ω - v ω) 2 P) {a b : ℝ}
    (ha : euclidLp P 2 (fun ω => Y ω - v ω) ≤ a) (hb : euclidLp P 2 v ≤ b) :
    MemLp (fun ω => ‖Y ω‖ + ‖v ω‖) 2 P ∧
      euclidLp P 2 (fun ω => ‖Y ω‖ + ‖v ω‖) ≤ a + 2 * b := by
  have h := memLp_two_add hd hv ha hb
  simp only [sub_add_cancel] at h
  have hY := memLp_two_norm h.1
  have hv' := memLp_two_norm hv
  have h2 := memLp_two_add hY.1 hv'.1 (hY.2.le.trans h.2) (hv'.2.le.trans hb)
  exact ⟨h2.1, h2.2.trans (le_of_eq (by ring))⟩

/-- On a probability space a fourth moment bounds the second moment. -/
theorem memLp_two_of_four [IsProbabilityMeasure P] {f : Ω → E} (hf : MemLp f 4 P) {a : ℝ}
    (ha : euclidLp P 4 f ≤ a) : MemLp f 2 P ∧ euclidLp P 2 f ≤ a := by
  have h24 : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  exact ⟨hf.mono_exponent h24, le_trans (ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h24)) ha⟩

/-- The square of a velocity with a fourth moment. -/
theorem memLp_two_norm_sq [IsFiniteMeasure P] {f : Ω → E} (hf : MemLp f 4 P) {a : ℝ}
    (ha : euclidLp P 4 f ≤ a) :
    MemLp (fun ω => ‖f ω‖ ^ 2) 2 P ∧ euclidLp P 2 (fun ω => ‖f ω‖ ^ 2) ≤ a ^ 2 := by
  have h4 : (2 : ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
    rw [ENNReal.ofReal_ofNat]; norm_num
  have hn : eLpNorm (fun ω => ‖f ω‖ ^ 2) 2 P = eLpNorm f 4 P ^ (2 : ℝ) := by
    have h1 := eLpNorm_norm_rpow (p := 2) (μ := P) f hf.aestronglyMeasurable (q := 2) two_pos
    rw [h4] at h1
    simpa only [Real.rpow_two] using h1
  have hm : MemLp (fun ω => ‖f ω‖ ^ 2) 2 P := by
    change eLpNorm _ _ _ < ∞
    rw [hn]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
  refine ⟨hm, ?_⟩
  have e : euclidLp P 2 (fun ω => ‖f ω‖ ^ 2) = euclidLp P 4 f ^ 2 := by
    unfold euclidLp
    rw [ENNReal.coe_ofNat, ENNReal.coe_ofNat, hn, ← ENNReal.toReal_rpow, Real.rpow_two]
  rw [e]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg ha 2

end SigmaModel.GradHistoryCoupling
