module

public import SigmaModel.Proofs.Cal.TestsLimit.Site
public import SigmaModel.Proofs.Cal.TestsLimit.Reference
public import SigmaModel.Proofs.Cal.TestsLimit.Moments

/-!
# The estimate on one window, for `CalTestsLimit` (P2:L5174–5189)

At fixed depth and size, the polynomial of the posteriors under `T` is compared with the
polynomial of the averages under `T₀`. First the posteriors are replaced under `T₀`, at the cost
of the distance of the two laws of the window. Under `T₀` the posterior given the appended output
is close to the posterior mean given the field of its level, since the appended cutoff rarely
moves a spin near the window, and that mean is close to the average by the scalar tail.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)}

/-- The posterior given an appended output has the moment bound of the posterior means. -/
theorem norm_Y_le_moment (hE : E.Valid r) {N : ℝ}
    (hmom : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) N)
    (j : Fin (s.J+1)) (hij : i ≤ j) (x : s.LevelSite true j) (M : Level s true i)
    (hM : M ∈ outputSupport s true i r.a₂ r.cut) : ‖E.Y i j M x‖ ≤ N := by
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.2.2.2.2.2.2.1 i
  have := hMk.2.2.2.2.1 i
  have hsupp : E.appendReverse i M (levelSupport D r.t true i)ᶜ = 0 :=
    hE.2.2.2.2.2.2.2.2.2 i M hM
  have hae : ∀ᵐ V ∂E.appendReverse i M, ‖E.meanX i j V x‖ ≤ N := by
    have hs' : ∀ᵐ V ∂E.appendReverse i M, V ∈ levelSupport D r.t true i := mem_ae_iff.2 hsupp
    filter_upwards [hs'] with V hV
    rw [meanX_blocks hij]
    exact average_norm_le hij _ _ fun y _ => norm_meanX_le_moment y V (hmom V hV)
  refine (norm_integral_le_of_norm_le_const hae).trans ?_
  rw [probReal_univ, mul_one]

/-- The probability under `T₀` that the appended output differs from the field of its level near
one site: it is small under the completed law, and the two laws of the window are close. -/
theorem bad_mass_le (hE : E.Valid r) (μ S : Measure (Run s true)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure S] (hμ : μ ≪ E.P)
    (hS : S.map (fun z => (z.M E.samplers i, z.v i)) =
      (μ.map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i)
    (W : Finset (s.LevelSite true i)) {p : ℝ} (hp : 0 ≤ p)
    (hmove : ∀ V ∈ outputSupport s true i r.a₂ r.cut, ∀ x,
      E.appendReverse i V {V' | V' x ≠ V x} ≤ ENNReal.ofReal p)
    (A : Finset (s.LevelSite true i)) (hA : A ⊆ W) {K : ℕ} (hK : A.card ≤ K) :
    μ.real {z | ¬ Set.EqOn (z.v i) (z.M E.samplers i) A} ≤ K * p +
      (Bg.tv
        (μ.map fun z => (restrictField W (z.M E.samplers i), restrictField W (z.v i)))
        (S.map fun z => (restrictField W (z.M E.samplers i), restrictField W (z.v i)))).toReal := by
  classical
  have _ := s.levelNeZero hs true i
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.2.2.2.2.1 i
  have hM := measurable_appendedOutput hE i
  have hv := measurable_level (s := s) i
  set out : Run s true → Config W s.n × Config W s.n :=
    fun z => (restrictField W (z.M E.samplers i), restrictField W (z.v i)) with hout
  have hres : Measurable (restrictField (X := Sph s.n) W) :=
    Measurable.of_eval fun x => measurable_pi_apply (X := fun _ => Sph s.n) x.val
  have houtm : Measurable out := (hres.comp hM).prodMk (hres.comp hv)
  set Ev : Set (Config W s.n × Config W s.n) := {q | ∃ x : W, x.val ∈ A ∧ q.2 x ≠ q.1 x}
    with hEv
  have hEvm : MeasurableSet Ev := by
    have h : Ev = ⋃ x : W, {q | x.val ∈ A} ∩ {q | q.2 x ≠ q.1 x} := by
      ext q
      simp only [hEv, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    rw [h]
    refine MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd)
      ((measurable_pi_apply x).comp measurable_fst)).compl
  have hset : {z : Run s true | ¬ Set.EqOn (z.v i) (z.M E.samplers i) A} = out ⁻¹' Ev := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hEv, hout, restrictField]
    constructor
    · intro h
      by_contra hne
      exact h fun x hx => not_not.1 fun hx' => hne ⟨⟨x, hA hx⟩, hx, hx'⟩
    · rintro ⟨x, hx, hne⟩ h
      exact hne (h hx)
  have hSmass : S (out ⁻¹' Ev) ≤ ENNReal.ofReal (K * p) := by
    set pair : Run s true → Level s true i × Level s true i :=
      fun z => (z.M E.samplers i, z.v i) with hpair
    have hpm : Measurable pair := hM.prodMk hv
    set F : s.LevelSite true i → Set (Level s true i × Level s true i) :=
      fun x => {q | q.2 x ≠ q.1 x} with hF
    have hFm : ∀ x, MeasurableSet (F x) := fun x =>
      (measurableSet_eq_fun ((measurable_pi_apply x).comp measurable_snd)
        ((measurable_pi_apply x).comp measurable_fst)).compl
    have hsub : out ⁻¹' Ev ⊆ pair ⁻¹' (⋃ x ∈ A, F x) := by
      rintro z ⟨x, hx, hne⟩
      exact Set.mem_iUnion₂.2 ⟨x.val, hx, hne⟩
    have hsupp : ∀ᵐ m ∂μ.map (Run.M E.samplers i), m ∈ outputSupport s true i r.a₂ r.cut :=
      (ae_map_iff hM.aemeasurable (p := fun m => m ∈ outputSupport s true i r.a₂ r.cut)
        isClosed_closure.measurableSet).2 (hμ.ae_le (ae_output_mem hE i))
    have hone : ∀ x, S (pair ⁻¹' F x) ≤ ENNReal.ofReal p := by
      intro x
      rw [← Measure.map_apply hpm (hFm x), hS, Measure.compProd_apply (hFm x)]
      have : IsProbabilityMeasure (μ.map (Run.M E.samplers i)) :=
        (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
      refine (lintegral_mono_ae (hsupp.mono fun m hm => hmove m hm x)).trans_eq ?_
      rw [lintegral_const, measure_univ, mul_one]
    refine (measure_mono hsub).trans ?_
    rw [Set.preimage_iUnion₂]
    refine (measure_biUnion_finset_le A _).trans ?_
    refine (Finset.sum_le_card_nsmul A _ _ fun x _ => hone x).trans ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact mul_le_mul_left (by exact_mod_cast hK) _
  have : IsProbabilityMeasure (μ.map out) :=
    (Measure.isProbabilityMeasure_map_iff houtm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (S.map out) :=
    (Measure.isProbabilityMeasure_map_iff houtm.aemeasurable).mpr inferInstance
  have htv := CalReverseMGF.abs_real_sub_le_tv (μ.map out) (S.map out) hEvm
  rw [map_measureReal_apply houtm hEvm, map_measureReal_apply houtm hEvm] at htv
  have hSr : S.real (out ⁻¹' Ev) ≤ K * p :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hp) hSmass
  rw [hset]
  linarith [(abs_le.1 htv).2]

/-- The mean square under `T₀` of the difference of the posterior given the appended output and
the posterior mean given the field of its level. -/
theorem integral_norm_Y_sub_sq_le (hE : E.Valid r) (μ S : Measure (Run s true))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure S] (hμ : μ ≪ E.P)
    (hS : S.map (fun z => (z.M E.samplers i, z.v i)) =
      (μ.map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i)
    (W : Finset (s.LevelSite true i)) {N ηA p : ℝ} (hN : 0 ≤ N) (hηA : 0 ≤ ηA) (hp : 0 ≤ p)
    (k : ℕ)
    (hmom : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) N)
    (hag : letI := s.levelNeZero hs true i
      ∀ y, ∀ V ∈ levelSupport D r.t true i, ∀ V' ∈ levelSupport D r.t true i,
      Set.EqOn V V' (Compact.neighbourhood {y} k) →
      ‖E.meanX i i V y - E.meanX i i V' y‖ ≤ ηA)
    (hmove : ∀ V ∈ outputSupport s true i r.a₂ r.cut, ∀ x,
      E.appendReverse i V {V' | V' x ≠ V x} ≤ ENNReal.ofReal p)
    (j : Fin (s.J+1)) (hij : i ≤ j) (x : s.LevelSite true j)
    (hW : letI := s.levelNeZero hs true i
      ∀ y ∈ descendants s hs true i j {x}, Compact.neighbourhood {y} k ⊆ W) :
    ∫ z, ‖E.Y i j (z.M E.samplers i) x - E.meanX i j (z.v i) x‖^2 ∂μ ≤
      2*N*(ηA + 4*N*((2*k+1 : ℝ)^2*p)) + 4*N^2 *
        (Bg.tv
          (μ.map fun z => (restrictField W (z.M E.samplers i), restrictField W (z.v i)))
          (S.map fun z =>
            (restrictField W (z.M E.samplers i), restrictField W (z.v i)))).toReal := by
  classical
  have _ := s.levelNeZero hs true i
  set τv : ℝ := (Bg.tv
    (μ.map fun z => (restrictField W (z.M E.samplers i), restrictField W (z.v i)))
    (S.map fun z => (restrictField W (z.M E.samplers i), restrictField W (z.v i)))).toReal
    with hτv
  have hMk : E.Markov := hE.2.2.2.1
  have := hMk.2.2.2.2.2.2.1 i
  have := hMk.2.2.2.2.1 i
  have hM := measurable_appendedOutput hE i
  have hv := measurable_level (s := s) i
  set bad : s.LevelSite true i → Set (Run s true) := fun y =>
    {z | ¬ Set.EqOn (z.v i) (z.M E.samplers i) (Compact.neighbourhood {y} k)} with hbad
  have hbadm : ∀ y, MeasurableSet (bad y) := by
    intro y
    have h : bad y = ⋃ x ∈ Compact.neighbourhood {y} k,
        {z : Run s true | z.v i x ≠ z.M E.samplers i x} := by
      ext z
      simp only [hbad, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      constructor
      · intro h
        by_contra hne
        exact h fun x hx => not_not.1 fun hx' => hne ⟨x, hx, hx'⟩
      · rintro ⟨x, hx, hne⟩ h
        exact hne (h hx)
    rw [h]
    refine Finset.measurableSet_biUnion _ fun x _ => ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply x).comp hv)
      ((measurable_pi_apply x).comp hM)).compl
  set ind : s.LevelSite true i → Run s true → ℝ := fun y => (bad y).indicator fun _ => 1
    with hind
  have hindi : ∀ y, Integrable (ind y) μ := fun y => (integrable_const 1).indicator (hbadm y)
  set c : ℝ := ηA + 2*N*((2*k+1 : ℝ)^2*p) with hc
  have hpt : ∀ᵐ z ∂μ, ‖E.Y i j (z.M E.samplers i) x - E.meanX i j (z.v i) x‖^2 ≤
      2*N*(c + 2*N*Cal.average s hs true i j (fun y => ind y z) x) := by
    filter_upwards [hμ.ae_le (ae_level_mem hE i), hμ.ae_le (ae_output_mem hE i)] with z hvz hMz
    have hsupp : E.appendReverse i (z.M E.samplers i) (levelSupport D r.t true i)ᶜ = 0 :=
      hE.2.2.2.2.2.2.2.2.2 i _ hMz
    have h2N : ‖E.Y i j (z.M E.samplers i) x - E.meanX i j (z.v i) x‖ ≤ 2*N := by
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_Y_le_moment hE hmom j hij x _ hMz
      have h2 : ‖E.meanX i j (z.v i) x‖ ≤ N := by
        rw [meanX_blocks hij]
        exact average_norm_le hij _ _ fun y _ => norm_meanX_le_moment y _ (hmom _ hvz)
      linarith
    have hmain : ‖E.Y i j (z.M E.samplers i) x - E.meanX i j (z.v i) x‖ ≤
        c + 2*N*Cal.average s hs true i j (fun y => ind y z) x := by
      have hdiff : E.Y i j (z.M E.samplers i) x - E.meanX i j (z.v i) x =
          Cal.average s hs true i j
            (fun y => E.Y i i (z.M E.samplers i) y - E.meanX i i (z.v i) y) x := by
        rw [Y_blocks hij, meanX_blocks hij]
        unfold Cal.average
        dsimp only
        rw [Finset.sum_sub_distrib, smul_sub]
      have hsite : ∀ y, ‖E.Y i i (z.M E.samplers i) y - E.meanX i i (z.v i) y‖ ≤
          c + 2*N*ind y z := by
        intro y
        rw [norm_sub_rev]
        refine (norm_meanX_sub_Y_le y (z.v i) (z.M E.samplers i) hvz hsupp hN hηA hp k
          (Compact.neighbourhood {y} k) (card_near_le y k)
          (fun V hV => norm_meanX_le_moment y V (hmom V hV))
          (fun V hV h => hag y _ hvz V hV h) (hmove _ hMz) (ind y z)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (fun h => ?_)).trans_eq ?_
        · exact Set.indicator_of_mem (show z ∈ bad y from h) _
        · rw [hc]
          ring
      rw [hdiff]
      refine (norm_average_le_mean i j _ (fun y => c + 2*N*ind y z) x hsite).trans_eq ?_
      unfold Cal.average
      dsimp only
      have hcard : ((descendants s hs true i j {x}).card : ℝ) ≠ 0 := by
        exact_mod_cast (block_card_pos (hs := hs) hij x).ne'
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      field_simp
    rw [sq]
    exact mul_le_mul h2N hmain (norm_nonneg _) (mul_nonneg zero_le_two hN)
  have havi : Integrable (fun z => Cal.average s hs true i j (fun y => ind y z) x) μ := by
    unfold Cal.average
    dsimp only
    simp only [smul_eq_mul]
    exact (integrable_finsetSum _ fun y _ => hindi y).const_mul _
  have havg : ∫ z, Cal.average s hs true i j (fun y => ind y z) x ∂μ ≤
      (2*k+1 : ℝ)^2*p + τv := by
    have h : ∫ z, Cal.average s hs true i j (fun y => ind y z) x ∂μ =
        Cal.average s hs true i j (fun y => ∫ z, ind y z ∂μ) x := by
      unfold Cal.average
      dsimp only
      simp only [smul_eq_mul]
      rw [integral_const_mul, integral_finsetSum _ fun y _ => hindi y]
    rw [h]
    refine average_le_const hij _ _ fun y hy => ?_
    have h1 : ∫ z, ind y z ∂μ = μ.real (bad y) := integral_indicator_one (hbadm y)
    rw [h1]
    have h2 := bad_mass_le hE μ S hμ hS W hp hmove _ (hW y hy) (card_near_le y k)
    push_cast at h2
    exact h2
  have hint : Integrable (fun z =>
      2*N*(c + 2*N*Cal.average s hs true i j (fun y => ind y z) x)) μ :=
    ((integrable_const c).add (havi.const_mul _)).const_mul _
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) hint hpt).trans ?_
  rw [integral_const_mul, integral_add (integrable_const c) (havi.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul]
  have := mul_le_mul_of_nonneg_left havg (show 0 ≤ 2*N*(2*N) by positivity)
  rw [hc]
  nlinarith [this]

end SigmaModel.CalTestsLimit
