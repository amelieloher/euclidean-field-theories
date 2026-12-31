module

import KPZ.Proofs.Common.SquareIndex
public import KPZ.Statements.Sec09a.Sampled
import KPZ.Proofs.Sec09a.ForecastTwo.Redraw
import KPZ.Proofs.Sec09a.ForecastTwo.Regions
import KPZ.Proofs.Sec09a.ForecastTwo.BoxEvent
import KPZ.Proofs.Sec09a.SampledInterval.Height
import KPZ.Proofs.Sec09a.SampledInterval.Average
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Common.GaussianKernels

/-!
# The maximum in the two sampled crossing squares

The bound in Step 2 of the proof of Lemma 9.11 is an average over the run. The cutoff
events for each deterministic square pair depend only on crossing noise.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private abbrev Lattice := Fin 2 → ℤ

/-- The centre of the square of side `2^i` and index `m`. -/
@[expose] public noncomputable def forecastTwo_center (i : ℕ) (m : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun j => (2 : ℝ) ^ i * ((m j : ℝ) + 1 / 2)

/-- The half-open square of the index is contained in the corresponding closed square. -/
public theorem forecastTwo_mem_closedSquare (i : ℕ) (x : Plane) :
    x ∈ closedSquare (forecastTwo_center i (squareIndex (i : ℤ) x)) ((2 : ℝ) ^ i) := by
  intro j
  let r := (2 : ℝ) ^ i
  have hr : 0 < r := by dsimp [r]; positivity
  have hidx : squareIndex (i : ℤ) x j = ⌊x j / r⌋ := by
    rw [squareIndex, zpow_neg, zpow_natCast, div_eq_inv_mul]
  change |x j - forecastTwo_center i (squareIndex (i : ℤ) x) j| ≤ r / 2
  have hc : forecastTwo_center i (squareIndex (i : ℤ) x) j =
      r * ((squareIndex (i : ℤ) x j : ℝ) + 1 / 2) := rfl
  rw [hc, hidx]
  have h₁ := (le_div_iff₀ hr).mp (Int.floor_le (x j / r))
  have h₂ := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (x j / r))
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem average_info {a n : ℕ} {I : ℕ → ℝ≥0∞}
    {C : ℝ} (hC : 0 ≤ C)
    (hI : (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.Ico a (a + n), I k ≤ ENNReal.ofReal C) :
    (∀ k ∈ Finset.Ico a (a + n), I k ≠ ⊤) ∧ runAverage a n (fun k => (I k).toReal) ≤ C := by
  have hb : ∑ k ∈ Finset.Ico a (a + n), I k ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))] at hI
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hI)
  have hfinite := ENNReal.sum_ne_top.mp hb
  refine ⟨hfinite, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
  rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum hfinite, ENNReal.toReal_ofReal hC] at h

private theorem per_cut_crossing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) {N : ℝ} (hN : 2 ≤ N)
    (k ℓ i : ℕ) (hℓ : 2 ≤ ℓ) (L : ℝ) (u : ℝ)
    (htail : ∀ x₀ y₀ : Plane,
      P {ω | ∃ x ∈ closedSquare x₀ ((2 : ℝ) ^ i), ∃ y ∈ closedSquare y₀ ((2 : ℝ) ^ i),
        L < twoEndedHeight η d v ξ 0 ℓ x y ω} ≤ ENNReal.ofReal (Real.exp (-u))) :
    let μ := heightSampledLaw η d v P ξ N
    let idx (p : Ω × Path) :=
      (squareIndex (i : ℤ) (p.2 k), squareIndex (i : ℤ) (p.2 ((k + ℓ : ℕ) : ℝ)))
    let info := condMutualInfo μ idx (pathNoiseSigma ξ (timeSlab k ((k + ℓ : ℕ) : ℝ)))
      (pathNoiseSigma ξ (timeSlab 0 k))
    info ≠ ⊤ →
    μ.real {p | L < twoEndedHeight η d v ξ k ((k + ℓ : ℕ) : ℝ)
      (p.2 k) (p.2 ((k + ℓ : ℕ) : ℝ)) p.1} * u ≤ info.toReal + Real.log 2 := by
  intro μ idx info hfin
  by_cases hu : 0 ≤ u
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (le_of_not_ge hu)).trans
      (add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num)))
  have hfst : μ.map Prod.fst = P :=
    SampledIntervalProof.heightSampledLaw_map_fst hd hv hξ.toIsWhiteNoise hN
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
      (by rw [hfst]; infer_instance)
  let A := timeSlab (k : ℝ) ((k + ℓ : ℕ) : ℝ)
  let G := timeSlab 0 (k : ℝ)
  let a := forecastTwo_regionObservation ξ A
  let g := forecastTwo_regionObservation ξ G
  have ha := forecastTwo_regionObservation_measurable hξ.toIsWhiteNoise A
  have hg := forecastTwo_regionObservation_measurable hξ.toIsWhiteNoise G
  have hAc : MeasurableSpace.comap a inferInstance = noiseSigma ξ A :=
    forecastTwo_regionObservation_comap ξ A
  have hGc : MeasurableSpace.comap g inferInstance = noiseSigma ξ G :=
    forecastTwo_regionObservation_comap ξ G
  have hind : IndepFun g a P := by
    change Indep (MeasurableSpace.comap g inferInstance) (MeasurableSpace.comap a inferInstance) P
    rw [hAc, hGc]
    exact forecastTwo_indep_regions hξ.toIsWhiteNoise (forecastTwo_slab_overlap le_rfl)
  have hind' : IndepFun (g ∘ Prod.fst) (a ∘ Prod.fst) μ :=
    (indepFun_iff_map_prod_eq_prod_map_map (hg.comp measurable_fst).aemeasurable
      (ha.comp measurable_fst).aemeasurable).2 (by
        change μ.map ((fun ω => (g ω, a ω)) ∘ Prod.fst) =
          (μ.map (g ∘ Prod.fst)).prod (μ.map (a ∘ Prod.fst))
        rw [← Measure.map_map (hg.prodMk ha) measurable_fst,
          ← Measure.map_map hg measurable_fst, ← Measure.map_map ha measurable_fst, hfst]
        exact hind.map_prod_eq_prod_map_map hg.aemeasurable ha.aemeasurable)
  have hinfo : info = condMutualInfo μ idx
      (MeasurableSpace.comap (a ∘ Prod.fst) inferInstance)
      (MeasurableSpace.comap (g ∘ Prod.fst) inferInstance) := by
    rw [← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp, hAc, hGc]
    rfl
  have hi : Measurable idx :=
    ((KPZ.measurable_dyadic_squareIndex i).comp
      ((ContinuousMap.measurable_eval _).comp measurable_snd)).prodMk
      ((KPZ.measurable_dyadic_squareIndex i).comp
      ((ContinuousMap.measurable_eval _).comp measurable_snd))
  let C := fun z : Lattice × Lattice => {ω |
    ∃ x ∈ closedSquare (forecastTwo_center i z.1) ((2 : ℝ) ^ i),
    ∃ y ∈ closedSquare (forecastTwo_center i z.2) ((2 : ℝ) ^ i),
      L < twoEndedHeight η d v ξ k ((k + ℓ : ℕ) : ℝ) x y ω}
  have hchoice (z : Lattice × Lattice) : ∃ B, MeasurableSet[noiseSigma ξ A] B ∧
      C z =ᵐ[P] B ∧ P B ≤ ENNReal.ofReal (Real.exp (-u)) := by
    obtain ⟨B, hm, hae, hprob⟩ := forecastTwo_box_event hξ (η := η) hd hv (k := (k : ℝ))
      (t := (ℓ : ℝ)) (by exact_mod_cast hℓ) (forecastTwo_center i z.1)
      (forecastTwo_center i z.2) (by positivity : 0 ≤ (2 : ℝ) ^ i) L
    rw [← Nat.cast_add] at hae
    have hs : timeSlab ((k : ℝ) + 1) ((k : ℝ) + ℓ - 1) ⊆ A := by
      intro p hp
      refine ⟨⟨by linarith [hp.1.1], ?_⟩, hp.2⟩
      rw [Nat.cast_add]
      linarith [hp.1.2]
    exact ⟨B, Foundations.Regional.noiseSigma_mono hs _ hm, hae, hprob.trans_le (htail _ _)⟩
  choose B hBm hBae hBt using hchoice
  have hrep (z : Lattice × Lattice) := MeasurableSpace.measurableSet_comap.mp
    (show MeasurableSet[MeasurableSpace.comap a inferInstance] (B z) from hAc.symm ▸ hBm z)
  choose E hE he using hrep
  have htemp (z : Lattice × Lattice) : (μ.map (a ∘ Prod.fst)) (E z) ≤
      ENNReal.ofReal (Real.exp (-u)) := by
    rw [← Measure.map_map ha measurable_fst, hfst, Measure.map_apply ha (hE z), he z]
    exact hBt z
  have hrad := forecastTwo_redraw_bad_event hi (ha.comp measurable_fst) (hg.comp measurable_fst)
    hind' (hinfo ▸ hfin) E hE htemp
  rw [← hinfo] at hrad
  have bsub : μ {p | L < twoEndedHeight η d v ξ k ((k + ℓ : ℕ) : ℝ)
      (p.2 k) (p.2 ((k + ℓ : ℕ) : ℝ)) p.1} ≤ μ {p | (a ∘ Prod.fst) p ∈ E (idx p)} := by
    apply measure_mono_ae
    have hae := ae_all_iff.mpr hBae
    rw [← hfst] at hae
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hae] with p hp hx
    have hmem : p.1 ∈ C (idx p) :=
      ⟨p.2 k, forecastTwo_mem_closedSquare i _, p.2 ((k + ℓ : ℕ) : ℝ),
        forecastTwo_mem_closedSquare i _, hx⟩
    change p.1 ∈ a ⁻¹' E (idx p)
    rw [he]
    exact (show (p.1 ∈ C (idx p)) = (p.1 ∈ B (idx p)) from hp (idx p)) ▸ hmem
  exact (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top _ _) bsub) hu).trans hrad

/-- The averaged tail of the sampled middle crossing follows from the uniform
box law and the averaged crossing information. -/
public theorem forecastTwo_crossing_tail (hbox : BoxUpper.Stmt) (η : Mollifier) {Cw C₀ Ci e : ℝ}
    (hCw : 1 ≤ Cw) (hC₀ : 1 ≤ C₀) (hCi : 0 ≤ Ci) (he : 0 < e) :
    ∃ z : ℝ, 0 ≤ z ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, TwoSidedWindow Cw d v →
    ∀ N a n ℓ i : ℕ, 2 ≤ N → 0 < n → 4 ≤ ℓ →
    ∀ B : ℝ, 1 ≤ B → hatGrowthSize η d v P ξ ℓ + Real.log ℓ ≤ C₀ * B →
      (4 : ℝ) ^ i ≤ ℓ * B →
      crossingInfoPast η d v P ξ N a n ℓ i ≤ ENNReal.ofReal Ci →
    runAverage a n (fun k => (heightSampledLaw η d v P ξ N).real
      {p | velocity η d v P ξ * ℓ + z * B <
        freeHeight η d v ξ k ((k + ℓ : ℕ) : ℝ) (p.2 k) (p.2 ((k + ℓ : ℕ) : ℝ)) p.1}) ≤ e := by
  obtain ⟨C, c, _hC, hc, hbox'⟩ := hbox η Cw hCw C₀ hC₀
  let u := (Ci + Real.log 2) / e
  have hu : 0 < u := div_pos (add_pos_of_nonneg_of_pos hCi (Real.log_pos (by norm_num))) he
  let z := (u + Real.log (max 1 C)) / c
  have hz : 0 ≤ z :=
    div_nonneg (add_nonneg hu.le (Real.log_nonneg (le_max_left _ _))) hc.le
  refine ⟨z, hz, ?_⟩
  intro Ω _ P _ ξ hξ d v hw N a n ℓ i hN hn hℓ B hB hℓB hmesh hJ
  let μ := heightSampledLaw η d v P ξ N
  have hfst : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst
    hw.d_pos hw.v_pos.le hξ.toIsWhiteNoise (by exact_mod_cast hN)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
      (by rw [hfst]; infer_instance)
  let L := velocity η d v P ξ * ℓ + z * B
  let J (k : ℕ) := condMutualInfo μ
    (fun p : Ω × Path => (squareIndex (i : ℤ) (p.2 k), squareIndex (i : ℤ) (p.2 ((k + ℓ : ℕ) : ℝ))))
    (pathNoiseSigma ξ (timeSlab k ((k + ℓ : ℕ) : ℝ))) (pathNoiseSigma ξ (timeSlab 0 k))
  obtain ⟨hfin, hJavg⟩ := average_info (I := J) hCi hJ
  have hlen : (4 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  have hrad : (2 : ℝ) ^ i ≤ Real.sqrt ((ℓ : ℝ) * B) := by
    have hr : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    exact Real.le_sqrt_of_sq_le (hr.trans_le hmesh)
  have htail (x₀ y₀ : Plane) :
      P {ω | ∃ x ∈ closedSquare x₀ ((2 : ℝ) ^ i), ∃ y ∈ closedSquare y₀ ((2 : ℝ) ^ i),
        L < twoEndedHeight η d v ξ 0 ℓ x y ω} ≤ ENNReal.ofReal (Real.exp (-u)) := by
    have h := hbox' Ω P ξ hξ d v hw ℓ B hlen hB hℓB x₀ y₀ _ _ (by positivity) hrad
      (by positivity) hrad z hz
    have hCmax : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hcz : c * z = u + Real.log (max 1 C) := by
      rw [mul_comm, show z = _ from rfl, div_mul_cancel₀ _ hc.ne']
    have hbound : C * Real.exp (-(c * z)) ≤ Real.exp (-u) := by
      rw [hcz, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hCmax]
      calc
        _ ≤ max 1 C * (Real.exp (-u) * (max 1 C)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = Real.exp (-u) * (max 1 C * (max 1 C)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hCmax.ne', mul_one]
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (h.trans hbound)
  let f (k : ℕ) := μ.real {p | L < freeHeight η d v ξ k ((k + ℓ : ℕ) : ℝ)
    (p.2 k) (p.2 ((k + ℓ : ℕ) : ℝ)) p.1}
  have hstep (k : ℕ) (hk : k ∈ Finset.Ico a (a + n)) : f k * u ≤ (J k).toReal + Real.log 2 := by
    have h := per_cut_crossing hξ (η := η) hw.d_pos hw.v_pos.le (by exact_mod_cast hN)
      k ℓ i (by omega) L u htail (hfin k hk)
    refine (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) ?_) hu.le).trans h
    apply measure_mono
    intro p hp
    change L < _ at hp ⊢
    rw [freeHeight, Nat.cast_add, add_sub_cancel_left,
      KPZ.log_heatKernel hℓ0] at hp
    have hp' : 1 ≤ 2 * Real.pi * (ℓ : ℝ) := by
      have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
      simpa only [one_mul] using mul_le_mul hpi (show (1 : ℝ) ≤ ℓ by linarith)
        (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 2 * Real.pi)
    have hlog := Real.log_nonneg hp'
    have hcost : 0 ≤ ‖p.2 ((k : ℝ) + ℓ) - p.2 k‖ ^ 2 / (2 * (ℓ : ℝ)) := by positivity
    rw [Nat.cast_add]
    linarith only [hp, hlog, hcost]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep)
    (inv_nonneg.mpr (by positivity : 0 ≤ (n : ℝ)))
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, SampledIntervalProof.sum_run_const,
    mul_add, inv_mul_cancel_left₀ hnR, ← mul_assoc] at hsum
  change runAverage a n f * u ≤ runAverage a n (fun k => (J k).toReal) + Real.log 2 at hsum
  change runAverage a n f ≤ e
  apply (le_of_mul_le_mul_right ?_ hu)
  have hcancel : e * u = Ci + Real.log 2 := by
    rw [mul_comm, show u = _ from rfl, div_mul_cancel₀ _ he.ne']
  rw [hcancel]
  exact hsum.trans (add_le_add_left hJavg _)

end KPZ
