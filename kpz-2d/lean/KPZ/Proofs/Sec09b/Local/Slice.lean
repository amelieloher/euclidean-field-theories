module

public import KPZ.Proofs.Sec09b.Local.Witness
public import KPZ.Statements.Window
import KPZ.Proofs.Sec09b.Local.Confinement
import KPZ.Proofs.Sec09b.Local.SlabTrial
import KPZ.Proofs.Sec09b.Local.SampledLoss
import KPZ.Proofs.Sec09b.OneInterval
import KPZ.Proofs.Sanity
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The per-interval construction and loss estimate of Lemma 9.22,
Steps 1 to 4 of its proof. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.IntervalLocal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem markov_abs {V : Ω → ℝ} (hV : Integrable V P) {u : ℝ} (hu : 0 < u) :
    P.real {ω | u < |V ω|} ≤ (∫ ω, |V ω| ∂P) / u := by
  apply (le_div_iff₀ hu).2
  rw [mul_comm]
  have hm : P.real {ω | u < |V ω|} ≤ P.real {ω | u ≤ |V ω|} :=
    measureReal_mono (fun ω (h : u < |V ω|) => (show u ≤ |V ω| from h.le))
  exact (mul_le_mul_of_nonneg_left hm hu.le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => abs_nonneg _) hV.abs u)

private theorem prior_kernel (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n) :
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    let t : ℝ := n * s
    ∃ ν : Kernel[offSlabSigma ξ a b] Ω (Plane × Plane), IsMarkovKernel ν ∧
      ∀ᵐ ω ∂P, ν ω = intervalPrior η d v ξ t a b ω := by
  classical
  dsimp only
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  let t : ℝ := n * s
  obtain ⟨hp, κ, hm, he⟩ :=
    (intervalDecomposition η d v hd hv Ω P ξ hξ s hs n j hj).1
  let O := offSlabSigma ξ a b
  let B := {ω | κ ω univ = 1}
  have hB : MeasurableSet[O] B := measurableSet_eq_fun (hm _ MeasurableSet.univ) measurable_const
  have hb : ∀ᵐ ω ∂P, ω ∈ B := by
    filter_upwards [hp, he] with ω hω hEq
    change κ ω univ = 1
    rw [← hEq]
    exact hω.measure_univ
  let κ' : Kernel[O] Ω (Plane × Plane) := ⟨κ, Measure.measurable_of_measurable_coe κ hm⟩
  let ν := Kernel.piecewise hB κ' (Kernel.const Ω (Measure.dirac (0, 0)))
  refine ⟨ν, ⟨fun ω => ⟨?_⟩⟩, ?_⟩
  · rw [Kernel.piecewise_apply]
    by_cases hw : ω ∈ B
    · rw [ite_eq_left hw]
      exact hw
    · rw [ite_eq_right hw, Kernel.const_apply, measure_univ]
  · filter_upwards [hb, he] with ω hω hEq
    rw [Kernel.piecewise_apply, ite_eq_left hω]
    exact hEq.symm

/-- Construct the approximation on a slab and bound the event on which the
confined mass is less than half the restored mass. -/
public theorem slice_approximation (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {Cw : ℝ} (hwin : TwoSidedWindow Cw d v) {s : ℝ} (hs : 4 ≤ s)
    {n j : ℕ} (hj : j < n) {M κ Bclip : ℝ} (hM : 2 ≤ M) (hκ : 0 < κ)
    {N : ℤ} {K : ℕ} (hK : 0 < K) (hN : 6 * M ^ 2 ≤ (N : ℝ))
    (hKrad : 2 * M ^ 2 + 1 ≤ (K : ℝ))
    (hKcap : (((Finset.Icc (-N) N).card ^ 2 : ℕ) : ℝ) / K ≤ κ ^ 2 / 8)
    (htrial : ∀ o x y : Plane, let a : ℝ := j * s
      let b : ℝ := (j + 1) * s
      let A := twoEndedGrowthSize η d v P ξ s
      let r := growthRadius η d v P ξ s
      ‖x - o‖ ≤ r → ‖y - x‖ ≤ M ^ 2 * r →
        κ ≤ P.real {ω | ENNReal.ofReal
            (Real.exp (velocity η d v P ξ * s + (2 * M + 2) * A)) <
          restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b
            (Kernel.const Ω (Measure.dirac (x, y))) (Metric.closedBall o (2 * M ^ 2 * r)) ω})
    (hκA : 2 / κ ≤ Real.exp (2 * twoEndedGrowthSize η d v P ξ s))
    (hVint : Integrable (intervalTilt η d v ξ (velocity η d v P ξ) (n * s)
      (j * s) ((j + 1) * s)) P) :
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    let t : ℝ := n * s
    let A := twoEndedGrowthSize η d v P ξ s
    let r := growthRadius η d v P ξ s
    let γ := velocity η d v P ξ * s
    let V := intervalTilt η d v ξ (velocity η d v P ξ) t a b
    let Q := sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t
      (Kernel.const Ω (Measure.dirac (0, 0)))
    ∃ c : (NoiseSpace ⊤ → ℝ) → Fin K → Plane, ∃ g : (NoiseSpace ⊤ → ℝ) → ℝ,
      ∃ (L T : Ω → ℝ≥0∞), Measurable c ∧ Measurable g ∧ Measurable L ∧ Measurable T ∧
        DependsOnlyOffSlab a b c ∧ DependsLocallyOnSlab a b (K * r) c g ∧
        (∀ᵐ ω ∂P, T ω ≠ 0 ∧ T ω ≠ ⊤ ∧ L ω ≤ T ω ∧
          V ω = Real.log (T ω).toReal - γ ∧
          g (noiseConfig ξ ω) = clippedLog Bclip γ (L ω)) ∧
        P {ω | L ω / T ω < 1 / 2} ≤ 2 *
          (ENNReal.ofReal (5 * (∫ ω, |V ω| ∂P) / (M * A) + Real.exp (-(M * A) / 3)) +
          Q {q | γ + (M / 3) * A < twoEndedHeight η d v ξ a b (q.2 a) (q.2 b) q.1} +
          Q {q | ∃ u ∈ Icc a b, M ^ 2 * r < ‖q.2 u - q.2 a‖}) := by
  classical
  dsimp only
  let a : ℝ := j * s
  let b : ℝ := (j + 1) * s
  let t : ℝ := n * s
  let A := twoEndedGrowthSize η d v P ξ s
  let r := growthRadius η d v P ξ s
  let γ := velocity η d v P ξ * s
  let V := intervalTilt η d v ξ (velocity η d v P ξ) t a b
  let Q := sampledLaw η d v P ξ (endsRemovedSet t a b) 0 t (Kernel.const Ω (Measure.dirac (0, 0)))
  let ℓ := M ^ 2 * r
  let R := 2 * M ^ 2 * r
  let τ := Real.exp (-(M * A))
  let cap := τ / K
  let H := γ + (2 * M + 2) * A
  have hA : 1 ≤ A := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hr₁ : 1 ≤ r := by
    change 1 ≤ Real.sqrt (s * A)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith only [hs, hA, mul_nonneg (show 0 ≤ s - 4 by linarith) (show 0 ≤ A - 1 by linarith)])
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hM₀ : 0 < M := by linarith
  have he : b - a = s := by dsimp only [a, b]; ring
  have hab : a + 2 ≤ b := by linarith only [hs, he]
  have hab' : a < b := by linarith only [hab]
  have hd := hwin.d_pos
  have hv := hwin.v_pos.le
  let _ : MeasurableSpace (Finset CellIndex) := ⊤
  obtain ⟨ν, hν, hνeq⟩ := prior_kernel (η := η) hξ hd hv hs hj
  let : IsMarkovKernel ν := hν
  let ν' : Kernel Ω (Plane × Plane) := ν.comap id (measurable_id'' (offSlab_le hξ.toIsWhiteNoise))
  let : IsMarkovKernel ν' := Kernel.IsMarkovKernel.comap _ _
  have hν'eq : ∀ᵐ ω ∂P, ν' ω = intervalPrior η d v ξ t a b ω := hνeq
  let T := totalPriorMass η d v ξ a b ν'
  have hTf : ∀ᵐ ω ∂P, T ω ≠ 0 ∧ T ω ≠ ⊤ := by
    filter_upwards [prior_mass_finite (η := η) hξ hd hv hs hj, hν'eq] with ω hω hEq
    simpa only [T, totalPriorMass, hEq] using hω
  have hV : ∀ᵐ ω ∂P, V ω = Real.log (T ω).toReal - γ := by
    filter_upwards [hν'eq] with ω hω
    simp only [V, T, intervalTilt, totalPriorMass, hω, he, γ]
  have hTest (E : Set (Ω × Path)) (hE : MeasurableSet E)
      (hclamp : ∀ ω X, (ω, Path.clamp a b X) ∈ E ↔ (ω, X) ∈ E) :
      Q E = ∫⁻ ω, priorTestMass η d v ξ a b ν' E ω / T ω ∂P := by
    rw [sampled_test (η := η) hj hs hξ hd hv E hE hclamp]
    refine lintegral_congr_ae (hν'eq.mono fun ω hw => ?_)
    change _ = priorTestMass η d v ξ a b ν' E ω / T ω
    dsimp only [T]
    rw [priorTestMass, totalPriorMass, hw]
  let U i := diskRegion a b d R (squareCentre r i)
  choose F hF hFeq using fun i : CellIndex => disk_version (η := η) hξ hd hv hab' R (squareCentre r i)
  let f (i : CellIndex) (ω : Ω) := ∫⁻ z in cell r ℓ i, F i (z, ω) ∂ν ω
  let w (i : CellIndex) (ω : Ω) := ν ω (cell r ℓ i)
  have hw (i : CellIndex) : Measurable[offSlabSigma ξ a b] (w i) := ν.measurable_coe (measurableSet_cell _ _ _)
  have hcap : 0 < cap := div_pos (Real.exp_pos _) (by exact_mod_cast hK)
  have hcapEq : ENNReal.ofReal τ = (K : ℝ≥0∞) * ENNReal.ofReal cap := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp only [cap]
    field_simp
  obtain ⟨S, hSm, hSeq, hScard⟩ := select_config hw (ENNReal.ofReal_pos.2 hcap)
    ENNReal.ofReal_ne_top hcapEq.le
  let Sω (ω : Ω) := S (regionalConfig _ (noiseConfig ξ ω))
  have hmNoise : Measurable (noiseConfig ξ) :=
    Measurable.of_eval fun h => hξ.measurable_uncurry.comp (measurable_const.prodMk measurable_id)
  have hSmω : Measurable Sω := (hSm.comp (measurable_regionalConfig _)).comp hmNoise
  have hS (i : CellIndex) : MeasurableSet {ω | i ∈ Sω ω} :=
    hSmω (show MeasurableSet {J : Finset CellIndex | i ∈ J} from MeasurableSet.of_discrete)
  have hU (i : CellIndex) : U i ⊆ Icc a b ×ˢ Metric.closedBall (squareCentre r i) (K * r) := by
    intro p hp
    refine ⟨hp.1.2, Metric.mem_closedBall.2 ?_⟩
    rw [dist_eq_norm]
    have hk := mul_le_mul_of_nonneg_right hKrad hr.le
    have hh := hp.2
    change ‖p.2 - squareCentre r i‖ ≤ R + d / 8 at hh
    dsimp only [R] at hh
    nlinarith only [hh, hk, hr₁, hwin.d_le_one]
  obtain ⟨c, g, hc, hg, hcoff, hgloc, hgEq⟩ :=
    local_witness (R := K * r) (B := Bclip) (γ := γ) S hSm hScard U hU f
      (fun i => measurable_cell_mass ν (hF i) (measurableSet_cell _ _ _))
  let E := retainedPaths a b r ℓ R Sω
  let L := priorTestMass η d v ξ a b ν' E
  have hE : MeasurableSet E := measurableSet_retainedPaths hS
  have hLm : Measurable L := measurable_priorTestMass hξ.toIsWhiteNoise hd hv ν' hE
  have hTm : Measurable T := by
    have hm := measurable_priorTestMass (η := η) (a := a) (b := b) hξ.toIsWhiteNoise hd hv ν'
      (E := univ) MeasurableSet.univ
    have heq : priorTestMass η d v ξ a b ν' univ = T := by
      funext ω
      refine lintegral_congr fun z => ?_
      simp only [indicator_univ, one_mul]
      exact (KPZ.twoEndedMass_eq η d v ξ a b z.1 z.2 ω).symm
    rwa [heq] at hm
  have hFν : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ z ∂ν' ω, F i (z, ω) =
      restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b
        (Kernel.const Ω (Measure.dirac z)) (Metric.closedBall (squareCentre r i) R) ω :=
    ae_all_iff.2 fun i => hFeq i ν' inferInstance
  have hL : ∀ᵐ ω ∂P, L ω = ∑ i ∈ Sω ω, f i ω := by
    filter_upwards [hFν] with ω hω
    refine (retained_test_mass hab' ω
      (fun i => measurable_confined_mass hξ.toIsWhiteNoise hd hv ω (squareCentre r i) R)).trans ?_
    exact Finset.sum_congr rfl fun i _ =>
      lintegral_congr_ae ((ae_restrict_of_ae (hω i)).mono fun _ hz => hz.symm)
  have hhL : ∀ᵐ ω ∂P, T ω ≠ 0 ∧ T ω ≠ ⊤ ∧ L ω ≤ T ω ∧
      V ω = Real.log (T ω).toReal - γ ∧ g (noiseConfig ξ ω) = clippedLog Bclip γ (L ω) := by
    filter_upwards [hV, hTf, hL] with ω hVω hTω hLω
    have Hsum := priorTestMass_compl (a := a) (b := b) (η := η) hξ.toIsWhiteNoise hd hv ν' hE ω
    change L ω + _ = T ω at Hsum
    exact ⟨hTω.1, hTω.2, Hsum ▸ le_self_add, hVω, (hgEq ω).trans (congrArg _ hLω.symm)⟩
  refine ⟨c, g, L, T, hc, hg, hLm, hTm, hcoff, hgloc, hhL, ?_⟩
  let Over := {ω | ENNReal.ofReal τ < ∑' i, min (w i ω) (ENNReal.ofReal cap)}
  let Bad := Over ∪ {ω | V ω < -(M * A) / 3}
  let Bad' := toMeasurable P Bad
  have hBad' : MeasurableSet Bad' := measurableSet_toMeasurable _ _
  have hBprob : P.real Bad' ≤ 5 * (∫ ω, |V ω| ∂P) / (M * A) := by
    have hDom : ∀ᵐ ω ∂P, ∀ i, ∀ᵐ z ∂ν ω,
        F i (z, ω) ≤ twoEndedMass η d v ξ a b z.1 z.2 ω := by
      filter_upwards [hFν] with ω hω i
      exact (hω i).mono fun z hz => by
        rw [hz, restrictedMass, Kernel.const_apply, lintegral_dirac,
          KPZ.twoEndedMass_eq]
        exact lintegral_mono fun _ => indicator_le_self' (fun _ _ => zero_le) _
    have hprob (i : CellIndex) (z : Plane × Plane) (hz : z ∈ cell r ℓ i) :
        κ ≤ P.real {ω | ENNReal.ofReal (Real.exp H) < F i (z, ω)} := by
      have hh := hFeq i (Kernel.const Ω (Measure.dirac z)) inferInstance
      have hEq : ∀ᵐ ω ∂P, F i (z, ω) =
          restrictedMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac z))
            (Metric.closedBall (squareCentre r i) R) ω := by
        simpa only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure] using hh
      have hz₀ : ‖z.1 - squareCentre r i‖ ≤ r := by
        rw [← hz.1]
        exact norm_sub_centre_le hr _
      have h := htrial (squareCentre r i) z.1 z.2 hz₀ hz.2
      refine h.trans_eq (measureReal_congr ?_)
      exact hEq.mono fun ω hw => by simp only [mem_ofPred_eq, hw]; rfl
    have hsep : 2 * (R + d / 8) ≤ r * (N : ℝ) := by
      have hn := mul_le_mul_of_nonneg_left hN hr.le
      have hm : 4 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 2)]
      have hm' := mul_le_mul_of_nonneg_right hm hr.le
      dsimp only [R]
      nlinarith only [hn, hm', hr₁, hwin.d_le_one]
    have hsmall : (((Finset.Icc (-N) N).card ^ 2 : ℕ) : ℝ) * cap ≤ κ ^ 2 * τ / 8 := by
      have hh := mul_le_mul_of_nonneg_right hKcap (Real.exp_pos (-(M * A))).le
      dsimp only [cap, τ] at *
      convert hh using 1 <;> ring
    have hV₀ : Real.exp (γ + M * A) ≤ Real.exp H * (κ * τ / 2) := by
      have hh : 1 ≤ Real.exp (2 * A) * κ / 2 := by
        apply (le_div_iff₀ (by norm_num)).2
        have h := mul_le_mul_of_nonneg_right hκA hκ.le
        rw [div_mul_cancel₀ _ hκ.ne'] at h
        linarith only [h]
      have hident : Real.exp H * (κ * τ / 2) =
          Real.exp (γ + M * A) * (Real.exp (2 * A) * κ / 2) := by
        dsimp only [H, τ]
        rw [show κ * Real.exp (-(M * A)) / 2 = Real.exp (-(M * A)) * (κ / 2) by ring,
          show Real.exp (2 * A) * κ / 2 = Real.exp (2 * A) * (κ / 2) by ring,
          ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      rw [hident]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hh
    have hOver' := high_tilt_of_overload hξ.toIsWhiteNoise hr hsep ν F hF hDom
      hcap.le (Real.exp_pos _) hκ hsmall hprob hV₀ (hTf.mono fun _ h => h.2)
    have hOver'' : P.real Over ≤ 2 * P.real {ω | M * A < V ω} :=
      hOver'.trans_eq (congrArg (2 * ·) (measureReal_congr (hV.mono fun ω h => by
        simp only [mem_ofPred_eq, h, T, totalPriorMass, ν', Kernel.comap_apply, id_eq]; rfl)))
    have hMV : 0 < M * A := mul_pos hM₀ (by linarith)
    have hpos := (measureReal_mono (μ := P) (s₁ := {ω | M * A < V ω})
      (s₂ := {ω | M * A < |V ω|}) (fun ω (h : M * A < V ω) =>
        (show M * A < |V ω| from h.trans_le (le_abs_self _)))).trans
      (markov_abs hVint hMV)
    have hneg := (measureReal_mono (μ := P) (s₁ := {ω | V ω < -(M * A) / 3})
      (s₂ := {ω | M * A / 3 < |V ω|}) (fun ω (h : V ω < -(M * A) / 3) =>
        (show M * A / 3 < |V ω| from
          (by linarith only [h] : M * A / 3 < -V ω).trans_le (neg_le_abs _)))).trans
      (markov_abs hVint (by positivity : 0 < M * A / 3))
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    refine (measureReal_union_le _ _).trans ?_
    rw [div_div_eq_mul_div] at hneg
    change P.real {ω | M * A < V ω} ≤ (∫ ω, |V ω| ∂P) / (M * A) at hpos
    change P.real {ω | V ω < -(M * A) / 3} ≤ (∫ ω, |V ω| ∂P) * 3 / (M * A) at hneg
    calc
      _ ≤ 2 * ((∫ ω, |V ω| ∂P) / (M * A)) + ((∫ ω, |V ω| ∂P) * 3 / (M * A)) :=
        add_le_add (hOver''.trans (mul_le_mul_of_nonneg_left hpos (by norm_num))) hneg
      _ = _ := by ring
  have hpriorSmall : ∀ᵐ ω ∂P, ω ∉ Bad' →
      ν' ω (discarded r ℓ (Sω ω)) ≤ ENNReal.ofReal (Real.exp (-(M * A))) ∧
        -(M * A) / 3 ≤ Real.log (T ω).toReal - γ := by
    filter_upwards [hV] with ω hω hn
    have hnot : ω ∉ Bad := fun h => hn (subset_toMeasurable P Bad h)
    have hsmall : ∑' i, min (w i ω) (ENNReal.ofReal cap) ≤ ENNReal.ofReal τ :=
      le_of_not_gt fun h => hnot (Or.inl h)
    refine ⟨?_, by rw [← hω]; exact le_of_not_gt fun h => hnot (Or.inr h)⟩
    rw [discarded_eq]
    change (∑' i, if i ∈ (Sω ω : Set CellIndex) then 0 else w i ω) ≤ ENNReal.ofReal τ
    refine (le_of_eq (tsum_congr fun i => ?_)).trans (discarded_weight hsmall)
    have heq : i ∈ (Sω ω : Set CellIndex) ↔
        i ∈ Retained (ENNReal.ofReal τ) (ENNReal.ofReal cap) (fun i => w i ω) := by
      simp only [Sω, hSeq ω]
    by_cases h : i ∈ (Sω ω : Set CellIndex)
    · rw [ite_eq_left h, ite_eq_left (heq.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun hi => h (heq.2 hi))]
  have hconv := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise a b hab
  have hHeight : Measurable fun p : Ω × (Plane × Plane) =>
      twoEndedHeight η d v ξ a b p.2.1 p.2.2 p.1 :=
    (measurable_uncurry_of_continuous_of_measurable hconv.2.2.2
      (fun z => hconv.2.1 z.1 z.2)).comp measurable_swap
  have hQloss := posterior_discard_bound hξ.toIsWhiteNoise hd hv hab' ν' Q
    (hTf.mono fun _ h => ⟨rfl, h⟩) hTest hS hBad' hpriorSmall hHeight
    (hconv.1.mono fun _ h z => h z.1 z.2)
  rw [measure_univ, mul_one] at hQloss
  have hR : ℓ + r ≤ R := by
    have hm : 1 ≤ M ^ 2 := by nlinarith only [hM, sq_nonneg (M - 2)]
    have hh := mul_le_mul_of_nonneg_right hm hr.le
    dsimp only [ℓ, R]
    nlinarith only [hh]
  have hQbad : Q Eᶜ ≤ _ :=
    (measure_mono (bad_path_subset hr hR hab'.le)).trans
      ((measure_union_le _ _).trans (add_le_add_left hQloss _))
  have hLoss := probability_lost_half hξ.toIsWhiteNoise hd hv ν' hE
    (hTf.mono fun _ h => ⟨rfl, h⟩) hTm (ae_of_all _ fun _ => rfl)
  rw [← hTest Eᶜ hE.compl (fun ω X => not_congr (clamp_retainedPaths hab'.le ω X))] at hLoss
  have hnum : P Bad' ≤ ENNReal.ofReal (5 * (∫ ω, |V ω| ∂P) / (M * A)) := by
    have hh := ENNReal.ofReal_le_ofReal hBprob
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hh
  have hn : 0 ≤ 5 * (∫ ω, |V ω| ∂P) / (M * A) :=
    div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
      (mul_nonneg hM₀.le (by linarith))
  have heq : γ + M * A / 3 = γ + M / 3 * A := by ring
  rw [heq] at hQbad
  refine hLoss.trans (mul_le_mul_right (hQbad.trans ?_) _)
  rw [ENNReal.ofReal_add hn (Real.exp_pos _).le]
  exact add_le_add_left (add_le_add_left (add_le_add_left hnum _) _) _

end KPZ.IntervalLocal
