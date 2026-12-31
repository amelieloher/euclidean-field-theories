module

public import SigmaModel.Proofs.Euclid.Noise.Dyadic
public import SigmaModel.Proofs.Euclid.Noise.GridLaw

/-!
# Scalar continuous Gaussian noise
P2:L2570. A continuous modification of the consistent dyadic Gaussian process.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Matrix Topology

namespace SigmaModel.EuclidNoiseProof

noncomputable section

private theorem measurable_good : MeasurableSet {z : Grid | GridOK z} := by
  have hsum (M : ℕ) : MeasurableSet {z : Grid | Summable (gridBound z M)} := by
    have he : {z : Grid | Summable (gridBound z M)} =
        {z : Grid | (∑' n, ‖gridBound z M n‖ₑ) < ∞} := by
      ext z
      simp only [Set.mem_ofPred_eq, lt_top_iff_ne_top, tsum_enorm_ne_top_iff_summable_norm]
      simp only [Real.norm_eq_abs, abs_of_nonneg (gridBound_nonneg z M _)]
    rw [he]
    exact measurableSet_lt (Measurable.tsum fun n =>
      (measurable_dyadicBound gridIncrement gridIncrement_measurable M n).enorm) measurable_const
  rw [show {z : Grid | GridOK z} =
      (⋂ n : ℕ, {z | z n 0 = 0}) ∩
      (⋂ n : ℕ, ⋂ k : ℕ, {z | z (n+1) (2*k) = z n k}) ∩
      (⋂ M : ℕ, {z | Summable (gridBound z M)}) by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.zero,h.consistent⟩,h.sum_bound⟩,
      fun h => ⟨h.1.1,h.1.2,h.2⟩⟩]
  exact ((MeasurableSet.iInter fun n => measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
      measurableSet_eq_fun (by fun_prop) (by fun_prop))).inter (MeasurableSet.iInter hsum)

private theorem ae_good (ν : Measure Grid) [IsProbabilityMeasure ν] (v : ℝ≥0)
    (hc : ∀ᵐ z ∂ν, ∀ n k, z n 0 = 0 ∧ z (n+1) (2*k) = z n k)
    (hlaw : ∀ n k, HasLaw (gridIncrement n k) (gaussianReal 0 (v / 2^n)) ν) :
    ∀ᵐ z ∂ν, GridOK z := by
  have hs : ∀ᵐ z ∂ν, ∀ M, Summable (gridBound z M) := by
    apply ae_all_iff.mpr
    intro M
    have h := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
      (dyadicBound_summableLp gridIncrement v hlaw M 1 le_rfl (by simp))
    filter_upwards [h] with z hz
    change Summable (fun n => ‖gridBound z M n‖) at hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (gridBound_nonneg z M _)] using hz
  filter_upwards [hc,hs] with z hz hsum
  exact ⟨fun n => (hz n 0).1, fun n k => (hz n k).2, hsum⟩

private def scalarPath (z : Grid) (t : ℝ) : ℝ := by
  classical
  exact if GridOK z then gridLimit z t.toNNReal else 0

private theorem scalarPath_measurable : Measurable (Function.uncurry scalarPath) := by
  classical
  let f := fun n (p : Grid × ℝ) =>
    if GridOK p.1 then meshEval p.1 n p.2.toNNReal else 0
  have hm (n : ℕ) : Measurable (f n) := by
    exact Measurable.ite (measurable_good.preimage measurable_fst)
      (meshEval_measurable n |>.comp
        (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp measurable_snd)))
      measurable_const
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases h : GridOK p.1
  · simpa [f, scalarPath, h, Function.uncurry] using meshEval_tendsto h p.2.toNNReal
  · simp [f, scalarPath, h, Function.uncurry]

private theorem scalarPath_continuous (z : Grid) : Continuous (scalarPath z) := by
  classical
  by_cases h : GridOK z
  · rw [show scalarPath z = gridLimit z ∘ Real.toNNReal from by
      funext t; simp [scalarPath,h]]
    exact (continuous_gridLimit h).comp continuous_real_toNNReal
  · rw [show scalarPath z = fun _ => 0 from by funext t; simp [scalarPath,h]]
    exact continuous_const

private theorem scalarPath_zero (z : Grid) : scalarPath z 0 = 0 := by
  classical
  by_cases h : GridOK z <;> simp [scalarPath,h, gridLimit_zero]

private theorem scalarPath_eval_measurable (t : ℝ) : Measurable (fun z => scalarPath z t) :=
  scalarPath_measurable.comp (measurable_id.prodMk (measurable_const (a := t)))

private theorem scalarPath_law (ν : Measure Grid) [IsProbabilityMeasure ν] (v : ℝ≥0)
    (hgood : ∀ᵐ z ∂ν, GridOK z)
    (hlaw : ∀ n K : ℕ, ν.map (fun z (k : Fin K) => gridIncrement n k.val z) =
      Bg.gaussianCoords 0 (((v : ℝ) / 2^n) • (1 : Matrix (Fin K) (Fin K) ℝ)))
    (m : ℕ) (s t : Fin m → ℝ) (hst : ∀ i, 0 ≤ s i ∧ s i ≤ t i)
    (hord : ∀ i j, i < j → t i ≤ s j) :
    ν.map (fun z i => scalarPath z (t i) - scalarPath z (s i)) =
      Measure.pi (fun i => gaussianReal 0 ((v : ℝ) * (t i - s i)).toNNReal) := by
  let s' := fun i => (s i).toNNReal
  let t' := fun i => (t i).toNNReal
  have hs (i : Fin m) : (s' i : ℝ) = s i := Real.coe_toNNReal _ (hst i).1
  have ht (i : Fin m) : (t' i : ℝ) = t i :=
    Real.coe_toNNReal _ ((hst i).1.trans (hst i).2)
  have hn (i : Fin m) : s' i ≤ t' i := by
    apply NNReal.coe_le_coe.mp
    rw [hs,ht]
    exact (hst i).2
  have hn' (i j : Fin m) (hij : i < j) : t' i ≤ s' j := by
    apply NNReal.coe_le_coe.mp
    rw [ht,hs]
    exact hord i j hij
  let w := fun n i => (v : ℝ) * (meshTime n (t' i) - meshTime n (s' i))
  let wlim := fun i => (v : ℝ) * (t i - s i)
  have hw (n : ℕ) (i : Fin m) : 0 ≤ w n i := by
    apply mul_nonneg v.coe_nonneg
    apply sub_nonneg.mpr
    unfold meshTime
    exact div_le_div_of_nonneg_right (by exact_mod_cast meshIndex_mono n (hn i))
      (by positivity)
  have hwlim (i : Fin m) : 0 ≤ wlim i := mul_nonneg v.coe_nonneg (sub_nonneg.mpr (hst i).2)
  have hwconv (i : Fin m) : Tendsto (fun n => w n i) atTop (𝓝 (wlim i)) := by
    have h := (meshTime_tendsto (t' i)).sub (meshTime_tendsto (s' i))
    simpa [w,wlim,hs,ht] using h.const_mul (v : ℝ)
  let P := Measure.pi (fun _ : Fin m => gaussianReal 0 1)
  let X := fun n z i => meshEval z n (t' i) - meshEval z n (s' i)
  let Y := fun n (x : Fin m → ℝ) i => Real.sqrt (w n i) * x i
  let x := fun z i => scalarPath z (t i) - scalarPath z (s i)
  let y := fun (x : Fin m → ℝ) i => Real.sqrt (wlim i) * x i
  have hm (r : ℝ≥0) (n : ℕ) : Measurable (fun z => meshEval z n r) :=
    (meshEval_measurable n).comp (measurable_id.prodMk measurable_const)
  have hX (n : ℕ) : Measurable (X n) :=
    measurable_pi_iff.mpr fun i => (hm _ n).sub (hm _ n)
  have hY (n : ℕ) : Measurable (Y n) := by dsimp [Y]; fun_prop
  have hx : Measurable x := measurable_pi_iff.mpr fun i =>
    (scalarPath_eval_measurable _).sub (scalarPath_eval_measurable _)
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hlimX : ∀ᵐ z ∂ν, Tendsto (fun n => X n z) atTop (𝓝 (x z)) := by
    filter_upwards [hgood] with z hz
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [X,x,scalarPath,ite_eq_left hz] using
      (meshEval_tendsto hz (t' i)).sub (meshEval_tendsto hz (s' i))
  have hlimY : ∀ᵐ z ∂P, Tendsto (fun n => Y n z) atTop (𝓝 (y z)) := by
    apply Eventually.of_forall
    intro z
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((Real.continuous_sqrt.tendsto _).comp (hwconv i)).mul_const _
  have hYlaw (n : ℕ) : P.map (Y n) = Measure.pi (fun i => gaussianReal 0 (w n i).toNNReal) := by
    change (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map
      (fun x i => Real.sqrt (w n i) * x i) = _
    rw [Measure.pi_map_pi (f := fun i x => Real.sqrt (w n i) * x)
      (fun i => (measurable_const.mul measurable_id).aemeasurable)]
    congr 1
    funext i
    rw [← gaussianReal_map_sqrt_mul (w n i).toNNReal, Real.coe_toNNReal _ (hw n i)]
  have hXlaw (n : ℕ) : ν.map (X n) =
      Measure.pi (fun i => gaussianReal 0 (w n i).toNNReal) := by
    have h := dyadic_interval_law ν v hlaw n (fun i => meshIndex n (s' i))
      (fun i => meshIndex n (t' i)) (fun i => meshIndex_mono n (hn i))
      (fun i j hij => meshIndex_mono n (hn' i j hij))
    rw [show X n = (fun z i => z n (meshIndex n (t' i)) - z n (meshIndex n (s' i))) from rfl, h]
    congr 1
    funext i
    congr 1
    congr 1
    dsimp [w]
    unfold meshTime
    ring
  have he : ν.map x = P.map y :=
    map_eq_of_ae_tendsto ν P X Y x y hX hY hx hy hlimX hlimY
      (fun n => (hXlaw n).trans (hYlaw n).symm)
  rw [he]
  change (Measure.pi (fun _ : Fin m => gaussianReal 0 1)).map
    (fun x i => Real.sqrt (wlim i) * x i) = _
  rw [Measure.pi_map_pi (f := fun i x => Real.sqrt (wlim i) * x)
    (fun i => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  rw [← gaussianReal_map_sqrt_mul (wlim i).toNNReal, Real.coe_toNNReal _ (hwlim i)]

private theorem singleton_gaussian (v : ℝ) (hv : 0 ≤ v) :
    (gaussianReal 0 v.toNNReal).map (fun r (_ : EuclidCoord Unit 1) => r) =
      Bg.gaussianCoords 0 (v • (1 : Matrix (EuclidCoord Unit 1) (EuclidCoord Unit 1) ℝ)) := by
  rw [Matrix.smul_one_eq_diagonal, gaussianCoords_diagonal _ (fun _ => hv)]
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have he : (fun r : ℝ => fun _ : EuclidCoord Unit 1 => r) ⁻¹' (Set.univ.pi s) =
      s ((),0) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact ⟨fun h => h ((),0), fun h i => by rw [Subsingleton.elim i ((),0)]; exact h⟩
  rw [he, show (univ : Finset (EuclidCoord Unit 1)) = {((),0)} from by
    ext i; simp [Subsingleton.elim i ((),0)], prod_singleton]

end
end SigmaModel.EuclidNoiseProof

namespace SigmaModel

open EuclidNoiseProof in
theorem EuclidScalarNoise.proof : EuclidScalarNoise.Stmt := by
  intro b hb
  obtain ⟨ν, hν, hcons, hdy⟩ := EuclidDyadicNoise.proof b hb
  let v := (2/b : ℝ).toNNReal
  have hv : (v : ℝ) = 2/b := Real.coe_toNNReal _ (by positivity)
  have hlaw (n K : ℕ) : ν.map (fun z (k : Fin K) => gridIncrement n k.val z) =
      Bg.gaussianCoords 0 (((v : ℝ) / 2^n) • (1 : Matrix (Fin K) (Fin K) ℝ)) := by
    rw [show (fun z (k : Fin K) => gridIncrement n k.val z) =
        (fun z (k : Fin K) => z n (k.val+1) - z n k.val) from rfl,
      hdy, hv, div_div]
  have hgood := ae_good ν v hcons (dyadic_single_law ν v hlaw)
  let N : EuclidNoise Unit 1 := ⟨Grid, inferInstance, ν, fun z t _ => scalarPath z t⟩
  refine ⟨N, hν, ?_, ?_, ?_⟩
  · exact measurable_pi_iff.mpr fun _ => scalarPath_measurable
  · intro z
    exact ⟨continuous_pi fun _ => scalarPath_continuous z, funext fun _ => scalarPath_zero z⟩
  · intro m s t hst hord
    let F := fun z i => scalarPath z (t i) - scalarPath z (s i)
    let K := fun (a : Fin m → ℝ) i (_ : EuclidCoord Unit 1) => a i
    have hm : Measurable F := measurable_pi_iff.mpr fun i =>
      (scalarPath_eval_measurable _).sub (scalarPath_eval_measurable _)
    change ν.map (K ∘ F) = _
    rw [← Measure.map_map (by dsimp [K]; fun_prop) hm,
      scalarPath_law ν v hgood hlaw m s t hst hord,
      Measure.pi_map_pi (fun i => (by fun_prop : Measurable
        (fun r : ℝ => fun _ : EuclidCoord Unit 1 => r)).aemeasurable)]
    congr 1
    funext i
    rw [singleton_gaussian _ (mul_nonneg (by positivity) (sub_nonneg.mpr (hst i).2)),
      hv]
    ring_nf

end SigmaModel
