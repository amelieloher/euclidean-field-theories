module

public import SigmaModel.Proofs.Euclid.Noise.GridLimit

/-!
# Finite-time suprema of Euclidean Brownian noise
P2:L2635. Countable dyadic evaluations give a measurable all-path majorant;
the mesh bounds give every finite moment.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Matrix Topology

namespace SigmaModel.EuclidNoiseProof

noncomputable section

private def sampledGrid {Ω : Type*} (B : Ω → ℝ → ℝ) (ξ : Ω) : Grid :=
  fun n k => B ξ ((k : ℝ) / 2^n)

private theorem sampledGrid_good {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ)
    (hzero : ∀ ξ, B ξ 0 = 0) (v : ℝ≥0)
    (hlaw : ∀ n k, HasLaw (fun ξ => gridIncrement n k (sampledGrid B ξ))
      (gaussianReal 0 (v / 2^n)) μ) :
    ∀ᵐ ξ ∂μ, GridOK (sampledGrid B ξ) := by
  let F := fun n k ξ => gridIncrement n k (sampledGrid B ξ)
  have hs : ∀ᵐ ξ ∂μ, ∀ M, Summable (gridBound (sampledGrid B ξ) M) := by
    apply ae_all_iff.mpr
    intro M
    have h := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
      (dyadicBound_summableLp F v hlaw M 1 le_rfl (by simp))
    filter_upwards [h] with ξ hξ
    change Summable (fun n => ‖gridBound (sampledGrid B ξ) M n‖) at hξ
    simpa only [Real.norm_eq_abs, abs_of_nonneg (gridBound_nonneg (sampledGrid B ξ) M _)] using hξ
  filter_upwards [hs] with ξ hξ
  refine ⟨fun n => by simp [sampledGrid,hzero], ?_, hξ⟩
  intro n k
  unfold sampledGrid
  congr 1
  push_cast
  rw [pow_succ]
  ring

private theorem sampledGrid_limit {Ω : Type*} (B : Ω → ℝ → ℝ)
    (ξ : Ω) (hB : Continuous (B ξ)) (h : GridOK (sampledGrid B ξ)) (t : ℝ≥0) :
    gridLimit (sampledGrid B ξ) t = B ξ t := by
  have hf := meshEval_tendsto h t
  have he : (fun n => meshEval (sampledGrid B ξ) n t) =
      fun n => B ξ (meshTime n t) := rfl
  rw [he] at hf
  exact tendsto_nhds_unique hf ((hB.tendsto _).comp (meshTime_tendsto t))

private def clippedTime (M : ℕ) (p : ℕ × ℕ) : ℝ :=
  min (M : ℝ) ((p.2 : ℝ) / 2^p.1)

private theorem clippedTime_mem (M : ℕ) (p : ℕ × ℕ) : clippedTime M p ∈ Set.Icc 0 (M : ℝ) :=
  ⟨le_min (by positivity) (by positivity), min_le_left ..⟩

private def pathMax {Ω : Type*} (B : Ω → ℝ → ℝ) (M : ℕ) (ξ : Ω) : ℝ :=
  ⨆ p : ℕ × ℕ, ‖B ξ (clippedTime M p)‖

private theorem pathMax_bdd {Ω : Type*} (B : Ω → ℝ → ℝ) (M : ℕ) (ξ : Ω)
    (hB : Continuous (B ξ)) :
    BddAbove (Set.range fun p : ℕ × ℕ => ‖B ξ (clippedTime M p)‖) :=
  ((isCompact_Icc.image hB.norm).bddAbove).mono (by
    rintro r ⟨p,rfl⟩
    exact ⟨clippedTime M p, clippedTime_mem M p, rfl⟩)

private theorem pathMax_le {Ω : Type*} (B : Ω → ℝ → ℝ) (M : ℕ) (ξ : Ω)
    (hB : Continuous (B ξ)) (t : ℝ) (ht : t ∈ Set.Icc 0 (M : ℝ)) :
    ‖B ξ t‖ ≤ pathMax B M ξ := by
  let r : ℝ≥0 := ⟨t,ht.1⟩
  have he (n : ℕ) : clippedTime M (n,meshIndex n r) = meshTime n r :=
    min_eq_right ((meshTime_le n r).trans ht.2)
  have hlim : Tendsto (fun n => ‖B ξ (meshTime n r)‖) atTop (𝓝 ‖B ξ t‖) :=
    (hB.norm.tendsto _).comp (meshTime_tendsto r)
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => by
    rw [← he n]
    exact le_ciSup (pathMax_bdd B M ξ hB) (n,meshIndex n r)

private theorem pathMax_measurable {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → ℝ → ℝ) (hB : ∀ t, Measurable (fun ξ => B ξ t)) (M : ℕ) :
    Measurable (pathMax B M) :=
  Measurable.iSup fun p : ℕ × ℕ => (hB (clippedTime M p)).norm

private theorem pathMax_nonneg {Ω : Type*} (B : Ω → ℝ → ℝ) (M : ℕ) (ξ : Ω)
    (hB : Continuous (B ξ)) :
    0 ≤ pathMax B M ξ :=
  (norm_nonneg _).trans (le_ciSup (pathMax_bdd B M ξ hB) (0,0))

private theorem pathMax_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ)
    (hB : ∀ ξ, Continuous (B ξ)) (hBm : ∀ t, Measurable (fun ξ => B ξ t))
    (v : ℝ≥0) (hzero : ∀ ξ, B ξ 0 = 0)
    (hlaw : ∀ n k, HasLaw (fun ξ => gridIncrement n k (sampledGrid B ξ))
      (gaussianReal 0 (v / 2^n)) μ)
    (M : ℕ) (p : ℝ≥0) : MemLp (pathMax B M) (p : ℝ≥0∞) μ := by
  let q : ℝ≥0∞ := max 1 (p : ℝ≥0∞)
  have hq : 1 ≤ q := le_max_left .. 
  have hqt : q ≠ ∞ := by simp [q]
  let F := fun n k ξ => gridIncrement n k (sampledGrid B ξ)
  have hsum := memLp_tsum_of_summable_eLpNorm (dyadicBound F M) q hq
    (dyadicBound_summableLp F v hlaw M q hq hqt)
  have hsum' : MemLp (fun ξ => (M+1 : ℝ) * ∑' n, dyadicBound F M n ξ) q μ :=
    hsum.const_mul _
  have hgood := sampledGrid_good μ B hzero v hlaw
  have hdom : ∀ᵐ ξ ∂μ, ‖pathMax B M ξ‖ ≤
      ‖(M+1 : ℝ) * ∑' n, dyadicBound F M n ξ‖ := by
    filter_upwards [hgood] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (pathMax_nonneg B M ξ (hB ξ))]
    apply le_trans _ (le_abs_self _)
    apply ciSup_le
    intro k
    let t : ℝ≥0 := ⟨clippedTime M k, (clippedTime_mem M k).1⟩
    have h := gridLimit_bound hξ M t (clippedTime_mem M k).2
    rw [sampledGrid_limit B ξ (hB ξ) hξ t] at h
    exact h
  exact (hsum'.mono (pathMax_measurable B hBm M).aestronglyMeasurable hdom).mono_exponent
    (le_max_right ..)

private theorem coord_increment_law {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (b : ℝ) (hb : 0 < b) (N : EuclidNoise ι d) (hN : N.IsBrownian b)
    (c : EuclidCoord ι d) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    letI := N.space
    HasLaw (fun ξ => N.path ξ t c - N.path ξ s c)
      (gaussianReal 0 (2 * (t-s) / b).toNNReal) N.law := by
  let := N.space
  have h := hN.2.2.2 1 (fun _ => s) (fun _ => t) (fun _ => ⟨hs,hst⟩)
    (fun i j hij => False.elim (by omega))
  have hpath (r : ℝ) : Measurable (fun ξ => N.path ξ r) :=
    hN.2.1.comp (measurable_id.prodMk measurable_const)
  have hm : Measurable (fun ξ (_ : Fin 1) => N.path ξ t - N.path ξ s) :=
    measurable_pi_iff.mpr fun _ => (hpath _).sub (hpath _)
  have hg := gaussianCoords_diagonal (I := EuclidCoord ι d)
    (fun _ => 2 * (t-s) / b)
    (fun _ => div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hst)) hb.le)
  simp_rw [Matrix.smul_one_eq_diagonal, hg] at h
  have h' := congrArg (Measure.map (Function.eval (0 : Fin 1))) h
  rw [Measure.map_map (measurable_pi_apply _) hm, (measurePreserving_eval _ _).map_eq] at h'
  change N.law.map (fun ξ => N.path ξ t - N.path ξ s) = _ at h'
  have h'' := congrArg (Measure.map (Function.eval c)) h'
  have hm₂ : Measurable (fun ξ => N.path ξ t - N.path ξ s) := (hpath t).sub (hpath s)
  rw [Measure.map_map (measurable_pi_apply c) hm₂, (measurePreserving_eval _ c).map_eq] at h''
  refine ⟨((measurable_pi_apply c).comp (hpath t) |>.sub
    ((measurable_pi_apply c).comp (hpath s))).aemeasurable, ?_⟩
  simpa only [Function.comp_def, Pi.sub_apply] using h''

end
end SigmaModel.EuclidNoiseProof

namespace SigmaModel

open EuclidNoiseProof in
theorem EuclidNoiseMoments.proof : EuclidNoiseMoments.Stmt := by
  intro ι _ _ d b N hb hN
  let := N.space
  have : IsProbabilityMeasure N.law := hN.1
  intro T hT
  let M := ⌈T⌉₊
  let v := (2/b : ℝ).toNNReal
  have hv : (v : ℝ) = 2/b := Real.coe_toNNReal _ (by positivity)
  let B := fun (c : EuclidCoord ι d) ξ t => N.path ξ t c
  have hB (c : EuclidCoord ι d) (ξ : N.Ω) : Continuous (B c ξ) :=
    (continuous_apply c).comp (hN.2.2.1 ξ).1
  have hBm (c : EuclidCoord ι d) (t : ℝ) : Measurable (fun ξ => B c ξ t) :=
    (measurable_pi_apply c).comp (hN.2.1.comp (measurable_id.prodMk measurable_const))
  have hzero (c : EuclidCoord ι d) (ξ : N.Ω) : B c ξ 0 = 0 :=
    congrFun (hN.2.2.1 ξ).2 c
  have hlaw (c : EuclidCoord ι d) (n k : ℕ) : HasLaw
      (fun ξ => gridIncrement n k (sampledGrid (B c) ξ))
        (gaussianReal 0 (v / 2^n)) N.law := by
    have h := coord_increment_law b hb N hN c ((k : ℝ)/2^n) ((k+1 : ℕ)/2^n)
      (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))
    have he : (2 * (((k+1 : ℕ) : ℝ) / 2^n - (k : ℝ)/2^n) / b).toNNReal = v / 2^n := by
      apply NNReal.eq
      have hnon : 0 ≤ 2 * (((k+1 : ℕ) : ℝ) / 2^n - (k : ℝ)/2^n) / b := by
        apply div_nonneg (mul_nonneg (by norm_num) _) hb.le
        apply sub_nonneg.mpr
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
      rw [Real.coe_toNNReal _ hnon]
      push_cast
      rw [hv]
      ring
    rw [he] at h
    exact h
  let m := fun ξ => ∑ c : EuclidCoord ι d, pathMax (B c) M ξ
  have hm : Measurable m :=
    Finset.measurable_sum _ fun c _ => pathMax_measurable (B c) (hBm c) M
  refine ⟨m, hm.stronglyMeasurable, ?_, ?_⟩
  · intro p
    exact memLp_finsetSum _ fun c _ => pathMax_memLp N.law (B c) (hB c) (hBm c) v
      (hzero c) (hlaw c) M p
  · intro ξ t ht
    have hn : 0 ≤ m ξ := sum_nonneg fun c _ => pathMax_nonneg (B c) M ξ (hB c ξ)
    apply (pi_norm_le_iff_of_nonneg hn).mpr
    intro c
    exact (pathMax_le (B c) M ξ (hB c ξ) t
      ⟨ht.1, ht.2.trans (Nat.le_ceil _)⟩).trans
      (single_le_sum (fun j _ => pathMax_nonneg (B j) M ξ (hB j ξ)) (mem_univ c))

end SigmaModel
