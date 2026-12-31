module

public import KPZ.Proofs.Foundations.Noise.CompactTails
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import KPZ.Proofs.Foundations.Noise.MartingaleL1
import KPZ.Proofs.Foundations.Noise.PartialSumMartingale
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Locally uniform convergence along smooth families -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal InnerProductSpace Topology

namespace KPZ.Foundations.Noise

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} {e : ℕ → NoiseSpace l}
  {n : ℕ} {R : ℝ} {g : (Fin n → ℝ) → NoiseSpace l}

private theorem cauchy_boxSum_L1 (hξ : IsWhiteNoise l ξ P)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hR : 0 ≤ R) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf : ∀ N, Integrable (boxSum (R := R) (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous) P) :
    CauchySeq (fun N => (hf N).toL1 (boxSum (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous)) := by
  let G (p : (Fin n → ℝ) × ℝ) := g p.1
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hg.comp contDiff_fst
  let F (N : ℕ) := boxSum (R := R) (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous
  let L (N : ℕ) := (hf N).toL1 (F N)
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨B, hB⟩ := small_lintegral_boxSum_tail hξ he hR G hG
    (isCompact_singleton (x := (0 : ℝ))) hε
  have hbound (N M : ℕ) (hm : B ≤ M) (hmn : M ≤ N) : dist (L N) (L M) < ε := by
    have htail (ω : Ω) : F N ω - F M ω =
        boxSum (Finset.Ico (M + 1) (N + 1)) e (ξ ∘ e) g hg.continuous ω := by
      exact (Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hmn)).symm
    apply (ENNReal.ofReal_lt_ofReal_iff hε).1
    rw [← edist_dist, Integrable.edist_toL1_toL1]
    simp_rw [edist_eq_enorm_sub, htail]
    exact hB (N + 1) (M + 1) (hm.trans (Nat.le_succ M)) (Nat.succ_le_succ hmn) 0 (mem_singleton _)
  refine ⟨B, fun N hN M hM => ?_⟩
  rcases le_total M N with h | h
  · exact hbound N M hM h
  · rw [dist_comm]
    exact hbound M N hN h

private theorem ae_tendsto_boxSum (hξ : IsWhiteNoise l ξ P)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hR : 0 ≤ R) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, ∃ f : C(ParamBox n R, ℝ),
      Tendsto (fun N => boxSum (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous ω) atTop (𝓝 f) := by
  let E := C(ParamBox n R, ℝ)
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let v (i : ℕ) : E := ⟨fun x => ⟪e i, g x.1⟫_ℝ,
    (innerSL ℝ (e i)).continuous.comp (hg.continuous.comp continuous_subtype_val)⟩
  let X (i : ℕ) (ω : Ω) : E := ξ (e i) ω • v i
  have hm (i : ℕ) : StronglyMeasurable (X i) :=
    (measurable_eval hξ (e i)).stronglyMeasurable.smul_const _
  have hind : iIndepFun X P :=
    (iIndepFun_whiteNoiseCoordinates hξ e (orthogonal_of_orthonormal_nonzero he)).comp
      (fun i (t : ℝ) => t • v i) (fun _ => (continuous_id.smul continuous_const).measurable)
  have hi (i : ℕ) : Integrable (X i) P :=
    ((memLp_eval hξ (e i)).integrable one_le_two).smul_const _
  have h0 (i : ℕ) : ∫ ω, X i ω ∂P = 0 := by
    simp only [X, integral_smul_const, hξ.integral_eq_zero, zero_smul]
  have hmart := martingale_sum_range_succ hm hind hi h0
  have hef (N : ℕ) : boxSum (R := R) (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous =
      ∑ i ∈ Finset.range (N + 1), X i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  have hf (N : ℕ) : Integrable (boxSum (R := R) (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous) P := by
    rw [hef]
    exact hmart.integrable N
  have hc := cauchy_boxSum_L1 hξ he hR hg hf
  simp_rw [hef] at hc ⊢
  exact ae_tendsto_of_martingale_cauchy_L1 hmart hc

private theorem ae_tendstoUniformlyOn_box (hξ : IsWhiteNoise l ξ P)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hR : 0 ≤ R) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn
      (fun N x => seriesPartial e (ξ ∘ e) N (g x) ω)
      (fun x => seriesVersion e (ξ ∘ e) (g x) ω) atTop (ParamBox n R) := by
  filter_upwards [ae_tendsto_boxSum hξ he hR hg] with ω hω
  obtain ⟨f, hf⟩ := hω
  let F (N : ℕ) := boxSum (R := R) (Finset.range (N + 1)) e (ξ ∘ e) g hg.continuous ω
  have hF (N : ℕ) (x : ParamBox n R) : F N x = seriesPartial e (ξ ∘ e) (N + 1) (g x.1) ω :=
    boxSum_apply _ _ _ _ _ _ _
  have hlim (x : ParamBox n R) : seriesVersion e (ξ ∘ e) (g x.1) ω = f x := by
    apply seriesVersion_eq
    apply (tendsto_add_atTop_iff_nat 1).1
    have hfx : Tendsto (fun N => F N x) atTop (𝓝 (f x)) :=
      (continuous_eval_const x).continuousAt.tendsto.comp hf
    simpa only [hF] using hfx
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf ε hε
  refine eventually_atTop.2 ⟨N + 1, fun m hm x hx => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let y : ParamBox n R := ⟨x, hx⟩
  change dist (seriesVersion e (ξ ∘ e) (g y.1) ω)
    (seriesPartial e (ξ ∘ e) (j + 1) (g y.1) ω) < ε
  rw [hlim y, ← hF j y]
  exact ((ContinuousMap.norm_coe_le_norm (f - F j) y).trans_lt
    (by simpa only [dist_eq_norm, norm_sub_rev] using hN j (by omega)))

/-- Almost surely the full sequence converges uniformly on every compact set
along the given smooth family, including for an incomplete orthonormal system. -/
theorem ae_tendstoLocallyUniformly_seriesPartial (hξ : IsWhiteNoise l ξ P)
    (he : Orthonormal ℝ (fun i : {i | e i ≠ 0} => e i))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ᵐ ω ∂P, TendstoLocallyUniformly
      (fun N x => seriesPartial e (ξ ∘ e) N (g x) ω)
      (fun x => seriesVersion e (ξ ∘ e) (g x) ω) atTop := by
  have ha := ae_all_iff.2 fun m : ℕ =>
    ae_tendstoUniformlyOn_box hξ he (R := (m : ℝ)) (by positivity) hg
  filter_upwards [ha] with ω hω
  apply tendstoLocallyUniformly_iff_forall_isCompact.2
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_ge B
  apply (hω m).mono
  intro x hx
  constructor <;> intro i
  · have hb := (norm_le_pi_norm x i).trans ((hB x hx).trans hm)
    rw [Real.norm_eq_abs, abs_le] at hb
    exact hb.1
  · have hb := (norm_le_pi_norm x i).trans ((hB x hx).trans hm)
    rw [Real.norm_eq_abs, abs_le] at hb
    exact hb.2

end KPZ.Foundations.Noise
