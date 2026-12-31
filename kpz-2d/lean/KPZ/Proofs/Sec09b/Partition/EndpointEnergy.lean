module

public import KPZ.Proofs.Sec09b.Partition.Observables
import KPZ.Proofs.Sec09b.Partition.CutIdentity
import KPZ.Proofs.Sec09b.Partition.WeightedTail
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Sec09a.PrescribedEnds.Sampling

/-!
# Energy of the partition endpoints

The integrated logarithmic cut inequality in Step 2 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

private theorem lintegral_cutWeight_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hm : Measurable f)
    (hle : ∀ᵐ p ∂μ, f p ≤ g p)
    (h : (∫⁻ p, ENNReal.ofReal (Real.exp (g p)) ∂μ) = 1) :
    (∫ p, f p ∂μ) ≤ 0 := by
  apply exp_integral_le_of_lintegral hf hm
  have hh : (∫⁻ p, ENNReal.ofReal (Real.exp (g p)) ∂μ) = ENNReal.ofReal (Real.exp 0) := by
    rw [h, Real.exp_zero, ENNReal.ofReal_one]
  rw [← hh]
  exact lintegral_mono_ae (hle.mono fun _ h' => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h'))

/-- The expected sum of squared endpoint increments, before absorbing the height term. -/
public theorem endpoint_cut_energy {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v s : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hpaths : SampledPathTails.Stmt) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 < v) (hs : 4 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    let t : ℝ := n * s
    let μ := heightSampledLaw η d v P ξ t
    let γ := velocity η d v P ξ
    (∀ j : Fin n, Integrable (fun p => max 0 (segmentHeight η d v ξ s j.val p - γ * s)) μ) →
    (∑ j : Fin n, ∫ p, segmentIncr s j.val p ^ 2 ∂μ) / (4 * s) ≤
      n * Real.log 2 + deficit η d v P ξ t +
        ∑ j : Fin n, ∫ p, max 0 (segmentHeight η d v ξ s j.val p - γ * s) ∂μ := by
  dsimp only
  intro hi
  let t : ℝ := n * s
  let μ := heightSampledLaw η d v P ξ t
  let γ := velocity η d v P ξ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 2 ≤ t := by dsimp [t]; nlinarith
  obtain ⟨hμ, hfst⟩ := PrescribedEnds.probability_sampled_fst (η := η) hd hv.le ht hξ
  have hF := Foundations.twoEndedIntegrable η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
    0 t (by rwa [zero_add]) 0 0
  have hFint := memLp_one_iff_integrable.mp (hF 1 ENNReal.one_ne_top)
  let F (p : Ω × Path) := twoEndedHeight η d v ξ 0 t 0 0 p.1
  have hFi : Integrable F μ := by
    exact hfst.integrable_comp_of_integrable (g := twoEndedHeight η d v ξ 0 t 0 0) hFint
  have hFm : Measurable F :=
    ((Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
      0 t (by rwa [zero_add])).2.1 0 0).comp hfst.measurable
  have hFe : (∫ p, F p ∂μ) = meanHeight η d v P ξ t := by
    change (∫ p, twoEndedHeight η d v ξ 0 t 0 0 p.1 ∂μ) = _
    have hm : μ.map (Prod.fst : Ω × Path → Ω) = P := hfst.map_eq
    have ha : AEStronglyMeasurable (twoEndedHeight η d v ξ 0 t 0 0) (μ.map Prod.fst) :=
      hm.symm ▸ hFint.aestronglyMeasurable
    rw [← integral_map hfst.measurable.aemeasurable ha, hm]
    rfl
  let E (p : Ω × Path) := (∑ j : Fin n, segmentIncr s j.val p ^ 2) / (4 * s)
  let H (p : Ω × Path) := ∑ j : Fin n, max 0 (segmentHeight η d v ξ s j.val p - γ * s)
  let f (p : Ω × Path) := E p - n * Real.log 2 + F p - (γ * t + H p)
  have he (j : Fin n) : Integrable (fun p : Ω × Path => segmentIncr s j.val p ^ 2) μ :=
    (segmentIncr_memLp (η := η) hpaths hd hv hξ (by linarith) hn j).integrable_sq
  have hEi : Integrable E μ :=
    (integrable_finsetSum _ (fun j _ => he j)).div_const (4 * s)
  have hHi : Integrable H μ := integrable_finsetSum _ (fun j _ => hi j)
  have hfi : Integrable f μ :=
    ((hEi.sub (integrable_const _)).add hFi).sub ((integrable_const _).add hHi)
  have hEm : Measurable E :=
    (Finset.measurable_sum _ fun j _ => (measurable_segmentIncr s j.val).pow_const 2).div_const _
  have hHm : Measurable H := Finset.measurable_sum _ fun j _ =>
    measurable_const.max ((measurable_segmentHeight hd hv.le hξ.toIsWhiteNoise
      (by linarith) j.val).sub_const _)
  have hfm : Measurable f :=
    ((hEm.sub_const _).add hFm).sub (measurable_const.add hHm)
  have hsum (p : Ω × Path) : ∑ j : Fin n, segmentHeight η d v ξ s j.val p ≤ γ * t + H p := by
    calc
      _ ≤ ∑ j : Fin n, (γ * s + max 0 (segmentHeight η d v ξ s j.val p - γ * s)) :=
        Finset.sum_le_sum fun j _ => by linarith only [le_max_right 0 (segmentHeight η d v ξ s j.val p - γ * s)]
      _ = _ := by
        simp only [H, t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hmean : (∫ p, f p ∂μ) ≤ 0 := by
    by_cases h : n = 1
    · have hends := sampled_partition_endpoints (η := η) hd hv.le hξ.toIsWhiteNoise ht
      refine integral_nonpos_of_ae ?_
      filter_upwards [hends] with p hp
      have hts : t = s := by simp [t, h]
      have hseg : ∀ j : Fin n, j.val = 0 := by intro j; have := j.isLt; omega
      have hE : E p = 0 := by
        simp only [E, hseg, segmentIncr, Nat.cast_zero, zero_mul, zero_add, one_mul, ← hts,
          hp.1, hp.2, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          Finset.sum_const_zero, zero_div]
      have hH : (∑ j : Fin n, segmentHeight η d v ξ s j.val p) = F p := by
        simp only [hseg, segmentHeight, Nat.cast_zero, zero_mul, zero_add, one_mul, ← hts,
          hp.1, hp.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h, one_nsmul, F]
      have hh := hsum p
      rw [hH] at hh
      change E p - n * Real.log 2 + F p - (γ * t + H p) ≤ 0
      linarith only [hE, hh, mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hk : 1 ≤ k := by omega
      have hcut := lintegral_cutWeight (η := η) hξ hd hv hs k hk
      refine lintegral_cutWeight_le hfi hfm ?_ hcut
      exact Eventually.of_forall fun p => by
        change f p ≤ E p - k * Real.log 2 + F p - _
        dsimp only [f]
        have hkl := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (↑(k + 1) : ℝ) by exact_mod_cast Nat.le_succ k)
          (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
        linarith only [hsum p, hkl]
  change (∫ p, E p - n * Real.log 2 + F p - (γ * t + H p) ∂μ) ≤ 0 at hmean
  have hC₁ : Integrable (fun _ : Ω × Path => (n : ℝ) * Real.log 2) μ := integrable_const _
  have hC₂ : Integrable (fun _ : Ω × Path => γ * t) μ := integrable_const _
  have hEa : Integrable (fun p => E p - n * Real.log 2) μ := hEi.sub hC₁
  have hLa : Integrable (fun p => E p - n * Real.log 2 + F p) μ := hEa.add hFi
  have hRa : Integrable (fun p => γ * t + H p) μ := hC₂.add hHi
  rw [integral_sub hLa hRa, integral_add hEa hFi, integral_sub hEi hC₁, hFe,
    integral_add hC₂ hHi] at hmean
  have hHe : (∫ p, H p ∂μ) =
      ∑ j : Fin n, ∫ p, max 0 (segmentHeight η d v ξ s j.val p - γ * s) ∂μ :=
    integral_finsetSum _ (fun j _ => hi j)
  rw [hHe] at hmean
  simp only [integral_const, probReal_univ, one_smul, E, integral_div,
    integral_finsetSum _ (fun j _ => he j)] at hmean
  change (∑ j : Fin n, ∫ p, segmentIncr s j.val p ^ 2 ∂μ) / (4 * s) ≤
    n * Real.log 2 + (γ * t - meanHeight η d v P ξ t) +
      ∑ j : Fin n, ∫ p, max 0 (segmentHeight η d v ξ s j.val p - γ * s) ∂μ
  linarith only [hmean]

end KPZ.Partition
