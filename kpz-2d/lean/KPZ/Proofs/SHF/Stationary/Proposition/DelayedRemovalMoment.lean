module

public import KPZ.Proofs.SHF.Stationary.Proposition.DelayedRemovalMass
public import KPZ.Defs.SHF.Parameters
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedIndep
import KPZ.Proofs.SHF.Junction
import KPZ.Proofs.Foundations.Flow.Stationary.Tools
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Proposition 4.1 of the SHF paper, Step 6: Theorem 3.1 for the delayed noise

`paper-shf/sections/04-stationary.tex:180-184`. "So, as in the proof of Corollary 3.3(ii), the
ratio is the ratio (e.ratio) of the removal of `J₀` for the noise `W'`, the times `I`, the path
interval `[s - σ/2, t + ς]` and the law of ends proportional to
`e^{H_{s-σ/2}(x)} p_{t-s+ς+σ/2}(y - x) g(y) dx dy`. The interval `J₀` is the middle half of
`J = [s+ς-σ/2, s+ς+3σ/2]`, which lies in the path interval since `σ ≤ 2(t-s)/3`. [...] By
Theorem 3.1 the mean square distance of the ratio to one is at most `C/(1 + log(2/σ))`, uniformly
in `k` and `ς`."

`delay_moment`: with `Ξ = e^{F}Γ_{0,ς} / e^{F}Γ_{σ,ς+σ}` (`delayDen`),
`E[(Ξ - 1)²] ≤ C/(1 + log(2/σ))`, with `C = C(ρ)` from Theorem 3.1 (`junction_partCoarse` with
`V' = 1`). The ratio is that of a removal for `W'` almost surely (`delay_ae_ratio`), (R1) is
`delay_indep` with `𝓗 = σ(noise of W' off J) ∨ σ(H_u - ⟨H_u⟩)`, (R2) is part of `delay_ae_ratio`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.StationaryProof

/-- The set `I ∖ J₀` of the removal. -/
theorem delay_diff_eq (u T s ς σ : ℝ) (hς : 0 ≤ ς) (hσ : 0 ≤ σ) :
    (Icc u T \ Icc s (s + ς)) \ Icc (s + ς) (s + ς + σ) = Icc u T \ Icc s (s + (σ + ς)) := by
  rw [sdiff_sdiff, Icc_union_Icc_eq_Icc (by linarith) (by linarith),
    show s + ς + σ = s + (σ + ς) by ring]

/-- The window of the paper's equation `(e.window.one)` with `V' = 1` for `d = R_*(θ_*) e^{-2π/v}`
(a copy of the argument of `close_bound`). -/
theorem delay_window {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v := by
  refine ⟨Real.exp_pos _, hv, hv1, ?_⟩
  have e : Real.log (1 / refCutoff v) = 2 * Real.pi / v := by
    rw [one_div, Real.log_inv, refCutoff, Real.log_exp, neg_neg]
  rw [e]
  have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
    field_simp
  linarith

/-- **Theorem 3.1 for the delayed noise.** See the module docstring. -/
public theorem delay_moment (η : Mollifier) : ∃ C : ℝ, 0 < C ∧
    ∀ (v L : ℝ), 0 < v → v ≤ 1 → 8 ≤ L →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace (ENNReal.ofReal L) → Ω → ℝ) (H : ℝ → Ω → Height),
      IsRegularWhiteNoise (ENNReal.ofReal L) ξ P →
      IsStationarySolution η (refCutoff v) v ξ P H →
    ∀ (s ς σ t : ℝ), 0 < ς → ς ≤ σ → σ ≤ 1 → 3 * σ / 2 ≤ t - s →
    ∀ g : Plane → ℝ≥0∞, Measurable g → 0 < ∫⁻ y, g y → ∫⁻ y, g y < ⊤ →
      ∫⁻ ω, ENNReal.ofReal (((delayDen η (refCutoff v) v ξ H s ς s t g ω /
          delayDen η (refCutoff v) v ξ H s (σ + ς) (s + σ) t g ω).toReal - 1) ^ 2) ∂P ≤
        ENNReal.ofReal (C / (1 + Real.log (2 / σ))) := by
  obtain ⟨C, hC, hco⟩ := junction_partCoarse η 1 le_rfl
  refine ⟨C, hC, ?_⟩
  intro v L hv hv1 hL Ω mΩ P _ ξ H hξ hH s ς σ t hς hςσ hσ1 hσt g hg hg0 hgt
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hd1 : refCutoff v < 1 := by
    rw [refCutoff, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos Real.two_pi_pos hv
  have hl8 : 8 ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hL
  have hlt : ENNReal.ofReal L < ⊤ := ENNReal.ofReal_lt_top
  have hl0 : 0 < ENNReal.ofReal L := lt_of_lt_of_le (by norm_num) hl8
  have hdl : ENNReal.ofReal (refCutoff v) ≤ ENNReal.ofReal L :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hW := delay_window hv hv1
  have hσ : 0 < σ := hς.trans_le hςσ
  have hst : s < t := by linarith
  have hus : s - σ / 2 < s := by linarith
  have hua : s - σ / 2 < s + ς - σ / 2 := by linarith
  obtain ⟨hξ', -⟩ := delayNoise_spec hξ hst.le hς.le
  -- the σ-field `𝓗`
  obtain ⟨φ₀, hφ₀, he⟩ := hH.past (s - σ / 2)
  have hcm : Measurable fun ω => center (ENNReal.ofReal L) (H (s - σ / 2) ω) :=
    (Foundations.StationaryProof.measurable_center hl0 hlt).comp (hH.measurable _)
  let 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨noiseSigma (delayNoise s t ς ξ) ((Icc (s + ς - σ / 2) (s + ς + 3 * σ / 2))ᶜ ×ˢ univ) ⊔
      MeasurableSpace.comap (fun ω => center (ENNReal.ofReal L) (H (s - σ / 2) ω)) inferInstance,
      sup_le (Foundations.Regional.noiseSigma_le hξ'.toIsWhiteNoise) hcm.comap_le⟩
  have h1 : Measurable[𝓗.1] (fun ω => center (ENNReal.ofReal L) (H (s - σ / 2) ω)) :=
    (comap_measurable _).mono le_sup_right le_rfl
  have h2 : Measurable[𝓗.1.prod inferInstance] (Function.uncurry fun (_ : Ω) (y : Plane) => g y) :=
    hg.comp (@measurable_snd Ω Plane 𝓗.1 _)
  have hν𝓗 : Measurable[𝓗.1] (statEnds (fun ω => center (ENNReal.ofReal L) (H (s - σ / 2) ω))
      (fun _ => g) (t + ς - (s - σ / 2))) :=
    stat_measurable_ends (m := 𝓗.1) h1 h2 _
  have hν : Measurable (statEnds (fun ω => center (ENNReal.ofReal L) (H (s - σ / 2) ω))
      (fun _ => g) (t + ς - (s - σ / 2))) := hν𝓗.mono 𝓗.2 le_rfl
  have hout : noiseSigma (delayNoise s t ς ξ)
      ((Icc (s + ς - σ / 2) (s + ς + 3 * σ / 2))ᶜ ×ˢ univ) ≤ 𝓗.1 := le_sup_left
  have hind : Indep 𝓗.1
      (noiseSigma (delayNoise s t ς ξ) (Icc (s + ς - σ / 2) (s + ς + 3 * σ / 2) ×ˢ univ)) P :=
    delay_indep hξ hst.le hς.le hus hua hφ₀ he
  -- the ratio and (R2)
  have key := delay_ae_ratio η hd hv.le hdl hlt hξ hH hς hσ (by linarith) hg ⟨hg0, hgt⟩ hν
  have hR2 := key.mono fun _ h => h.2
  have hmain := hco (refCutoff v) v hW (ENNReal.ofReal L) hl8 hdl Ω P (delayNoise s t ς ξ) hξ'
    (Icc (s - σ / 2) (t + ς) \ Icc s (s + ς)) (s - σ / 2) (t + ς) (by linarith)
    (measurableSet_Icc.diff measurableSet_Icc) ((Metric.isBounded_Icc _ _).subset sdiff_subset)
    (statKernel _ _ _ hν) inferInstance (s + ς - σ / 2) (s + ς + 3 * σ / 2) hua.le
    (by linarith) (by linarith) (by linarith) 𝓗 hν𝓗 hout hind hR2 univ MeasurableSet.univ
  have hmid : middleHalf (s + ς - σ / 2) (s + ς + 3 * σ / 2) = Icc (s + ς) (s + ς + σ) := by
    unfold middleHalf
    congr 1 <;> ring
  have hlog : 4 / (s + ς + 3 * σ / 2 - (s + ς - σ / 2)) = 2 / σ := by
    rw [show s + ς + 3 * σ / 2 - (s + ς - σ / 2) = 2 * σ by ring]
    field_simp
    norm_num
  rw [Measure.restrict_univ, measure_univ, mul_one, hmid, hlog,
    delay_diff_eq _ _ _ _ _ hς.le hσ.le] at hmain
  calc ∫⁻ ω, ENNReal.ofReal (((delayDen η (refCutoff v) v ξ H s ς s t g ω /
          delayDen η (refCutoff v) v ξ H s (σ + ς) (s + σ) t g ω).toReal - 1) ^ 2) ∂P
      = ∫⁻ ω, ENNReal.ofReal (((mass η (refCutoff v) v (delayNoise s t ς ξ)
          (Icc (s - σ / 2) (t + ς) \ Icc s (s + ς)) (s - σ / 2) (t + ς) (statKernel _ _ _ hν) ω /
        mass η (refCutoff v) v (delayNoise s t ς ξ)
          (Icc (s - σ / 2) (t + ς) \ Icc s (s + (σ + ς))) (s - σ / 2) (t + ς)
          (statKernel _ _ _ hν) ω).toReal - 1) ^ 2) ∂P :=
        lintegral_congr_ae (key.mono fun ω h => by simp only [h.1])
    _ ≤ _ := hmain

end KPZ.SHF.StationaryProof
