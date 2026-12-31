module

public import KPZ.Proofs.SHF.Modulus.Removal
public import KPZ.Proofs.SHF.Modulus.Smoothing
import KPZ.Proofs.SHF.Modulus.Split
import KPZ.Proofs.SHF.Modulus.Combine

/-!
# The end move and the start move of the time modulus

For `F` continuous with compact support and `G = F⁺` (as a function into `[0, ∞]`), the tested
kernels `𝒵_{s,t}(G) = ∫∫ G K^{[s,t]}_{s,t}` move little in probability when one end time moves,
uniformly in the window `𝔉(1)`, the noise and the base times:

* `endMove`: `E min(1, |𝒵_{s,t}(G) - 𝒵_{s,t+h}(G)|) ≤ ε` for `0 < h ≤ h₀`, `s + h ≤ t`;
* `startMove`: `E min(1, |𝒵_{s,t}(G) - 𝒵_{s-h,t}(G)|) ≤ ε` for `0 < h ≤ h₀`, `s + h ≤ t`.

Proof of the end move: with `T = t + 2h`, a free end segment (Chapman–Kolmogorov, `Split`) gives
`𝒵_{s,t}(P_{2h} G) = ∫∫ G K^{[s,t]}_{s,T}` and `𝒵_{s,t+h}(P_h G) = ∫∫ G K^{[s,t+h]}_{s,T}` a.s.;
the smoothing errors have small means (`Smoothing`); the two kernels on `[s, T]` differ by the
removal of `J₀ = [t, t + h]`, the middle half of `[t - h/2, t + 3h/2] ⊆ [s, T]`, which is small in
probability by Corollary 3.3(i) (`removal_prob`). The bookkeeping is `lintegral_min_le`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.ModulusProof

section Kernels

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- Additivity of a tested kernel in the test. -/
theorem testedKernel_add (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {S T : ℝ} (hST : S < T) {G₁ G₂ : Plane × Plane → ℝ≥0∞}
    (hG₁ : Measurable G₁) (ω : Ω) :
    testedKernel η d v ξ I S T (fun z => G₁ z + G₂ z) ω =
      testedKernel η d v ξ I S T G₁ ω + testedKernel η d v ξ I S T G₂ ω := by
  have hK := measurable_slice_three (F := transitionKernel η d v ξ I S T)
    (measurable_transitionKernel (η := η) (P := P) hd hv le_top hξ hI hST) ω
  unfold testedKernel
  simp_rw [add_mul]
  exact lintegral_add_left (hG₁.mul hK) _

/-- Smoothing the test at the end changes the tested kernel by at most the tested error. -/
theorem tested_smoothEnd (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {S T : ℝ} (hST : S < T) {r : ℝ} (hr : 0 < r)
    {F : Plane × Plane → ℝ} (hF : Measurable F) (ω : Ω) :
    testedKernel η d v ξ I S T (fun z => ENNReal.ofReal (F z)) ω ≤
        testedKernel η d v ξ I S T (smoothEnd r fun z => ENNReal.ofReal (F z)) ω +
          testedKernel η d v ξ I S T (endError r F) ω ∧
      testedKernel η d v ξ I S T (smoothEnd r fun z => ENNReal.ofReal (F z)) ω ≤
        testedKernel η d v ξ I S T (fun z => ENNReal.ofReal (F z)) ω +
          testedKernel η d v ξ I S T (endError r F) ω := by
  have hG : Measurable fun z => ENNReal.ofReal (F z) := ENNReal.measurable_ofReal.comp hF
  refine ⟨?_, ?_⟩
  · rw [← testedKernel_add hd hv hξ hI hST (measurable_smoothEnd r hG) ω]
    unfold testedKernel
    exact lintegral_mono fun z => mul_le_mul_left (le_smoothEnd_add hr hF z) _
  · rw [← testedKernel_add hd hv hξ hI hST hG ω]
    unfold testedKernel
    exact lintegral_mono fun z => mul_le_mul_left (smoothEnd_le_add hr z) _

/-- Smoothing the test at the start changes the tested kernel by at most the tested error. -/
theorem tested_smoothStart (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {S T : ℝ} (hST : S < T) {r : ℝ} (hr : 0 < r)
    {F : Plane × Plane → ℝ} (hF : Measurable F) (ω : Ω) :
    testedKernel η d v ξ I S T (fun z => ENNReal.ofReal (F z)) ω ≤
        testedKernel η d v ξ I S T (smoothStart r fun z => ENNReal.ofReal (F z)) ω +
          testedKernel η d v ξ I S T (startError r F) ω ∧
      testedKernel η d v ξ I S T (smoothStart r fun z => ENNReal.ofReal (F z)) ω ≤
        testedKernel η d v ξ I S T (fun z => ENNReal.ofReal (F z)) ω +
          testedKernel η d v ξ I S T (startError r F) ω := by
  have hG : Measurable fun z => ENNReal.ofReal (F z) := ENNReal.measurable_ofReal.comp hF
  refine ⟨?_, ?_⟩
  · rw [← testedKernel_add hd hv hξ hI hST (measurable_smoothStart r hG) ω]
    unfold testedKernel
    exact lintegral_mono fun z => mul_le_mul_left (le_smoothStart_add hr hF z) _
  · rw [← testedKernel_add hd hv hξ hI hST hG ω]
    unfold testedKernel
    exact lintegral_mono fun z => mul_le_mul_left (smoothStart_le_add hr z) _

/-- A tested kernel with a finite mean is almost surely finite. -/
public theorem ae_tested_ne_top (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {S T : ℝ} (hST : S < T) {G : Plane × Plane → ℝ≥0∞}
    (hG : Measurable G) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ∫⁻ z, G z * ENNReal.ofReal (heatKernel (T - S) (z.2 - z.1)) ≤ B) :
    ∀ᵐ ω ∂P, testedKernel η d v ξ I S T G ω ≠ ⊤ := by
  have hm := lintegral_testedKernel (η := η) (P := P) hd hv le_top hξ hI hST hG
  filter_upwards [ae_lt_top (measurable_testedKernel hd hv le_top hξ hI hST hG)
    (by rw [hm]; exact ne_top_of_le_ne_top hB h)] with ω hω using hω.ne

end Kernels

/-- The arithmetic of a move: the choice of the truncation `M` and of the largest step. -/
theorem exists_scales {A : ℝ≥0∞} (hA : A ≠ ⊤) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∃ h₁ : ℝ, 0 < h₁ ∧ ∀ h, 0 < h → h ≤ h₁ → ∀ β, β ≤ A →
      β / ENNReal.ofReal M +
        ENNReal.ofReal (C * M ^ 2 / ((ε / 8) ^ 2 * (1 + Real.log (2 / h)))) ≤
          ENNReal.ofReal (ε / 4) := by
  set a := A.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  set M := 8 * (a + 1) / ε with hMdef
  have hM : 0 < M := by positivity
  set L := 8 * C * M ^ 2 / (ε * (ε / 8) ^ 2) with hLdef
  have hL : 0 < L := by positivity
  refine ⟨M, hM, 2 * Real.exp (-L), by positivity, fun h hh hh₁ β hβ => ?_⟩
  have hlog : L ≤ Real.log (2 / h) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hh]
    calc Real.exp L * h ≤ Real.exp L * (2 * Real.exp (-L)) := by gcongr
      _ = 2 := by rw [Real.exp_neg]; field_simp
  have h1 : β / ENNReal.ofReal M ≤ ENNReal.ofReal (ε / 8) := by
    have hMa : ε / 8 * M = a + 1 := by
      rw [hMdef]
      field_simp
    calc β / ENNReal.ofReal M ≤ A / ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (a / M) := by
          rw [ENNReal.ofReal_div_of_pos hM, ENNReal.ofReal_toReal hA]
      _ ≤ ENNReal.ofReal (ε / 8) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [div_le_iff₀ hM, hMa]
          linarith
  have h2 : C * M ^ 2 / ((ε / 8) ^ 2 * (1 + Real.log (2 / h))) ≤ ε / 8 := by
    rw [div_le_iff₀ (by nlinarith [sq_nonneg (ε / 8)])]
    have hCM : C * M ^ 2 = ε / 8 * ((ε / 8) ^ 2 * L) := by
      rw [hLdef]
      field_simp
    rw [hCM]
    gcongr
    linarith
  calc _ ≤ ENNReal.ofReal (ε / 8) + ENNReal.ofReal (ε / 8) :=
        add_le_add h1 (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (ε / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- The final sum of a move. -/
theorem sum_le {e₁ e₂ p : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε) (h₁ : e₁ ≤ ENNReal.ofReal (ε / 4))
    (h₂ : e₂ ≤ ENNReal.ofReal (ε / 4)) (hp : p ≤ ENNReal.ofReal (ε / 4)) :
    e₁ + e₂ + ENNReal.ofReal (ε / 8) + p ≤ ENNReal.ofReal ε := by
  calc e₁ + e₂ + ENNReal.ofReal (ε / 8) + p
      ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 8) +
          ENNReal.ofReal (ε / 4) := by gcongr
    _ = ENNReal.ofReal (ε / 4 + ε / 4 + ε / 8 + ε / 4) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

/-- `[s, t + h] ∖ [t, t + h] = [s, t)`. -/
theorem Icc_diff_end {s t h : ℝ} (hh : 0 ≤ h) : Icc s (t + h) \ Icc t (t + h) = Ico s t := by
  ext x
  simp only [Set.mem_sdiff, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, not_le.1 fun h4 => h3 ⟨h4, h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by linarith⟩, fun h3 => by linarith [h3.1]⟩

/-- `[s - h, t] ∖ [s - h, s] = (s, t]`. -/
theorem Icc_diff_start {s t h : ℝ} (hh : 0 ≤ h) : Icc (s - h) t \ Icc (s - h) s = Ioc s t := by
  ext x
  simp only [Set.mem_sdiff, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨not_le.1 fun h4 => h3 ⟨h1, h4⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, fun h3 => by linarith [h3.2]⟩

/-- **The end move.** For `F` continuous with compact support and `ε > 0` there is `h₀ > 0` with
`E min(1, |𝒵_{s,t}(F⁺) - 𝒵_{s,t+h}(F⁺)|) ≤ ε` for all `0 < h ≤ h₀` and `s + h ≤ t`, uniformly in
the window `𝔉(1)` and the noise. -/
public theorem endMove (η : Mollifier) {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s t h : ℝ), 0 < h → h ≤ h₀ → s + h ≤ t →
      ∫⁻ ω, ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t) s t (fun z => ENNReal.ofReal (F z)) ω).toReal -
          (testedKernel η d v ξ (Icc s (t + h)) s (t + h)
            (fun z => ENNReal.ofReal (F z)) ω).toReal|) ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hrem⟩ := removal_prob η
  obtain ⟨A, hAt, hA⟩ := exists_lintegral_heat_le hFc hFs
  obtain ⟨r₀, hr₀, hE⟩ := endError_small hFc hFs (ε := ε / 4) (by positivity)
  obtain ⟨M, hM, h₁, hh₁, harith⟩ := exists_scales hAt hC hε
  refine ⟨min (min (r₀ / 2) h₁) 2, by positivity, ?_⟩
  intro d v hw Ω _ P _ ξ hξ s t h hh hh₀ hst
  obtain ⟨⟨hhr, hhh₁⟩, hh2⟩ := And.imp_left le_min_iff.1 (le_min_iff.1 hh₀)
  have hF := hFc.measurable
  set G : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (F z) with hGdef
  have hG : Measurable G := ENNReal.measurable_ofReal.comp hF
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hwn := hξ.toIsWhiteNoise
  have hs₁ : s < t := by linarith
  have hs₂ : s < t + h := by linarith
  have hs₃ : s < t + 2 * h := by linarith
  have hI₂ : MeasurableSet (Icc s (t + h) \ Icc t (t + h)) :=
    measurableSet_Icc.diff measurableSet_Icc
  -- the free end segments
  have hck₁ := ae_testedKernel_end (η := η) hd hv le_top hwn hs₁
    (show t < t + 2 * h by linarith) hG
  have hck₂ := ae_testedKernel_end (η := η) hd hv le_top hwn hs₂
    (show t + h < t + 2 * h by linarith) hG
  rw [show t + 2 * h - t = 2 * h by ring] at hck₁
  rw [show t + 2 * h - (t + h) = h by ring] at hck₂
  have hcg : ∀ ω, testedKernel η d v ξ (Icc s (t + h) \ Icc t (t + h)) s (t + 2 * h) G ω =
      testedKernel η d v ξ (Icc s t) s (t + 2 * h) G ω := by
    intro ω
    refine testedKernel_congr hd hv (by simp) hI₂ measurableSet_Icc ?_ G ω
    rw [Icc_diff_end hh.le]
    exact Ico_ae_eq_Icc.inter (EventuallyEq.refl _ _)
  -- finiteness
  have hfin (I : Set ℝ) (hI : MeasurableSet I) (S T : ℝ) (hST : S < T) :
      ∀ᵐ ω ∂P, testedKernel η d v ξ I S T G ω ≠ ⊤ :=
    ae_tested_ne_top hd hv hwn hI hST hG hAt (hA _ (by linarith))
  have hEe (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) (S T : ℝ) (hST : S < T) :
      ∫⁻ ω, testedKernel η d v ξ (Icc S T) S T (endError r F) ω ∂P ≤
        ENNReal.ofReal (ε / 4) := by
    rw [lintegral_testedKernel hd hv le_top hwn measurableSet_Icc hST
      (measurable_endError r hF)]
    exact hE r hr hr' (T - S) (by linarith)
  have hfinE (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) (S T : ℝ) (hST : S < T) :
      ∀ᵐ ω ∂P, testedKernel η d v ξ (Icc S T) S T (endError r F) ω ≠ ⊤ :=
    ae_tested_ne_top hd hv hwn measurableSet_Icc hST (measurable_endError r hF)
      ENNReal.ofReal_ne_top (by
        rw [← lintegral_testedKernel (P := P) hd hv le_top hwn measurableSet_Icc hST
          (measurable_endError r hF)]
        exact hEe r hr hr' S T hST)
  have hmain := lintegral_min_le (P := P)
    (q₁ := testedKernel η d v ξ (Icc s t) s t G)
    (q₂ := testedKernel η d v ξ (Icc s (t + h)) s (t + h) G)
    (s₁ := testedKernel η d v ξ (Icc s (t + h) \ Icc t (t + h)) s (t + 2 * h) G)
    (s₂ := testedKernel η d v ξ (Icc s (t + h)) s (t + 2 * h) G)
    (e₁ := testedKernel η d v ξ (Icc s t) s t (endError (2 * h) F))
    (e₂ := testedKernel η d v ξ (Icc s (t + h)) s (t + h) (endError h F))
    (measurable_testedKernel hd hv le_top hwn hI₂ hs₃ hG)
    (measurable_testedKernel hd hv le_top hwn measurableSet_Icc hs₃ hG)
    (measurable_testedKernel hd hv le_top hwn measurableSet_Icc hs₁
      (measurable_endError _ hF))
    (measurable_testedKernel hd hv le_top hwn measurableSet_Icc hs₂
      (measurable_endError _ hF)) ?_ (ε / 8)
  · refine hmain.trans (sum_le hε (hEe _ (by positivity) (by linarith) s t hs₁)
      (hEe _ hh (by linarith) s (t + h) hs₂) ?_)
    have hβ := hA (t + 2 * h - s) (by linarith)
    have hp := hrem d v hw Ω P ξ hξ h t s (t + 2 * h) hh hh2 (by linarith) (by linarith)
      (Icc s (t + h)) measurableSet_Icc (Metric.isBounded_Icc _ _) G hG
      (fun _ => ENNReal.ofReal_ne_top) (ne_top_of_le_ne_top hAt hβ) (ε / 8) M
      (by positivity) hM
    refine le_trans (measure_mono fun ω hω => ?_) (hp.trans (harith h hh hhh₁ _ hβ))
    change ε / 8 < _ at hω ⊢
    rwa [abs_sub_comm]
  · filter_upwards [hck₁, hck₂, hfin _ measurableSet_Icc s t hs₁,
      hfin _ measurableSet_Icc s (t + h) hs₂, hfin _ hI₂ s (t + 2 * h) hs₃,
      hfin _ measurableSet_Icc s (t + 2 * h) hs₃,
      hfinE (2 * h) (by positivity) (by linarith) s t hs₁,
      hfinE h hh (by linarith) s (t + h) hs₂] with ω c₁ c₂ f₁ f₂ f₃ f₄ f₅ f₆
    have m₁ := tested_smoothEnd (η := η) hd hv hwn measurableSet_Icc hs₁
      (show 0 < 2 * h by positivity) hF ω (I := Icc s t)
    have m₂ := tested_smoothEnd (η := η) hd hv hwn measurableSet_Icc hs₂ hh hF ω
      (I := Icc s (t + h))
    rw [hcg ω, c₁] at f₃ ⊢
    rw [c₂] at f₄ ⊢
    exact ⟨m₁.1, m₁.2, m₂.1, m₂.2, f₁, f₂, f₃, f₄, f₅, f₆⟩

/-- **The start move.** For `F` continuous with compact support and `ε > 0` there is `h₀ > 0`
with `E min(1, |𝒵_{s,t}(F⁺) - 𝒵_{s-h,t}(F⁺)|) ≤ ε` for all `0 < h ≤ h₀` and `s + h ≤ t`,
uniformly in the window `𝔉(1)` and the noise. -/
public theorem startMove (η : Mollifier) {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s t h : ℝ), 0 < h → h ≤ h₀ → s + h ≤ t →
      ∫⁻ ω, ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t) s t (fun z => ENNReal.ofReal (F z)) ω).toReal -
          (testedKernel η d v ξ (Icc (s - h) t) (s - h) t
            (fun z => ENNReal.ofReal (F z)) ω).toReal|) ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hrem⟩ := removal_prob η
  obtain ⟨A, hAt, hA⟩ := exists_lintegral_heat_le hFc hFs
  obtain ⟨r₀, hr₀, hE⟩ := startError_small hFc hFs (ε := ε / 4) (by positivity)
  obtain ⟨M, hM, h₁, hh₁, harith⟩ := exists_scales hAt hC hε
  refine ⟨min (min (r₀ / 2) h₁) 2, by positivity, ?_⟩
  intro d v hw Ω _ P _ ξ hξ s t h hh hh₀ hst
  obtain ⟨⟨hhr, hhh₁⟩, hh2⟩ := And.imp_left le_min_iff.1 (le_min_iff.1 hh₀)
  have hF := hFc.measurable
  set G : Plane × Plane → ℝ≥0∞ := fun z => ENNReal.ofReal (F z) with hGdef
  have hG : Measurable G := ENNReal.measurable_ofReal.comp hF
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hwn := hξ.toIsWhiteNoise
  have hs₁ : s < t := by linarith
  have hs₂ : s - h < t := by linarith
  have hs₃ : s - 2 * h < t := by linarith
  have hI₂ : MeasurableSet (Icc (s - h) t \ Icc (s - h) (s - h + h)) :=
    measurableSet_Icc.diff measurableSet_Icc
  -- the free start segments
  have hck₁ := ae_testedKernel_start (η := η) hd hv le_top hwn
    (show s - 2 * h < s by linarith) hs₁ hG
  have hck₂ := ae_testedKernel_start (η := η) hd hv le_top hwn
    (show s - 2 * h < s - h by linarith) hs₂ hG
  rw [show s - (s - 2 * h) = 2 * h by ring] at hck₁
  rw [show s - h - (s - 2 * h) = h by ring] at hck₂
  have hcg : ∀ ω,
      testedKernel η d v ξ (Icc (s - h) t \ Icc (s - h) (s - h + h)) (s - 2 * h) t G ω =
        testedKernel η d v ξ (Icc s t) (s - 2 * h) t G ω := by
    intro ω
    refine testedKernel_congr hd hv (by simp) hI₂ measurableSet_Icc ?_ G ω
    rw [sub_add_cancel, Icc_diff_start hh.le]
    exact Ioc_ae_eq_Icc.inter (EventuallyEq.refl _ _)
  -- finiteness
  have hfin (I : Set ℝ) (hI : MeasurableSet I) (S T : ℝ) (hST : S < T) :
      ∀ᵐ ω ∂P, testedKernel η d v ξ I S T G ω ≠ ⊤ :=
    ae_tested_ne_top hd hv hwn hI hST hG hAt (hA _ (by linarith))
  have hEe (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) (S T : ℝ) (hST : S < T) :
      ∫⁻ ω, testedKernel η d v ξ (Icc S T) S T (startError r F) ω ∂P ≤
        ENNReal.ofReal (ε / 4) := by
    rw [lintegral_testedKernel hd hv le_top hwn measurableSet_Icc hST
      (measurable_startError r hF)]
    exact hE r hr hr' (T - S) (by linarith)
  have hfinE (r : ℝ) (hr : 0 < r) (hr' : r ≤ r₀) (S T : ℝ) (hST : S < T) :
      ∀ᵐ ω ∂P, testedKernel η d v ξ (Icc S T) S T (startError r F) ω ≠ ⊤ :=
    ae_tested_ne_top hd hv hwn measurableSet_Icc hST (measurable_startError r hF)
      ENNReal.ofReal_ne_top (by
        rw [← lintegral_testedKernel (P := P) hd hv le_top hwn measurableSet_Icc hST
          (measurable_startError r hF)]
        exact hEe r hr hr' S T hST)
  have hmain := lintegral_min_le (P := P)
    (q₁ := testedKernel η d v ξ (Icc s t) s t G)
    (q₂ := testedKernel η d v ξ (Icc (s - h) t) (s - h) t G)
    (s₁ := testedKernel η d v ξ (Icc (s - h) t \ Icc (s - h) (s - h + h)) (s - 2 * h) t G)
    (s₂ := testedKernel η d v ξ (Icc (s - h) t) (s - 2 * h) t G)
    (e₁ := testedKernel η d v ξ (Icc s t) s t (startError (2 * h) F))
    (e₂ := testedKernel η d v ξ (Icc (s - h) t) (s - h) t (startError h F))
    (measurable_testedKernel hd hv le_top hwn hI₂ hs₃ hG)
    (measurable_testedKernel hd hv le_top hwn measurableSet_Icc hs₃ hG)
    (measurable_testedKernel hd hv le_top hwn measurableSet_Icc hs₁
      (measurable_startError _ hF))
    (measurable_testedKernel hd hv le_top hwn measurableSet_Icc hs₂
      (measurable_startError _ hF)) ?_ (ε / 8)
  · refine hmain.trans (sum_le hε (hEe _ (by positivity) (by linarith) s t hs₁)
      (hEe _ hh (by linarith) (s - h) t hs₂) ?_)
    have hβ := hA (t - (s - 2 * h)) (by linarith)
    have hp := hrem d v hw Ω P ξ hξ h (s - h) (s - 2 * h) t hh hh2 (by linarith)
      (by linarith) (Icc (s - h) t) measurableSet_Icc (Metric.isBounded_Icc _ _) G hG
      (fun _ => ENNReal.ofReal_ne_top) (ne_top_of_le_ne_top hAt hβ) (ε / 8) M
      (by positivity) hM
    refine le_trans (measure_mono fun ω hω => ?_) (hp.trans (harith h hh hhh₁ _ hβ))
    change ε / 8 < _ at hω ⊢
    rwa [abs_sub_comm]
  · filter_upwards [hck₁, hck₂, hfin _ measurableSet_Icc s t hs₁,
      hfin _ measurableSet_Icc (s - h) t hs₂, hfin _ hI₂ (s - 2 * h) t hs₃,
      hfin _ measurableSet_Icc (s - 2 * h) t hs₃,
      hfinE (2 * h) (by positivity) (by linarith) s t hs₁,
      hfinE h hh (by linarith) (s - h) t hs₂] with ω c₁ c₂ f₁ f₂ f₃ f₄ f₅ f₆
    have m₁ := tested_smoothStart (η := η) hd hv hwn measurableSet_Icc hs₁
      (show 0 < 2 * h by positivity) hF ω (I := Icc s t)
    have m₂ := tested_smoothStart (η := η) hd hv hwn measurableSet_Icc hs₂ hh hF ω
      (I := Icc (s - h) t)
    rw [hcg ω, c₁] at f₃ ⊢
    rw [c₂] at f₄ ⊢
    exact ⟨m₁.1, m₁.2, m₂.1, m₂.2, f₁, f₂, f₃, f₄, f₅, f₆⟩

end KPZ.SHF.ModulusProof
