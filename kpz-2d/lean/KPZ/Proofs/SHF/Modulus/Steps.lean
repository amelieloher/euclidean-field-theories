module

public import KPZ.Proofs.SHF.Modulus.Moves
import KPZ.Proofs.SHF.Modulus.Pairing

/-!
# The time modulus of the pairings, uniformly in the window

From the end move and the start move (`Moves`): for `f ∈ C_c(ℝ² × ℝ²)`, `s < t` and `ε > 0`
there is `δ > 0` with `E min(1, |𝒵_{s,t}(f) - 𝒵_{s',t'}(f)|) ≤ ε` for `|s' - s|, |t' - t| < δ`,
uniformly in the window `𝔉(1)` and the noise (`pairing_modulus`). The path is
`(s, t) → (s, t') → (s', t')`, for the positive and the negative part of `f`.
-/

open MeasureTheory Set Filter
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.ModulusProof

/-- **End step** from `(s, t)` to `(s, t')`, for `|t' - t| < h₀` and `s + 2|t' - t| < t`. -/
public theorem endStep (η : Mollifier) {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s t t' : ℝ), |t' - t| < h₀ → s + 2 * |t' - t| < t →
      ∫⁻ ω, ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t) s t (fun z => ENNReal.ofReal (F z)) ω).toReal -
          (testedKernel η d v ξ (Icc s t') s t'
            (fun z => ENNReal.ofReal (F z)) ω).toReal|) ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨h₀, hh₀, hmove⟩ := endMove η hFc hFs hε
  refine ⟨h₀, hh₀, ?_⟩
  intro d v hw Ω _ P _ ξ hξ s t t' ht hst
  rcases lt_trichotomy t' t with hlt | heq | hgt
  · rw [abs_sub_comm, abs_of_pos (by linarith)] at ht hst
    have := hmove d v hw Ω P ξ hξ s t' (t - t') (by linarith) ht.le (by linarith)
    rw [show t' + (t - t') = t by ring] at this
    exact (lintegral_congr fun ω => by rw [abs_sub_comm]).trans_le this
  · subst heq
    simp
  · rw [abs_of_pos (by linarith)] at ht hst
    have := hmove d v hw Ω P ξ hξ s t (t' - t) (by linarith) ht.le (by linarith)
    rwa [show t + (t' - t) = t' by ring] at this

/-- **Start step** from `(s, t)` to `(s', t)`, for `|s' - s| < h₀` and `s + 2|s' - s| < t`. -/
public theorem startStep (η : Mollifier) {F : Plane × Plane → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s s' t : ℝ), |s' - s| < h₀ → s + 2 * |s' - s| < t →
      ∫⁻ ω, ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t) s t (fun z => ENNReal.ofReal (F z)) ω).toReal -
          (testedKernel η d v ξ (Icc s' t) s' t
            (fun z => ENNReal.ofReal (F z)) ω).toReal|) ∂P ≤ ENNReal.ofReal ε := by
  obtain ⟨h₀, hh₀, hmove⟩ := startMove η hFc hFs hε
  refine ⟨h₀, hh₀, ?_⟩
  intro d v hw Ω _ P _ ξ hξ s s' t hs hst
  rcases lt_trichotomy s' s with hlt | heq | hgt
  · rw [abs_sub_comm, abs_of_pos (by linarith)] at hs hst
    have := hmove d v hw Ω P ξ hξ s t (s - s') (by linarith) hs.le (by linarith)
    rwa [show s - (s - s') = s' by ring] at this
  · subst heq
    simp
  · rw [abs_of_pos (by linarith)] at hs hst
    have := hmove d v hw Ω P ξ hξ s' t (s' - s) (by linarith) hs.le (by linarith)
    rw [show s' - (s' - s) = s by ring] at this
    exact (lintegral_congr fun ω => by rw [abs_sub_comm]).trans_le this

/-- `min(1, a + b) ≤ min(1, a) + min(1, b)` for `a, b ≥ 0`. -/
theorem min_one_add_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  have h₁ : 0 ≤ min 1 a := le_min zero_le_one ha
  have h₂ : 0 ≤ min 1 b := le_min zero_le_one hb
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]
    linarith [min_le_left 1 (a + b)]
  · rcases le_total 1 b with h' | h'
    · rw [min_eq_left h']
      linarith [min_le_left 1 (a + b)]
    · rw [min_eq_right h, min_eq_right h']
      exact min_le_right _ _

/-- The truncated distance of two differences, split in four. -/
theorem ofReal_min_le_four (p₁ p₂ p₃ n₁ n₂ n₃ : ℝ) :
    ENNReal.ofReal (min 1 |(p₁ - n₁) - (p₃ - n₃)|) ≤
      ENNReal.ofReal (min 1 |p₁ - p₂|) + ENNReal.ofReal (min 1 |p₂ - p₃|) +
        ENNReal.ofReal (min 1 |n₁ - n₂|) + ENNReal.ofReal (min 1 |n₂ - n₃|) := by
  have hsplit : |(p₁ - n₁) - (p₃ - n₃)| ≤
      |p₁ - p₂| + |p₂ - p₃| + |n₁ - n₂| + |n₂ - n₃| := by
    calc |(p₁ - n₁) - (p₃ - n₃)| = |(p₁ - p₂) + (p₂ - p₃) - ((n₁ - n₂) + (n₂ - n₃))| := by
          ring_nf
      _ ≤ |(p₁ - p₂) + (p₂ - p₃)| + |(n₁ - n₂) + (n₂ - n₃)| := abs_sub _ _
      _ ≤ _ := by linarith [abs_add_le (p₁ - p₂) (p₂ - p₃), abs_add_le (n₁ - n₂) (n₂ - n₃)]
  have hm : min 1 |(p₁ - n₁) - (p₃ - n₃)| ≤
      min 1 |p₁ - p₂| + min 1 |p₂ - p₃| + min 1 |n₁ - n₂| + min 1 |n₂ - n₃| := by
    refine (min_le_min_left 1 hsplit).trans ?_
    refine (min_one_add_le_add (by positivity) (abs_nonneg _)).trans ?_
    refine add_le_add ?_ le_rfl
    refine (min_one_add_le_add (by positivity) (abs_nonneg _)).trans ?_
    refine add_le_add ?_ le_rfl
    exact min_one_add_le_add (abs_nonneg _) (abs_nonneg _)
  refine (ENNReal.ofReal_le_ofReal hm).trans ?_
  have h0 (x : ℝ) : 0 ≤ min 1 |x| := le_min zero_le_one (abs_nonneg x)
  rw [ENNReal.ofReal_add (by linarith [h0 (p₁ - p₂), h0 (p₂ - p₃), h0 (n₁ - n₂)]) (h0 _),
    ENNReal.ofReal_add (by linarith [h0 (p₁ - p₂), h0 (p₂ - p₃)]) (h0 _),
    ENNReal.ofReal_add (h0 _) (h0 _)]

/-- The truncated distance of two measurable `[0, ∞]`-valued functions is measurable. -/
theorem measurable_minDist {Ω : Type} [MeasurableSpace Ω] {a b : Ω → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun ω => ENNReal.ofReal (min 1 |(a ω).toReal - (b ω).toReal|) :=
  ENNReal.measurable_ofReal.comp (measurable_const.min
    (continuous_abs.measurable.comp (ha.ennreal_toReal.sub hb.ennreal_toReal)))

/-- Four means, each at most `c`. -/
theorem lintegral_four_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D₁ D₂ D₃ D₄ : Ω → ℝ≥0∞} (h₁ : Measurable D₁) (h₂ : Measurable D₂) (h₃ : Measurable D₃)
    {c : ℝ≥0∞} (b₁ : ∫⁻ ω, D₁ ω ∂P ≤ c) (b₂ : ∫⁻ ω, D₂ ω ∂P ≤ c) (b₃ : ∫⁻ ω, D₃ ω ∂P ≤ c)
    (b₄ : ∫⁻ ω, D₄ ω ∂P ≤ c) :
    ∫⁻ ω, (D₁ ω + D₂ ω + D₃ ω + D₄ ω) ∂P ≤ c + c + c + c := by
  have h₁₂ : Measurable fun ω => D₁ ω + D₂ ω := h₁.add h₂
  have h₁₂₃ : Measurable fun ω => D₁ ω + D₂ ω + D₃ ω := h₁₂.add h₃
  rw [lintegral_add_left h₁₂₃, lintegral_add_left h₁₂, lintegral_add_left h₁]
  gcongr

/-- **The time modulus of the pairings**: for `f ∈ C_c`, `s < t` and `ε > 0` there is `δ > 0`
with `E min(1, |𝒵_{s,t}(f) - 𝒵_{s',t'}(f)|) ≤ ε` for `|s' - s|, |t' - t| < δ`, uniformly in the
window `𝔉(1)` and the noise. -/
public theorem pairing_modulus (η : Mollifier) (f : C_c(Plane × Plane, ℝ)) {s t : ℝ}
    (hst : s < t) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (d v : ℝ), Window 1 d v →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s' t' : ℝ), |s' - s| < δ → |t' - t| < δ →
      ∫⁻ ω, ENNReal.ofReal (min 1 |pairing (kernelFlow η d v ξ) s t f ω -
        pairing (kernelFlow η d v ξ) s' t' f ω|) ∂P ≤ ENNReal.ofReal ε := by
  have hfc := f.continuous
  have hfs := f.hasCompactSupport
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨a, ha, hA⟩ := endStep η hfc hfs hε4
  obtain ⟨b, hb, hB⟩ := endStep η (F := fun z => -f z) hfc.neg hfs.neg hε4
  obtain ⟨c, hc, hC⟩ := startStep η hfc hfs hε4
  obtain ⟨e, he, hE⟩ := startStep η (F := fun z => -f z) hfc.neg hfs.neg hε4
  refine ⟨min (min a b) (min (min c e) ((t - s) / 4)), by positivity, ?_⟩
  intro d v hw Ω _ P _ ξ hξ s' t' hs ht
  simp only [lt_min_iff] at hs ht
  obtain ⟨⟨hsa, hsb⟩, ⟨hsc, hse⟩, hs4⟩ := hs
  obtain ⟨⟨hta, htb⟩, ⟨htc, hte⟩, ht4⟩ := ht
  have hd := hw.d_pos
  have hv := hw.v_pos.le
  have hwn := hξ.toIsWhiteNoise
  have hs' := abs_lt.1 hs4
  have ht' := abs_lt.1 ht4
  have h₂ : s < t' := by linarith
  have h₃ : s' < t' := by linarith
  have hend : s + 2 * |t' - t| < t := by linarith
  have hstart : s + 2 * |s' - s| < t' := by linarith
  have hm (F : Plane × Plane → ℝ) (hF : Measurable F) (S T S' T' : ℝ) (h : S < T)
      (h' : S' < T') : Measurable fun ω => ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc S T) S T (fun z => ENNReal.ofReal (F z)) ω).toReal -
          (testedKernel η d v ξ (Icc S' T') S' T' (fun z => ENNReal.ofReal (F z)) ω).toReal|) :=
    measurable_minDist
      (measurable_testedKernel hd hv le_top hwn measurableSet_Icc h
        (ENNReal.measurable_ofReal.comp hF))
      (measurable_testedKernel hd hv le_top hwn measurableSet_Icc h'
        (ENNReal.measurable_ofReal.comp hF))
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (min 1 |pairing (kernelFlow η d v ξ) s t f ω -
      pairing (kernelFlow η d v ξ) s' t' f ω|) ≤
      ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t) s t (fun z => ENNReal.ofReal (f z)) ω).toReal -
          (testedKernel η d v ξ (Icc s t') s t' (fun z => ENNReal.ofReal (f z)) ω).toReal|) +
      ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t') s t' (fun z => ENNReal.ofReal (f z)) ω).toReal -
          (testedKernel η d v ξ (Icc s' t') s' t' (fun z => ENNReal.ofReal (f z)) ω).toReal|) +
      ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t) s t (fun z => ENNReal.ofReal (-f z)) ω).toReal -
          (testedKernel η d v ξ (Icc s t') s t' (fun z => ENNReal.ofReal (-f z)) ω).toReal|) +
      ENNReal.ofReal (min 1
        |(testedKernel η d v ξ (Icc s t') s t' (fun z => ENNReal.ofReal (-f z)) ω).toReal -
          (testedKernel η d v ξ (Icc s' t') s' t'
            (fun z => ENNReal.ofReal (-f z)) ω).toReal|) := by
    filter_upwards [ae_pairing_eq (η := η) hd hv hwn f hst,
      ae_pairing_eq (η := η) hd hv hwn f h₃] with ω e₁ e₃
    rw [e₁, e₃]
    exact ofReal_min_le_four _ _ _ _ _ _
  refine (lintegral_mono_ae hpt).trans ((lintegral_four_le
    (hm _ hfc.measurable _ _ _ _ hst h₂) (hm _ hfc.measurable _ _ _ _ h₂ h₃)
    (hm _ hfc.measurable.neg _ _ _ _ hst h₂)
    (hA d v hw Ω P ξ hξ s t t' hta hend) (hC d v hw Ω P ξ hξ s s' t' hsc hstart)
    (hB d v hw Ω P ξ hξ s t t' htb hend) (hE d v hw Ω P ξ hξ s s' t' hse hstart)).trans ?_)
  rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by positivity) hε4.le,
    ← ENNReal.ofReal_add (by positivity) hε4.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end KPZ.SHF.ModulusProof
