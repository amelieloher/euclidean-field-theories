module

public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Junction
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Common.NoiseRegions
import KPZ.Proofs.Foundations.Locality.Series

/-!
# One removal changes the gain by at most a constant (Lemma 6.1, first part)

Source: `paper-shf/sections/06-fluctuations.tex:13-21` (Lemma 6.1 `l.rem`, (e.rem), and the first
paragraph of its proof).

For a deterministic law of ends `μ`, a measurable bounded set of times `I` and an interval
`J = [a, b] ⊆ [s, t]` of length at most `4`, the ratio `Ξ = M^I / M^{I ∖ J₀}` has `E[Ξ] = 1` and
`E[Ξ^{-q}] ≤ C(q)` by the junction estimate (`KPZ.SHF.junction`, parts mean and inverse, with
`F_J` the noise outside `J`). With `|log z|^p ≤ p^p (z + z⁻¹)` this gives (e.rem).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.RemovalChain

/-- The constant `C(q)` of the inverse moments `E[Ξ^{-q}] ≤ C(q)` of the junction estimate
(`1` outside `1 ≤ V'`, `0 < q`). -/
noncomputable def invConst (η : Mollifier) (V' q : ℝ) : ℝ :=
  if h : 1 ≤ V' ∧ 0 < q then Classical.choose (junction_partInverse η V' h.1 q h.2) else 1

theorem invConst_pos (η : Mollifier) (V' q : ℝ) : 0 < invConst η V' q := by
  unfold invConst
  split_ifs with h
  · exact (Classical.choose_spec (junction_partInverse η V' h.1 q h.2)).1
  · exact one_pos

/-- The constant of one removal in `L^p`: `max(p, 1) (1 + C(1))`. -/
noncomputable def oneConst (η : Mollifier) (V' p : ℝ) : ℝ :=
  max p 1 * (1 + invConst η V' 1)

theorem oneConst_pos (η : Mollifier) (V' p : ℝ) : 0 < oneConst η V' p :=
  mul_pos (lt_max_of_lt_right one_pos) (by linarith [invConst_pos η V' 1])

/-- `|log z|^p ≤ p^p (z + z⁻¹)` for `z > 0` and `p ≥ 1`. -/
theorem abs_log_rpow_le {z p : ℝ} (hz : 0 < z) (hp : 1 ≤ p) :
    |Real.log z| ^ p ≤ p ^ p * (z + z⁻¹) := by
  have hp0 : 0 < p := by linarith
  have key : ∀ y : ℝ, 1 ≤ y → |Real.log y| ^ p ≤ p ^ p * y := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith
    have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
    have h1 : Real.log y ≤ y ^ (1 / p) / (1 / p) := Real.log_le_rpow_div hy0 (by positivity)
    rw [abs_of_nonneg hlog]
    calc Real.log y ^ p ≤ (y ^ (1 / p) / (1 / p)) ^ p := Real.rpow_le_rpow hlog h1 hp0.le
      _ = p ^ p * y := by
        have : y ^ (1 / p) / (1 / p) = p * y ^ (1 / p) := by field_simp
        rw [this, Real.mul_rpow hp0.le (by positivity), ← Real.rpow_mul hy0,
          one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hpp : 0 ≤ p ^ p := by positivity
  rcases le_or_gt 1 z with h | h
  · calc |Real.log z| ^ p ≤ p ^ p * z := key z h
      _ ≤ p ^ p * (z + z⁻¹) := by
        have : 0 ≤ z⁻¹ := by positivity
        nlinarith
  · have hzi : 1 ≤ z⁻¹ := by rw [le_inv_comm₀ one_pos hz, inv_one]; exact h.le
    calc |Real.log z| ^ p = |Real.log z⁻¹| ^ p := by rw [Real.log_inv, abs_neg]
      _ ≤ p ^ p * z⁻¹ := key _ hzi
      _ ≤ p ^ p * (z + z⁻¹) := by nlinarith

variable {η : Mollifier} {V' d v : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {μ : Measure (Plane × Plane)}
  [IsProbabilityMeasure μ]

theorem mass_pos (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) (ω : Ω) :
    0 < mass η d v ξ I s t (Kernel.const Ω μ) ω :=
  (Foundations.massMeanOne η d v ⊤ hW.d_pos hW.v_pos.le le_top Ω P ξ hξ.toIsWhiteNoise I hI s t
    hst μ inferInstance).1 ω

theorem lintegral_mass (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) :
    ∫⁻ ω, mass η d v ξ I s t (Kernel.const Ω μ) ω ∂P = 1 :=
  (Foundations.massMeanOne η d v ⊤ hW.d_pos hW.v_pos.le le_top Ω P ξ hξ.toIsWhiteNoise I hI s t
    hst μ inferInstance).2

theorem measurable_mass (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) :
    Measurable (mass η d v ξ I s t (Kernel.const Ω μ)) :=
  (((Foundations.measurability η d v ⊤ hW.d_pos hW.v_pos.le le_top Ω P ξ hξ.toIsWhiteNoise s t
    hst).2 I hI).2.2 μ inferInstance).1

theorem ae_mass_ne_top (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) :
    ∀ᵐ ω ∂P, mass η d v ξ I s t (Kernel.const Ω μ) ω ≠ ⊤ :=
  (ae_lt_top (measurable_mass hW hξ hI hst) (by rw [lintegral_mass hW hξ hI hst]; exact
    ENNReal.one_ne_top)).mono fun _ h => h.ne

theorem measurable_gainOf (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I : Set ℝ}
    (hI : MeasurableSet I) {s t : ℝ} (hst : s < t) :
    Measurable (gainOf η d v ξ I s t μ) :=
  (measurable_mass hW hξ hI hst).ennreal_toReal.log

/-- Almost surely the difference of gains is `log Ξ`, with `Ξ ∈ (0, ∞)`. -/
theorem ae_gain_sub (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P) {I I' : Set ℝ}
    (hI : MeasurableSet I) (hI' : MeasurableSet I') {s t : ℝ} (hst : s < t) :
    ∀ᵐ ω ∂P, 0 < mass η d v ξ I s t (Kernel.const Ω μ) ω /
        mass η d v ξ I' s t (Kernel.const Ω μ) ω ∧
      mass η d v ξ I s t (Kernel.const Ω μ) ω / mass η d v ξ I' s t (Kernel.const Ω μ) ω ≠ ⊤ ∧
      gainOf η d v ξ I s t μ ω - gainOf η d v ξ I' s t μ ω =
        Real.log (mass η d v ξ I s t (Kernel.const Ω μ) ω /
          mass η d v ξ I' s t (Kernel.const Ω μ) ω).toReal := by
  filter_upwards [ae_mass_ne_top (μ := μ) (η := η) hW hξ hI hst,
    ae_mass_ne_top (μ := μ) (η := η) hW hξ hI' hst] with ω h1 h2
  have p1 := mass_pos (μ := μ) (η := η) hW hξ hI hst ω
  have p2 := mass_pos (μ := μ) (η := η) hW hξ hI' hst ω
  refine ⟨ENNReal.div_pos p1.ne' h2, ENNReal.div_ne_top h1 p2.ne', ?_⟩
  rw [ENNReal.toReal_div, Real.log_div (ENNReal.toReal_pos p1.ne' h1).ne'
    (ENNReal.toReal_pos p2.ne' h2).ne']
  rfl

/-- The mean and the inverse moments of the ratio of one removal (junction estimate). -/
theorem ratio_moments (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t : ℝ} (hst : s < t)
    {a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) (h4 : b - a ≤ 4) :
    (∫⁻ ω, mass η d v ξ I s t (Kernel.const Ω μ) ω /
        mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω μ) ω ∂P) = 1 ∧
    ∀ q : ℝ, 0 < q → (∫⁻ ω, (mass η d v ξ I s t (Kernel.const Ω μ) ω /
        mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω μ) ω) ^ (-q) ∂P) ≤
      ENNReal.ofReal (invConst η V' q) := by
  have hwn := hξ.toIsWhiteNoise
  let 𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨noiseSigma ξ ((Icc a b)ᶜ ×ˢ univ), Foundations.Regional.noiseSigma_le (mΩ := mΩ) (P := P) hwn⟩
  have hν : Measurable[𝓗.1] (fun ω => Kernel.const Ω μ ω) := by
    simp only [Kernel.const_apply]; exact measurable_const
  have hind : Indep 𝓗.1 (noiseSigma ξ (Icc a b ×ˢ univ)) P := indep_noiseSigma_compl hwn _
  have hfin := ae_mass_ne_top (μ := μ) (η := η) hW hξ hI hst
  refine ⟨?_, fun q hq => ?_⟩
  · have h := junction.1 η d v ⊤ hW.d_pos hW.v_pos le_top Ω P ξ hξ I s t hst hI hIb
      (Kernel.const Ω μ) inferInstance a b hsa hab hbt 𝓗 hν le_rfl hind hfin univ
      MeasurableSet.univ
    simpa only [Measure.restrict_univ, measure_univ] using h
  · have hspec := Classical.choose_spec (junction_partInverse η V' hV' q hq)
    have h := hspec.2 d v hW ⊤ le_top le_top Ω P ξ hξ I s t hst hI hIb (Kernel.const Ω μ)
      inferInstance a b hsa hab hbt h4 𝓗 hν le_rfl hind hfin univ MeasurableSet.univ
    simp only [Measure.restrict_univ, measure_univ, mul_one] at h
    unfold invConst
    simp only [hV', hq, and_self, ↓reduceDIte]
    exact h

/-- **One removal** ((e.rem) and `E[Ξ^{-p}] ≤ C(p)`), for any measurable bounded set of times. -/
theorem one_step (hV' : 1 ≤ V') (hW : Window V' d v) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I) {s t : ℝ} (hst : s < t)
    {a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t) (h4 : b - a ≤ 4) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω => gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ middleHalf a b) s t μ ω)
        (ENNReal.ofReal p) P ≤ ENNReal.ofReal (oneConst η V' p) ∧
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * (gainOf η d v ξ I s t μ ω -
        gainOf η d v ξ (I \ middleHalf a b) s t μ ω))) ∂P ≤ ENNReal.ofReal (invConst η V' p) := by
  have hp0 : 0 < p := by linarith
  have hI' : MeasurableSet (I \ middleHalf a b) := hI.diff measurableSet_Icc
  obtain ⟨hmean, hinv⟩ := ratio_moments (μ := μ) (η := η) hV' hW hξ hI hIb hst hsa hab hbt h4
  have hae := ae_gain_sub (μ := μ) (η := η) hW hξ hI hI' hst
  set Ξ : Ω → ℝ≥0∞ := fun ω => mass η d v ξ I s t (Kernel.const Ω μ) ω /
    mass η d v ξ (I \ middleHalf a b) s t (Kernel.const Ω μ) ω with hΞ
  have hΞm : Measurable Ξ :=
    (measurable_mass hW hξ hI hst).div (measurable_mass hW hξ hI' hst)
  refine ⟨?_, ?_⟩
  · have hfm : AEStronglyMeasurable (fun ω => gainOf η d v ξ I s t μ ω -
        gainOf η d v ξ (I \ middleHalf a b) s t μ ω) P :=
      ((measurable_gainOf hW hξ hI hst).sub (measurable_gainOf hW hξ hI' hst)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hfm,
      ENNReal.toReal_ofReal hp0.le]
    have hK1 := invConst_pos η V' 1
    have hint : ∫⁻ ω, ‖gainOf η d v ξ I s t μ ω - gainOf η d v ξ (I \ middleHalf a b) s t μ ω‖ₑ ^ p
        ∂P ≤ ENNReal.ofReal (p ^ p * (1 + invConst η V' 1)) := by
      calc _ ≤ ∫⁻ ω, ENNReal.ofReal (p ^ p) * (Ξ ω + Ξ ω ^ (-1 : ℝ)) ∂P := by
            refine lintegral_mono_ae (hae.mono fun ω ⟨h0, htop, heq⟩ => ?_)
            rw [heq, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
              hp0.le]
            have hz : 0 < (Ξ ω).toReal := ENNReal.toReal_pos h0.ne' htop
            refine (ENNReal.ofReal_le_ofReal (abs_log_rpow_le hz hp)).trans (le_of_eq ?_)
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hz.le (by positivity),
              ENNReal.ofReal_inv_of_pos hz, ENNReal.ofReal_toReal htop, ENNReal.rpow_neg_one]
        _ = ENNReal.ofReal (p ^ p) * (∫⁻ ω, Ξ ω ∂P + ∫⁻ ω, Ξ ω ^ (-1 : ℝ) ∂P) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hΞm]
        _ ≤ ENNReal.ofReal (p ^ p) * (1 + ENNReal.ofReal (invConst η V' 1)) := by
            rw [hmean]; gcongr; exact hinv 1 one_pos
        _ = ENNReal.ofReal (p ^ p * (1 + invConst η V' 1)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hK1.le,
              ENNReal.ofReal_one]
    calc _ ≤ ENNReal.ofReal (p ^ p * (1 + invConst η V' 1)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint (by positivity)
      _ = ENNReal.ofReal ((p ^ p * (1 + invConst η V' 1)) ^ (1 / p)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ ≤ ENNReal.ofReal (oneConst η V' p) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp0.le,
            mul_one_div_cancel hp0.ne', Real.rpow_one, oneConst, max_eq_left hp]
          gcongr
          calc (1 + invConst η V' 1) ^ (1 / p) ≤ (1 + invConst η V' 1) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith)
                  (by rw [div_le_one hp0]; exact hp)
            _ = 1 + invConst η V' 1 := Real.rpow_one _
  · calc _ = ∫⁻ ω, Ξ ω ^ (-p) ∂P := by
          refine lintegral_congr_ae (hae.mono fun ω ⟨h0, htop, heq⟩ => ?_)
          have hz : 0 < (Ξ ω).toReal := ENNReal.toReal_pos h0.ne' htop
          dsimp only
          rw [heq]
          change ENNReal.ofReal (Real.exp (-p * Real.log (Ξ ω).toReal)) = Ξ ω ^ (-p)
          rw [mul_comm, ← Real.rpow_def_of_pos hz, ← ENNReal.ofReal_rpow_of_pos hz,
            ENNReal.ofReal_toReal htop]
      _ ≤ _ := hinv p hp0

end KPZ.SHF.RemovalChain
