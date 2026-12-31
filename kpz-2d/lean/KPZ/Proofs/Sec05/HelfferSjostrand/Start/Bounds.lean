module

public import KPZ.Defs.Flow
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Short
import KPZ.Proofs.Sec05.HelfferSjostrand.Start.Periodic
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Height and derivative moments on bounded time intervals

Comparison with the flow from zero height and induction over unit time intervals extend the
short-time moment bounds from (8.4) to every bounded interval. For spatial derivatives at
times `t > 1`, the smoothing bound on `[t - 1, t]` is used.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.SmoothStart

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ}

/-- A power of a sum is bounded by the sum of the powers with a fixed factor. -/
public theorem add_pow_bound (a b : ℝ≥0∞) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_self
    · rw [max_eq_left hba]
      exact le_self_add
  refine (pow_le_pow_left' (add_le_add (le_max_left a b) (le_max_right a b)) p).trans ?_
  rw [← two_mul, mul_pow]
  exact mul_le_mul' le_rfl h

/-- Adding a deterministic offset preserves the moment bound. -/
public theorem moment_add_const {F : Ω → ℝ≥0∞} (b : ℝ≥0∞) (p : ℕ) :
    (∫⁻ ω, (F ω + b) ^ p ∂P) ≤
      2 ^ p * ((∫⁻ ω, F ω ^ p ∂P) + b ^ p) := by
  refine (lintegral_mono fun ω => add_pow_bound (F ω) b p).trans ?_
  rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right _ measurable_const,
    lintegral_const, measure_univ, mul_one]

private theorem isPeriodic_zero : IsPeriodic l (0 : Height) := fun _ _ _ => rfl

/-- The comparison principle for (2.2) gives `sup_x |H_t(h)(x) - H_t(g)(x)| ≤ sup_x |h(x) - g(x)|`
almost surely for all periodic `h` and `g`. -/
private theorem ae_compare_heights (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {s t : ℝ} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∀ h g : Height, IsPeriodic l h → IsPeriodic l g →
      ∀ C : ℝ, (∀ x, |h x - g x| ≤ C) → ∀ x,
        |flow η d v ξ s t h ω x - flow η d v ξ s t g ω x| ≤ C := by
  filter_upwards [(flowBasic η d v l hd hv hdl hlt Ω P ξ hξ s t hst).2.2.1] with ω ho
  intro h g hh hg C hC x
  have h₁ := (ho h hh).2.2 g C hg (fun x => by linarith only [(abs_le.mp (hC x)).1]) x
  have h₂ := (ho g hg).2.2 h C hh (fun x => by linarith only [(abs_le.mp (hC x)).2]) x
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Zeroth-order moments of the flow of (2.2) from a continuous periodic height. -/
public theorem height_moments (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    (p : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      (∫⁻ ω, (⨆ x, ‖flow η d v ξ 0 t h ω x‖ₑ) ^ p ∂P) ≤ ENNReal.ofReal C := by
  cases p with
  | zero =>
    exact ⟨1, fun _ _ => by
      simp only [pow_zero, lintegral_one, measure_univ, ENNReal.ofReal_one, le_refl]⟩
  | succ p =>
    let k := p + 1
    have hk : 1 ≤ k := Nat.succ_pos _
    have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
    obtain ⟨B, hB⟩ := Tools.bounded_of_periodic hl hlt hh
    have hB₀ := (abs_nonneg _).trans (hB 0)
    let Z (t : ℝ) (ω : Ω) := ⨆ x, ‖flow η d v ξ 0 t (0 : Height) ω x‖ₑ
    obtain ⟨D, hD⟩ := short_jet_moments (η := η) hd hv hdl hlt hξ
      (h := (0 : Height)) isPeriodic_zero (show ContDiff ℝ (⊤ : ℕ∞) (fun _ : Plane => (0 : ℝ))
        from contDiff_const) 0 k hk
    have hshort (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        (∫⁻ ω, Z t ω ^ k ∂P) ≤ ENNReal.ofReal (max D 0) := by
      rcases ht.1.eq_or_lt with he | hp
      · subst t
        simp only [Z, FlowProof.flow_diagonal, ContinuousMap.zero_apply, enorm_zero,
          iSup_const, zero_pow (show k ≠ 0 from Nat.succ_ne_zero p), lintegral_zero, zero_le]
      · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        simpa only [Z, ← ofReal_norm, norm_iteratedFDeriv_zero] using hD t hp ht.2
    obtain ⟨D₁, _, _, hD₁⟩ := flowSmoothing η d l hd hdl hlt 0 1 v zero_lt_one
    have hstep (t : ℝ) :
        ∃ A : Ω → ℝ, Measurable A ∧
          (∫⁻ ω, ENNReal.ofReal (A ω) ^ k ∂P) ≤ ENNReal.ofReal (D₁ k) ∧
          ∀ᵐ ω ∂P, ∀ x, |flow η d v ξ (t - 1) t (0 : Height) ω x| ≤ A ω := by
      have he : t - (t - 1) = 1 := by ring
      obtain ⟨A, _, hAm, _, _, _, hAi, hAe⟩ :=
        hD₁ v hv le_rfl Ω P ξ hξ (t - 1) t he.ge he.le
      refine ⟨A, hAm.mono (Regional.noiseSigma_le hξ.toIsWhiteNoise) le_rfl, ?_, ?_⟩
      · refine (lintegral_mono fun ω => ?_).trans (hAi k)
        rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (A ω)))) k
      · filter_upwards [hAe] with ω ha x
        have h := (ha 0 isPeriodic_zero).2.1 x
        have h₀ : osc (0 : Height) = 0 := by
          change osc (fun _ : Plane => (0 : ℝ)) = 0
          rw [osc, range_const, csSup_singleton, csInf_singleton, sub_self]
        simpa only [ContinuousMap.zero_apply, sub_zero, h₀, zero_add] using h
    have hbound (n : ℕ) : ∃ C : ℝ, ∀ t ∈ Icc 0 (n : ℝ),
        (∫⁻ ω, Z t ω ^ k ∂P) ≤ ENNReal.ofReal C := by
      induction n with
      | zero =>
        exact ⟨max D 0, fun t ht => hshort t ⟨by simpa only [Nat.cast_zero] using ht.1,
          ht.2.trans (by norm_num)⟩⟩
      | succ n ih =>
        obtain ⟨C, hC⟩ := ih
        let M := max 0 C + max D 0 + 2 ^ k * (max C 0 + max (D₁ k) 0)
        refine ⟨M, fun t ht => ?_⟩
        by_cases ht₁ : t ≤ 1
        · exact (hshort t ⟨ht.1, ht₁⟩).trans (ENNReal.ofReal_le_ofReal (by
            dsimp only [M]
            have h₀ : 0 ≤ max 0 C := le_max_left _ _
            have h₁ : 0 ≤ (2 : ℝ) ^ k * (max C 0 + max (D₁ k) 0) := by positivity
            linarith only [h₀, h₁]))
        have hs : t - 1 ∈ Icc 0 (n : ℝ) := by
          refine ⟨by linarith only [lt_of_not_ge ht₁], ?_⟩
          have ht' := ht.2
          rw [Nat.cast_succ] at ht'
          linarith only [ht']
        obtain ⟨A, hAm, hAi, hAe⟩ := hstep t
        have hbas := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 (t - 1) hs.1
        have hcmp := ae_compare_heights (η := η) hd hv hdl hlt hξ
          (show t - 1 ≤ t by linarith)
        have hdom : ∀ᵐ ω ∂P, Z t ω ≤ Z (t - 1) ω + ENNReal.ofReal (A ω) := by
          filter_upwards [hbas.2.2.1, hbas.2.2.2.2.1 t (by linarith), hAe, hcmp]
            with ω hper hcomp ha hc
          let u := flow η d v ξ 0 (t - 1) (0 : Height) ω
          have hu := (hper _ isPeriodic_zero).1
          obtain ⟨b, hb⟩ := Tools.bounded_of_periodic hl hlt hu
          have hfin : Z (t - 1) ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (iSup_le (fun x => by rw [← ofReal_norm, Real.norm_eq_abs]; exact
              ENNReal.ofReal_le_ofReal (hb x)))
          let b' := (Z (t - 1) ω).toReal
          have hb' (x : Plane) : |u x - (0 : Height) x| ≤ b' := by
            rw [ContinuousMap.zero_apply, sub_zero, ← ENNReal.ofReal_le_ofReal_iff
              ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, ← Real.norm_eq_abs, ofReal_norm]
            exact le_iSup (fun x => ‖u x‖ₑ) x
          have hA₀ : 0 ≤ A ω := (abs_nonneg _).trans (ha 0)
          refine iSup_le (fun x => ?_)
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hA₀,
            ← ofReal_norm, Real.norm_eq_abs, ← hcomp _ isPeriodic_zero]
          have he := hc u 0 hu isPeriodic_zero b' hb' x
          let a := flow η d v ξ (t - 1) t u ω x
          let b := flow η d v ξ (t - 1) t (0 : Height) ω x
          have htri : |a| ≤ |a - b| + |b| := by
            simpa only [sub_add_cancel] using abs_add_le (a - b) b
          exact ENNReal.ofReal_le_ofReal (htri.trans (add_le_add he (ha x)))
        refine (lintegral_mono_ae (g := fun ω => 2 ^ k *
          (Z (t - 1) ω ^ k + ENNReal.ofReal (A ω) ^ k)) ?_).trans ?_
        · filter_upwards [hdom] with ω hω
          exact (pow_le_pow_left' hω _).trans (add_pow_bound _ _ _)
        · rw [lintegral_const_mul' _ _ (by finiteness),
            lintegral_add_right _ (hAm.ennreal_ofReal.pow_const _)]
          refine (mul_le_mul' le_rfl (add_le_add (hC _ hs) hAi)).trans ?_
          dsimp only [M]
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
          rw [htwo, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
          refine le_add_self.trans' (mul_le_mul' le_rfl (add_le_add ?_ ?_))
          · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    obtain ⟨n, hn⟩ := exists_nat_ge T
    obtain ⟨C, hC⟩ := hbound n
    refine ⟨2 ^ k * (max C 0 + B ^ k), fun t ht => ?_⟩
    have hcmp := ae_compare_heights (η := η) hd hv hdl hlt hξ ht.1
    have hdom : ∀ᵐ ω ∂P, (⨆ x, ‖flow η d v ξ 0 t h ω x‖ₑ) ≤
        Z t ω + ENNReal.ofReal B := by
      filter_upwards [hcmp] with ω hc
      have hd' := hc h 0 hh isPeriodic_zero B (fun x => by
        simpa only [ContinuousMap.zero_apply, sub_zero] using hB x)
      refine iSup_le (fun x => ?_)
      rw [← ofReal_norm, Real.norm_eq_abs]
      let z := flow η d v ξ 0 t (0 : Height) ω x
      let u := flow η d v ξ 0 t h ω x
      have he : |u| ≤ |u - z| + |z| := by
        simpa only [sub_add_cancel] using abs_add_le (u - z) z
      refine (ENNReal.ofReal_le_ofReal (he.trans (add_le_add (hd' x) le_rfl))).trans ?_
      rw [ENNReal.ofReal_add hB₀ (abs_nonneg _), add_comm, ← Real.norm_eq_abs, ofReal_norm]
      exact add_le_add (le_iSup (fun x => ‖flow η d v ξ 0 t (0 : Height) ω x‖ₑ) x) le_rfl
    refine (lintegral_mono_ae (g := fun ω => (Z t ω + ENNReal.ofReal B) ^ k)
      (hdom.mono fun _ he => pow_le_pow_left' he k)).trans ?_
    refine (moment_add_const _ k).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_add (le_max_right _ _) (pow_nonneg hB₀ _), ENNReal.ofReal_pow hB₀]
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [htwo]
    exact mul_le_mul' le_rfl (add_le_add ((hC t ⟨ht.1, ht.2.trans hn⟩).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))) le_rfl)

/-- All spatial moments of (2.2) on a bounded interval from a smooth start. -/
public theorem jet_moments (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) {h : Height} (hh : IsPeriodic l h)
    (hs : ContDiff ℝ (⊤ : ℕ∞) h) (j p : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      (∫⁻ ω, (⨆ x, ‖iteratedFDeriv ℝ j (flow η d v ξ 0 t h ω) x‖ₑ) ^ p ∂P) ≤
        ENNReal.ofReal C := by
  by_cases hp : p = 0
  · subst p
    exact ⟨1, fun _ _ => by simp only [pow_zero, lintegral_one, measure_univ,
      ENNReal.ofReal_one, le_refl]⟩
  have hp' : 1 ≤ p := Nat.pos_of_ne_zero hp
  by_cases hj : j = 0
  · subst j
    simpa only [← ofReal_norm, norm_iteratedFDeriv_zero] using
      height_moments (η := η) hd hv hdl hlt hξ hh p T
  have hj' : 1 ≤ j := Nat.pos_of_ne_zero hj
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨B, hB₀, hB⟩ := exists_jet_bound hl hlt hh hs j
  obtain ⟨C, hC⟩ := short_jet_moments (η := η) hd hv hdl hlt hξ hh hs j p hp'
  obtain ⟨D, _, _, hD⟩ := flowSmoothing η d l hd hdl hlt j 1 v zero_lt_one
  let M := max (B ^ p) (max C (D p))
  refine ⟨M, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with he | htpos
  · subst t
    refine (lintegral_mono (g := fun _ => ENNReal.ofReal B ^ p) (fun ω =>
      pow_le_pow_left' (iSup_le (fun x => ?_)) p)).trans ?_
    · rw [FlowProof.flow_diagonal, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB x)
    · rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_pow hB₀]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  by_cases ht₁ : t ≤ 1
  · exact (hC t htpos ht₁).trans (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _)))
  let s := t - 1
  have hst : s ≤ t := by dsimp only [s]; linarith
  have hs₀ : 0 ≤ s := by dsimp only [s]; linarith only [lt_of_not_ge ht₁]
  have hlen : t - s = 1 := by dsimp only [s]; ring
  obtain ⟨A, _, _, _, _, _, hAi, hAe⟩ := hD v hv le_rfl Ω P ξ hξ s t hlen.ge hlen.le
  have hb := flowBasic η d v l hd hv hdl hlt Ω P ξ hξ 0 s hs₀
  refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (Real.exp (p * A ω))) ?_).trans
    ((hAi p).trans (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _))))
  filter_upwards [hb.2.2.1, hb.2.2.2.2.1 t hst, hAe] with ω hper hcomp hjets
  rw [← hcomp h hh, Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
  exact pow_le_pow_left' (iSup_le (fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((hjets _ (hper h hh).1).2.2.2.1 j hj' le_rfl x))) p

end KPZ.Foundations.SmoothStart
