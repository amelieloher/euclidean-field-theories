module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.ScalingStatements
import Phi44Eps.Proofs.S8.CriticalMass.Main
import Phi44Eps.Proofs.S1112.Moments.Kernel

/-! The two length limits in Proposition 11.2 (paper lines 3833–3837). -/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ScalingLimit

theorem isCc_dilate (ε : ℝ) {f : Space → ℝ} (hf : IsCc f) {s : ℝ} (hs : 0 < s) :
    IsCc (dilateTest ε s f) :=
  ⟨continuous_const.mul (hf.1.comp (continuous_const_smul _)),
    (hf.2.comp_smul (inv_ne_zero hs.ne')).mul_left⟩

theorem isCc_linear {ι : Type} [Fintype ι] (f : ι → Space → ℝ)
    (hf : ∀ i, IsCc (f i)) (t : ι → ℝ) : IsCc (fun x => ∑ i, t i * f i x) := by
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).1, ?_⟩
  refine HasCompactSupport.intro (isCompact_iUnion fun i => (hf i).2.isCompact) fun x hx => ?_
  refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  by_contra hn
  exact hx (Set.mem_iUnion.2 ⟨i, subset_tsupport _ hn⟩)

theorem test_bounds {f : Space → ℝ} (hf : IsCc f) :
    ∃ a : ℝ, 1 ≤ a ∧ SupportedInCube a f ∧ ∀ x, |f x| ≤ a := by
  obtain ⟨r, hr⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : Space)
  obtain ⟨M, hM⟩ := hf.2.exists_bound_of_continuous hf.1
  refine ⟨max 1 (max r M), le_max_left _ _, ?_, fun x => (hM x).trans ?_⟩
  · intro x hx
    by_contra hn
    have hball := hr (subset_tsupport _ hn)
    have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
    obtain ⟨i, hi⟩ := hx
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    exact (not_lt_of_ge (hcoord.trans (hnorm.trans ((le_max_left r M).trans (le_max_right 1 _))))) hi
  · exact (le_max_right r M).trans (le_max_right 1 _)

/-- The change of units of line 3765. -/
theorem unitSource_dilate (ε : ℝ) (f : Space → ℝ) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) :
    unitSource ε (ℓ * R) (dilateTest ε ℓ⁻¹ f) = unitSource ε R f := by
  funext x
  have e1 : (ℓ * R) ^ (-((3 + alphaExp ε) / 2)) * ℓ⁻¹ ^ (-((3 + alphaExp ε) / 2)) = R ^ (-((3 + alphaExp ε) / 2)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have e2 : (ℓ⁻¹)⁻¹ • scaledSite (ℓ * R) x = scaledSite R x := by
    rw [scaledSite, scaledSite, smul_smul]
    congr 1
    field_simp
  rw [unitSource, unitSource, dilateTest, e2, ← mul_assoc, e1]

/-- Proposition 10.1 and the sentence about derivatives following it, for any critical coupling. -/
theorem cutoff_limits (h1 : FixedPointUniqueness.partFunctional.Stmt)
    (h2 : FixedPointUniqueness.partDerivatives.Stmt) :
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ g : ℝ≥0∞, 0 < g →
      (∀ f, IsCc f → Tendsto (fun R : ℝ => runningW ε g (criticalMass ε g) R f) atTop (𝓝 (fixedW ε f))) ∧
      (∀ f q, IsCc f → IsCc q →
        Tendsto (fun R : ℝ => runningWDeriv ε g (criticalMass ε g) R 0 ![f,q]) atTop
          (𝓝 (fixedWDeriv ε 0 ![f,q]))) := by
  obtain ⟨Cw, ⟨hF, hD⟩, C, hC⟩ := ((h1.and h2).and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨⟨ε₁, hε₁, HF⟩, ε₂, hε₂, HD⟩, ε₃, hε₃, HC⟩, -, -, hK⟩ :=
    (((hF.and hD).and hC).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1)
      (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨min (min ε₁ ε₂) ε₃, by positivity, fun ε h0 hlt g hg => ?_⟩
  obtain ⟨-, hgb, hw, -⟩ := HC ε h0.le (hlt.trans_le (min_le_right _ _)) g hg
  have hlate : 0 < lateLength K.Rstar ε g := mul_pos (one_pos.trans_le hK) (Real.exp_pos _)
  have late (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) :
      IsLateSequence K ε (fun _ => g) (fun _ => criticalMass ε g) (fun _ => ⊤) N := by
    refine ⟨fun _ => hgb, fun _ => hw.mono fun R hR => hR.1, hN.atTop_div_const hlate, ?_⟩
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds
  have hlt' := hlt.trans_le (min_le_left _ _)
  refine ⟨fun f hf => tendsto_of_seq_tendsto fun N hN => ?_, fun f q hf hq =>
    tendsto_of_seq_tendsto fun N hN => ?_⟩
  · exact (HF ε h0 (hlt'.trans_le (min_le_left _ _)) _ _ _ N (late N hN)).2.1 f hf
  · exact (HD ε h0 (hlt'.trans_le (min_le_right _ _)) _ _ _ N (late N hN) 2 (by decide)
      0 ![f,q] ⟨continuous_const, HasCompactSupport.zero⟩
      (fun i => by fin_cases i <;> assumption)).2

/-- The error in (3835) tends to zero as the ratio grows. Taking the two limits
also identifies the critical-field logarithmic Laplace transform independently of g. -/
theorem log_limits {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
    {f : Space → ℝ} (hf : IsCc f) {c R₀ : ℝ}
    (hcut : ∀ g : ℝ≥0∞, 0 < g → ∀ R ℓ : ℝ, 1 ≤ R → 1 ≤ ℓ → R₀ ≤ ℓ * R →
      |Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g) -
        Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε g (ℓ * R) 0)| ≤
        c * ℓ ^ (-((3 - alphaExp ε) / 2)))
    (hW : ∀ g : ℝ≥0∞, 0 < g → ∀ q, IsCc q →
      Tendsto (fun R : ℝ => runningW ε g (criticalMass ε g) R q) atTop (𝓝 (fixedW ε q))) :
    ∃ w : ℝ, (∀ g : ℝ≥0∞, 0 < g →
      Tendsto (fun R : ℝ => Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g)) atTop (𝓝 w)) ∧
      Tendsto (fun ℓ : ℝ => fixedW ε (dilateTest ε ℓ⁻¹ f)) atTop (𝓝 w) := by
  let L (g : ℝ≥0∞) (R : ℝ) := Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalLaw ε g)
  let W (ℓ : ℝ) := fixedW ε (dilateTest ε ℓ⁻¹ f)
  let e (ℓ : ℝ) := c * ℓ ^ (-((3 - alphaExp ε) / 2))
  have hα := ScalingMoments.alphaExp_mem hε
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_rpow_neg_atTop (by linarith : 0 < (3 - alphaExp ε) / 2)).const_mul c
  have near (g : ℝ≥0∞) (hg : 0 < g) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ R in atTop, |L g R - W ℓ| < e ℓ + δ := by
    have hℓ0 := one_pos.trans_le hℓ
    have hconv := (hW g hg _ (isCc_dilate ε hf (inv_pos.2 hℓ0))).comp
      (tendsto_id.const_mul_atTop hℓ0)
    filter_upwards [Metric.tendsto_nhds.1 hconv δ hδ, eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop R₀] with R hR hR1 hR0
    have hc := hcut g hg R ℓ hR1 hℓ
      (hR0.trans (le_mul_of_one_le_left (zero_le_one.trans hR1) hℓ))
    have hchange : Real.log (∫ φ, Real.exp (rescaledField ε R f φ) ∂criticalCutLaw ε g (ℓ * R) 0) =
        runningW ε g (criticalMass ε g) (ℓ * R) (dilateTest ε ℓ⁻¹ f) := by
      simp only [runningW, unitSource_dilate ε f (one_pos.trans_le hR1) hℓ0, rescaledField]
    rw [hchange] at hc
    rw [Real.dist_eq] at hR
    exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt hc hR)
  have hC : CauchySeq (L 1) := Metric.cauchySeq_iff'.2 fun δ hδ => by
    obtain ⟨ℓ, hsmall, hℓ⟩ := ((he.eventually_lt_const (show 0 < δ / 4 by positivity)).and
      (eventually_ge_atTop 1)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (near 1 one_pos ℓ hℓ (δ / 4) (by positivity))
    refine ⟨N, fun R hR => ?_⟩
    rw [Real.dist_eq]
    have hA := hN R hR
    have hB := hN N le_rfl
    rw [abs_sub_comm] at hB
    linarith [abs_sub_le (L 1 R) (W ℓ) (L 1 N)]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hC
  have hclose (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : |W ℓ - w| ≤ e ℓ := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hlim : Tendsto (fun R => |L 1 R - W ℓ|) atTop (𝓝 |w - W ℓ|) :=
      (hw.sub_const _).abs
    rw [abs_sub_comm]
    exact le_of_tendsto hlim ((near 1 one_pos ℓ hℓ δ hδ).mono fun _ h => h.le)
  have hWlim : Tendsto W atTop (𝓝 w) := Metric.tendsto_nhds.2 fun δ hδ => by
    filter_upwards [he.eventually_lt_const hδ, eventually_ge_atTop (1 : ℝ)] with ℓ hsmall hℓ
    rw [Real.dist_eq]
    exact (hclose ℓ hℓ).trans_lt hsmall
  refine ⟨w, fun g hg => Metric.tendsto_nhds.2 fun δ hδ => ?_, hWlim⟩
  obtain ⟨ℓ, hsmall, hℓ⟩ := ((he.eventually_lt_const (show 0 < δ / 4 by positivity)).and
    (eventually_ge_atTop 1)).exists
  filter_upwards [near g hg ℓ hℓ (δ / 4) (by positivity)] with R hR
  rw [Real.dist_eq]
  linarith [abs_sub_le (L g R) (W ℓ) w, hclose ℓ hℓ]

end Phi44Eps.Proofs.ScalingLimit
