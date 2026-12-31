module

public import SigmaModel.Proofs.Spin.Covariance.GoodTilt
public import SigmaModel.Proofs.Spin.Covariance.GaussianMoments
public import SigmaModel.Proofs.Spin.Covariance.TailScales
public import SigmaModel.Proofs.Spin.ChartShift.Chart
public import SigmaModel.Proofs.Spin.Contraction.Scales

/-! L3683–L3687. The covariance expansion on the full auxiliary Gaussian
law, with Taylor coefficients controlled only inside the chart radius. -/

public section

namespace SigmaModel.SpinCovarianceProof

open MeasureTheory Bg SpinSource SpinContraction
open scoped ENNReal RealInnerProductSpace

/-- The free-law and pointwise Taylor bounds for the auxiliary tilt. -/
structure GaussianTiltBounds {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g σ K : ℝ) (d : ℕ) (f h : (I → ℝ) → E) (e : E)
    (A B : ℕ → (I → ℝ) → E) (W u : (I → ℝ) → ℝ) : Prop where
  fMeasurable : StronglyMeasurable f
  hMeasurable : StronglyMeasurable h
  WMeasurable : Measurable W
  uMeasurable : Measurable u
  jetMeasurable : ∀ m, StronglyMeasurable (A m) ∧ StronglyMeasurable (B m)
  testBound : ∀ z, ‖f z‖ ≤ K ∧ ‖h z‖ ≤ K
  eBound : ‖e‖ ≤ K
  jetGrowth : ∀ m z, 1 ≤ m → m ≤ 4 →
    ‖A m z‖ + ‖B m z‖ ≤ K*σ^d*(1+‖z‖)^4
  parity : ∀ m k z y, ‖z‖ ≤ σ^16 → ‖y‖ ≤ σ^16 → Odd (m+k) →
    inner ℝ (A m z) (B k y) = 0
  actionBound : ∀ z, |W z| ≤ K*σ^d*g^2
  insertionGrowth : ∀ z, |u z| ≤ K*σ^d*(1+‖z‖)^4
  actionTaylor : ∀ z, ‖z‖ ≤ σ^16 → |W z-g^2*u z| ≤ K*σ^d*g^4
  testTaylor : ∀ z, ‖z‖ ≤ σ^16 →
    ‖f z-e-∑ m ∈ Finset.Icc 1 4, g^m • A m z‖ ≤ K*σ^d*g^5 ∧
    ‖h z-e-∑ m ∈ Finset.Icc 1 4, g^m • B m z‖ ≤ K*σ^d*g^5

/-- The sixth-order error carries a fixed log power, uniform in the
dimension of the auxiliary coordinate arrays. -/
theorem gaussian_tilt_expansion (K : ℝ) (hK : 1 ≤ K) (d : ℕ) :
    ∃ C b₀ : ℝ, 0 < C ∧ 1 < b₀ ∧ ∃ k : ℕ,
    ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b/2 ≤ σ → σ ≤ 2*(1+Real.log b) →
    ∀ {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [CompleteSpace E] (P : Matrix I I ℝ) (m : I → ℝ),
    P.PosDef → (∀ i, P i i ≤ K) → (∀ i, |m i| ≤ K*σ^12) →
    (Fintype.card I : ℝ) ≤ K*σ^20 →
    ∀ (f h : (I → ℝ) → E) (e : E) (A B : ℕ → (I → ℝ) → E)
      (W u : (I → ℝ) → ℝ),
    GaussianTiltBounds (spinNoise b) σ K d f h e A B W u →
    let g := spinNoise b
    let μ := gaussianCoords m P
    let ν := spinChartLaw P m W
    let lead := spinContractedCovariance μ (A 1) (B 1)
    let corr := (∑ j ∈ Finset.Icc 1 3, spinContractedCovariance μ (A j) (B (4-j))) -
      spinContractedTriple μ (A 1) (B 1) u
    |spinContractedCovariance ν f h-g^2*lead-g^4*corr| ≤ C*g^6*σ^k := by
  obtain ⟨C₈,hC₈,H₈⟩ := gaussian_growth_lp 8 4 d (by decide) (by decide) K hK
  obtain ⟨C₄,hC₄,H₄⟩ := gaussian_growth_lp 4 4 d (by decide) (by decide) K hK
  obtain ⟨Ct,hCt,Ht⟩ := good_event_tilt
  obtain ⟨bt,hbt,Htail⟩ := gaussian_radius_tail K (by linarith) 96
  let D := C₈+C₄+16*K
  let q := d*8+20+12*(4*8)
  have hD : 1 ≤ D := by dsimp [D]; linarith
  obtain ⟨bs,hbs,Hs⟩ := noise_mul_log_pow_small q (ε := (2*D)⁻¹) (by positivity)
  let b₀ := max 4 (max bt bs)
  refine ⟨Ct*D^6+64*D^2,b₀,by positivity,by dsimp [b₀]; linarith [le_max_left (4:ℝ) (max bt bs)],
    6*q,?_⟩
  intro b σ hb hσ hσ' I E _ _ _ _ _ P m hP hdiag hm hcard f h e A B W u H g μ ν lead corr
  have hb₄ : 4 ≤ b := (le_max_left _ _).trans hb
  have hg : 0 < g := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hg₂ : g ≤ 1/2 := by
    unfold g spinNoise
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by linarith)) (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hg₁ : g ≤ 1 := by linarith
  have hσ₁ : 1 ≤ σ := by linarith [Real.log_nonneg (by linarith : 1 ≤ b)]
  have hD₀ : 0 ≤ D := by linarith
  let M := D*σ^q
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hσ₁)
  have hMsmall : M*g^2 ≤ 1/2 := by
    have h := Hs b σ ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
      (by linarith) hσ'
    change g*σ^q ≤ (2*D)⁻¹ at h
    have ht : (g * σ^q) * (2*D) ≤ 1 := by
      apply (le_div_iff₀ (by positivity : 0 < 2*D)).1
      simpa only [one_div] using h
    have hh := mul_le_of_le_one_right (show 0 ≤ (2*D)*(g*σ^q) by positivity) hg₁
    dsimp [M]
    nlinarith only [ht,hh]
  have hbound : K*σ^d ≤ M := by
    have hKD : K ≤ D := by dsimp [D]; linarith
    have hdq : d ≤ q := by dsimp [q]; omega
    dsimp only [M]
    exact mul_le_mul hKD (pow_le_pow_right₀ hσ₁ hdq) (by positivity) hD₀
  have hroom (z : I → ℝ) (hz : ‖z‖ ≤ σ^16) :
      K*σ^d*(1+‖z‖)^4 ≤ M := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖z‖)
      (show 1+‖z‖ ≤ 2*σ^16 by linarith [one_le_pow₀ hσ₁ (n := 16)]) 4
    calc
      _ ≤ K*σ^d*(2*σ^16)^4 := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 16*K*σ^(d+64) := by rw [mul_pow,← pow_mul,pow_add]; norm_num; ring
      _ ≤ M := by
        have hKD : 16*K ≤ D := by dsimp [D]; linarith
        have hdq : d+64 ≤ q := by dsimp [q]; omega
        dsimp [M]
        gcongr
  have hW (z : I → ℝ) : |W z| ≤ M*g^2 :=
    (H.actionBound z).trans (mul_le_mul_of_nonneg_right hbound (by positivity))
  have hW₀ (z : I → ℝ) : |W z-W 0| ≤ 1 := by
    linarith [(abs_sub _ _).trans (add_le_add (hW z) (hW 0))]
  obtain ⟨hν,hνle,_⟩ := SpinChartComparison.proof P m W 1 hP zero_le_one H.WMeasurable hW₀
  let s : Set (I → ℝ) := {z | ‖z‖ ≤ σ^16}
  have hs : MeasurableSet s := measurableSet_le continuous_norm.measurable measurable_const
  have hs' : sᶜ = {z : I → ℝ | σ^16 < ‖z‖} := by ext z; simp [s,not_le]
  have ha : μ sᶜ ≤ ENNReal.ofReal (g^96) := by
    have ht := Htail b σ ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
      hσ P m hP.posSemidef hdiag hm hcard
    rw [hs']
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
      (by simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ g^96),μ,g] using ht)
  have hexp : Real.exp (2*1) ≤ 16 := by
    rw [mul_one,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  have hνbad : ν sᶜ ≤ ENNReal.ofReal 16 * μ sᶜ := by
    refine (hνle sᶜ).trans ?_
    rw [Measure.smul_apply]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hexp) _
  obtain ⟨ht8,ht4,ht2,htν⟩ := cutoff_tail_budgets g M hg hg₂ (hMsmall.trans (by norm_num))
    (μ sᶜ) (ν sᶜ) ha hνbad
  have hpoly (F : (I → ℝ) → E) (hmF : StronglyMeasurable F)
      (hbF : ∀ z, ‖F z‖ ≤ K*σ^d*(1+‖z‖)^4) :
      MemLp F 8 μ ∧ eLpNorm F 8 μ ≤ ENNReal.ofReal M := by
    obtain ⟨hLp,hB⟩ := H₈ P m σ hσ₁ hP.posSemidef hdiag hm hcard F hmF hbF
    exact ⟨hLp,hB.trans (ENNReal.ofReal_le_ofReal (by
      dsimp [M,q,D]; gcongr; linarith))⟩
  obtain ⟨hu,huB⟩ := H₄ P m σ hσ₁ hP.posSemidef hdiag hm hcard u
    H.uMeasurable.stronglyMeasurable (by simpa [Real.norm_eq_abs] using H.insertionGrowth)
  have huB' : eLpNorm u 4 μ ≤ ENNReal.ofReal M := huB.trans (ENNReal.ofReal_le_ofReal (by
    have hC₄D : C₄ ≤ D := by dsimp [D]; linarith
    have hq : d*4+20+12*(4*4) ≤ q := by dsimp [q]; omega
    dsimp [M]; gcongr))
  have hKM : K ≤ M := (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hσ₁)).trans hbound
  have hcov := Ht μ g M (g^6) f h e A B W u s hs hg hg₁ hM
    (hMsmall.trans (by norm_num)) (by positivity) H.fMeasurable H.hMeasurable
    H.WMeasurable H.uMeasurable H.jetMeasurable
    (fun z => ⟨(H.testBound z).1.trans hKM,(H.testBound z).2.trans hKM⟩)
    (H.eBound.trans hKM)
    (fun j z hz hj hj' => (H.jetGrowth j z hj hj').trans (hroom z hz))
    H.parity hW
    (fun z hz => ⟨(H.insertionGrowth z).trans (hroom z hz),
      (H.actionTaylor z hz).trans (mul_le_mul_of_nonneg_right hbound (by positivity))⟩)
    (fun z hz => ⟨((H.testTaylor z hz).1).trans (mul_le_mul_of_nonneg_right hbound (by positivity)),
      ((H.testTaylor z hz).2).trans (mul_le_mul_of_nonneg_right hbound (by positivity))⟩)
    (fun j hj hj' => by
      obtain ⟨hA,hAb⟩ := hpoly (A j) (H.jetMeasurable j).1
        (fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (H.jetGrowth j z hj hj'))
      obtain ⟨hB,hBb⟩ := hpoly (B j) (H.jetMeasurable j).2
        (fun z => (le_add_of_nonneg_left (norm_nonneg _)).trans (H.jetGrowth j z hj hj'))
      exact ⟨hA,hB,hAb,hBb⟩) hu huB' ht8 ht4 ht2 hν htν
  change |spinContractedCovariance ν f h - g^2*lead - g^4*corr| ≤ _ at hcov
  refine hcov.trans ?_
  have hσq : 1 ≤ σ^q := one_le_pow₀ hσ₁
  dsimp [M]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  have hpow : σ^(q*2) ≤ σ^(6*q) := pow_le_pow_right₀ hσ₁ (by omega)
  have hpow₆ : σ^(q*6) = σ^(6*q) := by rw [Nat.mul_comm]
  rw [hpow₆]
  calc
    _ = Ct*D^6*σ^(6*q)*g^6 + 64*D^2*σ^(q*2)*g^6 := by ring
    _ ≤ Ct*D^6*σ^(6*q)*g^6 + 64*D^2*σ^(6*q)*g^6 := by
      gcongr
    _ = _ := by ring

end SigmaModel.SpinCovarianceProof
